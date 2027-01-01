import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12) depth 17: 794 merged classes

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow12Depth16 n-4c3a6ee3cc and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 25, 126, 146, 264, 270, 458, 604, 700, 760, 1028, 1358, 1376, 1564, 1783, 2058, 2388, 2614, 2634, 2827, 2846, 2878, 2939, 3009, 3129, 3254, 3545, 3633, 3878, 4002, 4033, 4168, 4184, 4251, 4737, 5102, 5259, 5457, 5580, 6201, 6563, 6839, 6920, 6986, 7012, 7313, 7734, 7738, 7916, 7943, 8010, 8331, 8350, 8519, 8561, 8695, 8745, 8840, 9047, 9312, 9500, 9606, 9659, 9719, 9852, 9899, 10473, 10712, 10850, 10961, 11009, 11097, 11441, 11497, 11626, 11800, 11960, 12328, 12566, 12572, 13070, 13338, 13382, 13384, 13691, 13802, 14023, 14135, 14136, 14362, 14444, 14582, 14626, 14777, 14816, 14986, 15054, 15099, 15291, 15318, 15532, 15854, 15937, 16060, 16266, 16455, 16606, 16608, 16776, 16807, 17511, 17686, 17806, 18358, 18471, 18758, 19319, 19420, 19512, 19521, 19527, 19753, 19785, 19803, 20002, 20030, 20827, 21047, 21280, 22011, 22071, 22280, 22404, 22499, 22570, 22782, 22996, 23401, 23489, 23734, 23736, 23768, 23822, 23887, 24072, 24352, 24641, 24975, 25128, 25150, 25257, 25806, 25824, 26024, 26379, 26388, 26398, 26407, 26620, 26728, 26840, 26985, 27292, 27466, 27500, 27546, 27761, 27896, 28217, 29479, 29914, 30161, 30199, 30308, 30572, 30865, 30953, 30968, 31130, 31214, 31263, 31310, 31351, 32105, 32470, 32476, 32599, 32664, 32734, 32796, 33044, 33288, 33537, 34011, 34065, 34427, 34842, 34958, 35089, 35255, 35360, 35548, 35713, 36075, 36129, 36183, 36327, 36379, 36396, 36937, 37350, 37575, 37577, 37595, 37623, 37710, 37848, 38042, 38329, 38506, 38671, 38674, 38705, 38779, 38839, 39356, 39751, 39778, 39818, 39827, 39934, 40065, 40282, 40354, 40480, 40826, 40920, 41071, 41089, 41159, 41166, 41303, 41307, 41335, 41441, 41580, 41668, 41812, 41913, 42057, 42406, 42428, 42465, 42551, 42956, 42958, 43089, 43305, 43482, 43510, 43672, 43791, 44017, 44086, 44199, 44216, 44262, 44472, 44507, 44558, 44614, 44652, 45041, 45226, 45286, 45858, 45936, 45970, 46279, 46556, 46688, 46744, 46747, 46788, 46881, 47033, 47404, 47592, 48290, 48404, 48856, 49176, 49258, 49276, 49308, 49383, 49489, 49590, 49628, 49702, 49703, 49892, 49927, 49947, 49975, 50196, 50308, 50476, 50555, 50666, 50835, 50858, 51023, 51079, 51130, 51362, 51481, 52022, 52079, 52374, 52442, 52455, 52505, 52588, 52681, 52882, 52908, 52964, 53078, 53416, 53457, 53832, 53906, 54038, 54095, 54152, 54234, 54868, 54886, 55094, 55370, 55569, 55649, 56107, 56394, 56614, 56841, 57393, 57564, 57578, 57582, 57638, 57649, 57860, 57940, 57946, 58017, 58057, 58066, 58288, 58600, 58618, 58907, 59084, 59323, 59353, 59412, 59699, 59838, 60064, 60145, 60151, 60316, 60542, 60545, 60638, 60698, 60699, 61502, 61540, 61672, 61703, 61974, 62351, 62727, 62816, 62945, 62972, 62993, 63127, 63409, 63463, 64104, 64122, 64363, 64411, 64569, 64857, 65046, 65518, 65521, 65766, 66215, 66535, 66632, 66679, 66918, 66970, 67019, 67090, 67163, 67609, 67672, 67703, 67854, 67898, 68103, 68166, 68760, 68929, 68948, 69410, 69438, 69578, 69771, 69790, 69994, 70280, 70520, 70650, 70674, 70822, 70873, 71260, 71404, 71585, 71586, 71750, 71894, 71898, 71946, 71969, 72020, 72492, 72503, 72504, 72510, 72985, 72994, 73142, 73162, 73190, 73435, 73980, 74012, 74346, 74382, 74386, 74406, 74471, 74631, 74980, 75318, 75394, 75432, 75470, 75569, 75998, 76122, 76236, 76393, 76726, 76870, 76874, 76902, 76951, 77223, 77624, 77873, 78114, 78118, 78363, 78409, 79072, 79322, 79358, 79484, 79766, 79956, 79968, 80074, 80472, 80545, 80634, 80967, 81762, 81810, 81846, 81927, 81952, 82095, 82183, 82314, 82337, 82456, 82587, 82720, 82871, 82914, 83251, 83339, 83688, 83745, 83913, 84204, 84950, 85092, 85208, 85270, 85337, 85494, 85514, 85521, 85542, 85722, 85787, 86122, 86188, 86203, 86345, 86402, 86440, 86496, 86536, 86558, 86646, 86697, 86721, 86988, 87031, 87159, 87230, 87432, 87438, 87740, 88022, 88167, 88449, 88676, 88913, 88940, 89297, 89339, 89417, 89473, 89498, 89521, 90510, 90554, 90657, 90720, 90919, 91025, 91098, 91164, 91224, 91321, 91674, 92187, 92225, 92408, 92414, 92734, 93208, 93538, 93647, 93652, 93783, 93796, 93916, 93960, 94185, 94474, 94562, 94776, 94890, 94956, 95354, 95486, 95631, 95718, 95963, 96026, 96265, 96266, 96284, 96334, 96940, 97050, 97270, 97384, 97532, 97563, 97649, 97920, 98091, 98119, 98139, 98184, 98244, 98294, 98694, 98712, 98753, 98759, 99030, 99249, 99268, 99294, 99383, 99665, 99689, 99938, 99978, 100001, 100049, 101518, 101782, 102102, 102246, 102348, 102360, 102366, 102444, 102491, 102657, 102730, 102894, 102952, 103239, 103270, 103465, 103515, 103670, 103868, 104026, 104250, 104338, 104590, 104977, 105111, 105112, 105306, 105978, 106080, 106092, 106116, 106217, 106241, 106383, 106466, 106494, 106713, 107002, 107131, 107342, 107425, 107465, 108070, 108071, 108136, 108568, 108737, 108844, 108887, 109002, 109214, 109246, 109307, 109566, 109641, 109953, 110038, 110087, 110198, 110360, 110414, 110491, 110823, 111049, 111068, 111332, 111620, 111771, 111960, 112300, 112518, 112526, 112660, 112790, 112802, 112846, 113153, 113191, 113544, 113640, 113762, 113825, 113863, 113930, 113976, 114018, 114092, 114263, 114372, 114617, 114706, 114801, 115258, 115535, 115692, 116169, 116201, 116308, 116506, 116534, 117024, 117494, 117502, 117636, 117750, 118075, 118154, 118328, 118438, 118513, 118609, 118801, 118906, 119022, 119201, 119239, 119480, 119748, 119777, 120040, 120084, 120177, 120254, 120480, 120751, 120762, 121265, 121354, 121743, 121770, 121969, 122144, 122490, 122577, 122598, 122726, 122910, 122971, 123401, 123457, 123496, 123535, 123633, 123734, 123872, 124369, 124906, 125288, 125977, 126121, 126458, 126473, 126486, 127153, 127377, 127610, 127754, 127975, 128081, 128716, 128858, 129350, 129954, 130104, 130528, 130594, 130921, 130944, 130972 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 35, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 794/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from
mali's largest paid row-12 class `n = 5 (mod 8)` (further
depth-17 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 25 (mod 131072): B = 59666194 (mod 309237645312), clock 35, endpoint 224255 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨59666194, 309237645312⟩, 35, [], 35⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59666194 309237645312 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 126 (mod 131072): B = 297955090 (mod 309237645312), clock 35, endpoint 373286 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨297955090, 309237645312⟩, 35, [], 35⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297955090 309237645312 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 146 (mod 131072): B = 345141010 (mod 309237645312), clock 35, endpoint 3891611 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨345141010, 309237645312⟩, 35, [], 35⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345141010 309237645312 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 264 (mod 131072): B = 623537938 (mod 309237645312), clock 35, endpoint 7030658 + 3486784401 z. -/
def route3 : Chain :=
  ⟨⟨623537938, 309237645312⟩, 35, [], 35⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623537938 309237645312 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 270 (mod 131072): B = 637693714 (mod 309237645312), clock 35, endpoint 2396756 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨637693714, 309237645312⟩, 35, [], 35⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637693714 309237645312 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 458 (mod 131072): B = 1081241362 (mod 309237645312), clock 35, endpoint 36574355 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨1081241362, 309237645312⟩, 35, [], 35⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081241362 309237645312 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 604 (mod 131072): B = 1425698578 (mod 309237645312), clock 35, endpoint 1786151 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨1425698578, 309237645312⟩, 35, [], 35⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1425698578 309237645312 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 700 (mod 131072): B = 1652190994 (mod 309237645312), clock 35, endpoint 689969 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨1652190994, 309237645312⟩, 35, [], 35⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652190994 309237645312 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 760 (mod 131072): B = 1793748754 (mod 309237645312), clock 35, endpoint 6741758 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨1793748754, 309237645312⟩, 35, [], 35⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793748754 309237645312 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1028 (mod 131072): B = 2426040082 (mod 309237645312), clock 35, endpoint 9118208 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨2426040082, 309237645312⟩, 35, [], 35⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426040082 309237645312 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1358 (mod 131072): B = 3204607762 (mod 309237645312), clock 35, endpoint 4014812 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨3204607762, 309237645312⟩, 35, [], 35⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3204607762 309237645312 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1376 (mod 131072): B = 3247075090 (mod 309237645312), clock 35, endpoint 12204047 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨3247075090, 309237645312⟩, 35, [], 35⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3247075090 309237645312 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1564 (mod 131072): B = 3690622738 (mod 309237645312), clock 35, endpoint 124839974 + 10460353203 z. -/
def route12 : Chain :=
  ⟨⟨3690622738, 309237645312⟩, 35, [], 35⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690622738 309237645312 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1783 (mod 131072): B = 4207308562 (mod 309237645312), clock 35, endpoint 47439173 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨4207308562, 309237645312⟩, 35, [], 35⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4207308562 309237645312 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2058 (mod 131072): B = 4856114962 (mod 309237645312), clock 35, endpoint 164264213 + 10460353203 z. -/
def route14 : Chain :=
  ⟨⟨4856114962, 309237645312⟩, 35, [], 35⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4856114962 309237645312 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2388 (mod 131072): B = 5634682642 (mod 309237645312), clock 35, endpoint 7059269 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨5634682642, 309237645312⟩, 35, [], 35⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5634682642 309237645312 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2614 (mod 131072): B = 6167883538 (mod 309237645312), clock 35, endpoint 7727276 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨6167883538, 309237645312⟩, 35, [], 35⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167883538 309237645312 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2634 (mod 131072): B = 6215069458 (mod 309237645312), clock 35, endpoint 70077521 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨6215069458, 309237645312⟩, 35, [], 35⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215069458 309237645312 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2827 (mod 131072): B = 6670413586 (mod 309237645312), clock 35, endpoint 25070573 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨6670413586, 309237645312⟩, 35, [], 35⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6670413586 309237645312 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2846 (mod 131072): B = 6715240210 (mod 309237645312), clock 35, endpoint 25239053 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨6715240210, 309237645312⟩, 35, [], 35⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6715240210 309237645312 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2878 (mod 131072): B = 6790737682 (mod 309237645312), clock 35, endpoint 8507603 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨6790737682, 309237645312⟩, 35, [], 35⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6790737682 309237645312 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2939 (mod 131072): B = 6934654738 (mod 309237645312), clock 35, endpoint 78191147 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨6934654738, 309237645312⟩, 35, [], 35⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6934654738 309237645312 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3009 (mod 131072): B = 7099805458 (mod 309237645312), clock 35, endpoint 80053292 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨7099805458, 309237645312⟩, 35, [], 35⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7099805458 309237645312 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3129 (mod 131072): B = 7382920978 (mod 309237645312), clock 35, endpoint 27748514 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨7382920978, 309237645312⟩, 35, [], 35⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7382920978 309237645312 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3254 (mod 131072): B = 7677832978 (mod 309237645312), clock 35, endpoint 86570795 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨7677832978, 309237645312⟩, 35, [], 35⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7677832978 309237645312 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3545 (mod 131072): B = 8364388114 (mod 309237645312), clock 35, endpoint 94311992 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨8364388114, 309237645312⟩, 35, [], 35⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8364388114 309237645312 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3633 (mod 131072): B = 8572006162 (mod 309237645312), clock 35, endpoint 96652973 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨8572006162, 309237645312⟩, 35, [], 35⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8572006162 309237645312 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3878 (mod 131072): B = 9150033682 (mod 309237645312), clock 35, endpoint 103170476 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨9150033682, 309237645312⟩, 35, [], 35⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9150033682 309237645312 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4002 (mod 131072): B = 9442586386 (mod 309237645312), clock 35, endpoint 35489711 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨9442586386, 309237645312⟩, 35, [], 35⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9442586386 309237645312 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4033 (mod 131072): B = 9515724562 (mod 309237645312), clock 35, endpoint 321881384 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨9515724562, 309237645312⟩, 35, [], 35⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9515724562 309237645312 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4168 (mod 131072): B = 9834229522 (mod 309237645312), clock 35, endpoint 4106855 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨9834229522, 309237645312⟩, 35, [], 35⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9834229522 309237645312 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4184 (mod 131072): B = 9871978258 (mod 309237645312), clock 35, endpoint 111310706 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨9871978258, 309237645312⟩, 35, [], 35⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9871978258 309237645312 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4251 (mod 131072): B = 10030051090 (mod 309237645312), clock 35, endpoint 37697681 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨10030051090, 309237645312⟩, 35, [], 35⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10030051090 309237645312 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4737 (mod 131072): B = 11176668946 (mod 309237645312), clock 35, endpoint 42007214 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨11176668946, 309237645312⟩, 35, [], 35⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11176668946 309237645312 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5102 (mod 131072): B = 12037811986 (mod 309237645312), clock 35, endpoint 15081266 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨12037811986, 309237645312⟩, 35, [], 35⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12037811986 309237645312 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5259 (mod 131072): B = 12408221458 (mod 309237645312), clock 35, endpoint 15545324 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨12408221458, 309237645312⟩, 35, [], 35⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12408221458 309237645312 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5457 (mod 131072): B = 12875362066 (mod 309237645312), clock 35, endpoint 435525356 + 10460353203 z. -/
def route36 : Chain :=
  ⟨⟨12875362066, 309237645312⟩, 35, [], 35⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12875362066 309237645312 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5580 (mod 131072): B = 13165555474 (mod 309237645312), clock 35, endpoint 16494131 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨13165555474, 309237645312⟩, 35, [], 35⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13165555474 309237645312 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6201 (mod 131072): B = 14630678290 (mod 309237645312), clock 35, endpoint 164967050 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨14630678290, 309237645312⟩, 35, [], 35⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14630678290 309237645312 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6563 (mod 131072): B = 15484743442 (mod 309237645312), clock 35, endpoint 58198997 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨15484743442, 309237645312⟩, 35, [], 35⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15484743442 309237645312 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6839 (mod 131072): B = 16135909138 (mod 309237645312), clock 35, endpoint 181939157 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨16135909138, 309237645312⟩, 35, [], 35⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16135909138 309237645312 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6920 (mod 131072): B = 16327012114 (mod 309237645312), clock 35, endpoint 6818294 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨16327012114, 309237645312⟩, 35, [], 35⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16327012114 309237645312 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6986 (mod 131072): B = 16482725650 (mod 309237645312), clock 35, endpoint 185849660 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨16482725650, 309237645312⟩, 35, [], 35⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16482725650 309237645312 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7012 (mod 131072): B = 16544067346 (mod 309237645312), clock 35, endpoint 20726813 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨16544067346, 309237645312⟩, 35, [], 35⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16544067346 309237645312 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7313 (mod 131072): B = 17254215442 (mod 309237645312), clock 35, endpoint 64849511 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨17254215442, 309237645312⟩, 35, [], 35⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17254215442 309237645312 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7734 (mod 131072): B = 18247479058 (mod 309237645312), clock 35, endpoint 68582666 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨18247479058, 309237645312⟩, 35, [], 35⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18247479058 309237645312 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7738 (mod 131072): B = 18256916242 (mod 309237645312), clock 35, endpoint 68618135 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨18256916242, 309237645312⟩, 35, [], 35⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18256916242 309237645312 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7916 (mod 131072): B = 18676870930 (mod 309237645312), clock 35, endpoint 210589571 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨18676870930, 309237645312⟩, 35, [], 35⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18676870930 309237645312 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7943 (mod 131072): B = 18740571922 (mod 309237645312), clock 35, endpoint 211307825 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨18740571922, 309237645312⟩, 35, [], 35⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18740571922 309237645312 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 8010 (mod 131072): B = 18898644754 (mod 309237645312), clock 35, endpoint 639270488 + 10460353203 z. -/
def route49 : Chain :=
  ⟨⟨18898644754, 309237645312⟩, 35, [], 35⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18898644754 309237645312 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 8331 (mod 131072): B = 19655978770 (mod 309237645312), clock 35, endpoint 73876475 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨19655978770, 309237645312⟩, 35, [], 35⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19655978770 309237645312 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 8350 (mod 131072): B = 19700805394 (mod 309237645312), clock 35, endpoint 74044955 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨19700805394, 309237645312⟩, 35, [], 35⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19700805394 309237645312 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 8519 (mod 131072): B = 20099526418 (mod 309237645312), clock 35, endpoint 679891826 + 10460353203 z. -/
def route52 : Chain :=
  ⟨⟨20099526418, 309237645312⟩, 35, [], 35⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20099526418 309237645312 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8561 (mod 131072): B = 20198616850 (mod 309237645312), clock 35, endpoint 75915965 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨20198616850, 309237645312⟩, 35, [], 35⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20198616850 309237645312 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8695 (mod 131072): B = 20514762514 (mod 309237645312), clock 35, endpoint 77104190 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨20514762514, 309237645312⟩, 35, [], 35⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20514762514 309237645312 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8745 (mod 131072): B = 20632727314 (mod 309237645312), clock 35, endpoint 6281352137 + 94143178827 z. -/
def route55 : Chain :=
  ⟨⟨20632727314, 309237645312⟩, 35, [], 35⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20632727314 309237645312 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 8840 (mod 131072): B = 20856860434 (mod 309237645312), clock 35, endpoint 78389957 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨20856860434, 309237645312⟩, 35, [], 35⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20856860434 309237645312 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 9047 (mod 131072): B = 21345234706 (mod 309237645312), clock 35, endpoint 80225498 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨21345234706, 309237645312⟩, 35, [], 35⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21345234706 309237645312 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 9312 (mod 131072): B = 21970448146 (mod 309237645312), clock 35, endpoint 27525116 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨21970448146, 309237645312⟩, 35, [], 35⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21970448146 309237645312 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 9500 (mod 131072): B = 22413995794 (mod 309237645312), clock 35, endpoint 28080803 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨22413995794, 309237645312⟩, 35, [], 35⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22413995794 309237645312 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 9606 (mod 131072): B = 22664081170 (mod 309237645312), clock 35, endpoint 85182347 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨22664081170, 309237645312⟩, 35, [], 35⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22664081170 309237645312 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 9659 (mod 131072): B = 22789123858 (mod 309237645312), clock 35, endpoint 770870846 + 10460353203 z. -/
def route61 : Chain :=
  ⟨⟨22789123858, 309237645312⟩, 35, [], 35⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22789123858 309237645312 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 9719 (mod 131072): B = 22930681618 (mod 309237645312), clock 35, endpoint 258553073 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨22930681618, 309237645312⟩, 35, [], 35⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22930681618 309237645312 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 9852 (mod 131072): B = 23244467986 (mod 309237645312), clock 35, endpoint 29121239 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨23244467986, 309237645312⟩, 35, [], 35⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23244467986 309237645312 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 9899 (mod 131072): B = 23355354898 (mod 309237645312), clock 35, endpoint 263341442 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨23355354898, 309237645312⟩, 35, [], 35⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23355354898 309237645312 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 10473 (mod 131072): B = 24709590802 (mod 309237645312), clock 35, endpoint 278611022 + 3486784401 z. -/
def route65 : Chain :=
  ⟨⟨24709590802, 309237645312⟩, 35, [], 35⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24709590802 309237645312 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 10712 (mod 131072): B = 25273462546 (mod 309237645312), clock 35, endpoint 94989638 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨25273462546, 309237645312⟩, 35, [], 35⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25273462546 309237645312 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 10850 (mod 131072): B = 25599045394 (mod 309237645312), clock 35, endpoint 96213332 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨25599045394, 309237645312⟩, 35, [], 35⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25599045394 309237645312 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 10961 (mod 131072): B = 25860927250 (mod 309237645312), clock 35, endpoint 97197608 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨25860927250, 309237645312⟩, 35, [], 35⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25860927250 309237645312 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 11009 (mod 131072): B = 25974173458 (mod 309237645312), clock 35, endpoint 292869722 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨25974173458, 309237645312⟩, 35, [], 35⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25974173458 309237645312 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 11097 (mod 131072): B = 26181791506 (mod 309237645312), clock 35, endpoint 295210703 + 3486784401 z. -/
def route70 : Chain :=
  ⟨⟨26181791506, 309237645312⟩, 35, [], 35⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26181791506 309237645312 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 11441 (mod 131072): B = 26993389330 (mod 309237645312), clock 35, endpoint 913085426 + 10460353203 z. -/
def route71 : Chain :=
  ⟨⟨26993389330, 309237645312⟩, 35, [], 35⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26993389330 309237645312 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 11497 (mod 131072): B = 27125509906 (mod 309237645312), clock 35, endpoint 917554574 + 10460353203 z. -/
def route72 : Chain :=
  ⟨⟨27125509906, 309237645312⟩, 35, [], 35⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27125509906 309237645312 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 11626 (mod 131072): B = 27429859090 (mod 309237645312), clock 35, endpoint 927849566 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨27429859090, 309237645312⟩, 35, [], 35⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27429859090 309237645312 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 11800 (mod 131072): B = 27840376594 (mod 309237645312), clock 35, endpoint 34879106 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨27840376594, 309237645312⟩, 35, [], 35⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27840376594 309237645312 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 11960 (mod 131072): B = 28217863954 (mod 309237645312), clock 35, endpoint 106056092 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨28217863954, 309237645312⟩, 35, [], 35⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28217863954 309237645312 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 12328 (mod 131072): B = 29086084882 (mod 309237645312), clock 35, endpoint 36439760 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨29086084882, 309237645312⟩, 35, [], 35⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29086084882 309237645312 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 12566 (mod 131072): B = 29647597330 (mod 309237645312), clock 35, endpoint 37143236 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨29647597330, 309237645312⟩, 35, [], 35⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29647597330 309237645312 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 12572 (mod 131072): B = 29661753106 (mod 309237645312), clock 35, endpoint 111482912 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨29661753106, 309237645312⟩, 35, [], 35⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29661753106 309237645312 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 13070 (mod 131072): B = 30836682514 (mod 309237645312), clock 35, endpoint 115898852 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨30836682514, 309237645312⟩, 35, [], 35⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30836682514 309237645312 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 13338 (mod 131072): B = 31468973842 (mod 309237645312), clock 35, endpoint 118275302 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨31468973842, 309237645312⟩, 35, [], 35⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31468973842 309237645312 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 13382 (mod 131072): B = 31572782866 (mod 309237645312), clock 35, endpoint 355996397 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨31572782866, 309237645312⟩, 35, [], 35⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31572782866 309237645312 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 13384 (mod 131072): B = 31577501458 (mod 309237645312), clock 35, endpoint 39561068 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨31577501458, 309237645312⟩, 35, [], 35⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31577501458 309237645312 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 13691 (mod 131072): B = 32301805330 (mod 309237645312), clock 35, endpoint 364216430 + 3486784401 z. -/
def route83 : Chain :=
  ⟨⟨32301805330, 309237645312⟩, 35, [], 35⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32301805330 309237645312 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 13802 (mod 131072): B = 32563687186 (mod 309237645312), clock 35, endpoint 367169258 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨32563687186, 309237645312⟩, 35, [], 35⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32563687186 309237645312 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 14023 (mod 131072): B = 33085091602 (mod 309237645312), clock 35, endpoint 124349438 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨33085091602, 309237645312⟩, 35, [], 35⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33085091602 309237645312 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 14135 (mod 131072): B = 33349332754 (mod 309237645312), clock 35, endpoint 376027742 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨33349332754, 309237645312⟩, 35, [], 35⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33349332754 309237645312 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 14136 (mod 131072): B = 33351692050 (mod 309237645312), clock 35, endpoint 376054346 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨33351692050, 309237645312⟩, 35, [], 35⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33351692050 309237645312 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 14362 (mod 131072): B = 33884892946 (mod 309237645312), clock 35, endpoint 382066409 + 3486784401 z. -/
def route88 : Chain :=
  ⟨⟨33884892946, 309237645312⟩, 35, [], 35⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33884892946 309237645312 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 14444 (mod 131072): B = 34078355218 (mod 309237645312), clock 35, endpoint 128082593 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨34078355218, 309237645312⟩, 35, [], 35⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34078355218 309237645312 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 14582 (mod 131072): B = 34403938066 (mod 309237645312), clock 35, endpoint 129306287 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨34403938066, 309237645312⟩, 35, [], 35⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34403938066 309237645312 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 14626 (mod 131072): B = 34507747090 (mod 309237645312), clock 35, endpoint 389089352 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨34507747090, 309237645312⟩, 35, [], 35⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34507747090 309237645312 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 14777 (mod 131072): B = 34864000786 (mod 309237645312), clock 35, endpoint 131035421 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨34864000786, 309237645312⟩, 35, [], 35⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34864000786 309237645312 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 14816 (mod 131072): B = 34956013330 (mod 309237645312), clock 35, endpoint 43793750 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨34956013330, 309237645312⟩, 35, [], 35⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34956013330 309237645312 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 14986 (mod 131072): B = 35357093650 (mod 309237645312), clock 35, endpoint 398666090 + 3486784401 z. -/
def route94 : Chain :=
  ⟨⟨35357093650, 309237645312⟩, 35, [], 35⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35357093650 309237645312 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 15054 (mod 131072): B = 35517525778 (mod 309237645312), clock 35, endpoint 44497226 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨35517525778, 309237645312⟩, 35, [], 35⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35517525778 309237645312 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 15099 (mod 131072): B = 35623694098 (mod 309237645312), clock 35, endpoint 1205016365 + 10460353203 z. -/
def route96 : Chain :=
  ⟨⟨35623694098, 309237645312⟩, 35, [], 35⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35623694098 309237645312 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 15291 (mod 131072): B = 36076678930 (mod 309237645312), clock 35, endpoint 406779716 + 3486784401 z. -/
def route97 : Chain :=
  ⟨⟨36076678930, 309237645312⟩, 35, [], 35⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36076678930 309237645312 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 15318 (mod 131072): B = 36140379922 (mod 309237645312), clock 35, endpoint 45277553 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨36140379922, 309237645312⟩, 35, [], 35⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36140379922 309237645312 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 15532 (mod 131072): B = 36645269266 (mod 309237645312), clock 35, endpoint 45910091 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨36645269266, 309237645312⟩, 35, [], 35⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36645269266 309237645312 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 15854 (mod 131072): B = 37404962578 (mod 309237645312), clock 35, endpoint 15620618 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨37404962578, 309237645312⟩, 35, [], 35⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37404962578 309237645312 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 15937 (mod 131072): B = 37600784146 (mod 309237645312), clock 35, endpoint 141321548 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨37600784146, 309237645312⟩, 35, [], 35⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37600784146 309237645312 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 16060 (mod 131072): B = 37890977554 (mod 309237645312), clock 35, endpoint 47470745 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨37890977554, 309237645312⟩, 35, [], 35⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37890977554 309237645312 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 16266 (mod 131072): B = 38376992530 (mod 309237645312), clock 35, endpoint 144238907 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨38376992530, 309237645312⟩, 35, [], 35⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38376992530 309237645312 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 16455 (mod 131072): B = 38822899474 (mod 309237645312), clock 35, endpoint 48638279 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨38822899474, 309237645312⟩, 35, [], 35⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38822899474 309237645312 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 16606 (mod 131072): B = 39179153170 (mod 309237645312), clock 35, endpoint 147253808 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨39179153170, 309237645312⟩, 35, [], 35⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39179153170 309237645312 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 16608 (mod 131072): B = 39183871762 (mod 309237645312), clock 35, endpoint 16363505 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨39183871762, 309237645312⟩, 35, [], 35⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39183871762 309237645312 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 16776 (mod 131072): B = 39580233490 (mod 309237645312), clock 35, endpoint 49587086 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨39580233490, 309237645312⟩, 35, [], 35⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39580233490 309237645312 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 16807 (mod 131072): B = 39653371666 (mod 309237645312), clock 35, endpoint 49678715 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨39653371666, 309237645312⟩, 35, [], 35⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39653371666 309237645312 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 17511 (mod 131072): B = 41314316050 (mod 309237645312), clock 35, endpoint 51759587 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨41314316050, 309237645312⟩, 35, [], 35⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41314316050 309237645312 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 17686 (mod 131072): B = 41727192850 (mod 309237645312), clock 35, endpoint 156830546 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨41727192850, 309237645312⟩, 35, [], 35⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41727192850 309237645312 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 17806 (mod 131072): B = 42010308370 (mod 309237645312), clock 35, endpoint 52631543 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨42010308370, 309237645312⟩, 35, [], 35⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42010308370 309237645312 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 18358 (mod 131072): B = 43312639762 (mod 309237645312), clock 35, endpoint 488368217 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨43312639762, 309237645312⟩, 35, [], 35⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43312639762 309237645312 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 18471 (mod 131072): B = 43579240210 (mod 309237645312), clock 35, endpoint 1474122746 + 10460353203 z. -/
def route113 : Chain :=
  ⟨⟨43579240210, 309237645312⟩, 35, [], 35⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43579240210 309237645312 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 18758 (mod 131072): B = 44256358162 (mod 309237645312), clock 35, endpoint 166336346 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨44256358162, 309237645312⟩, 35, [], 35⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44256358162 309237645312 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 19319 (mod 131072): B = 45579923218 (mod 309237645312), clock 35, endpoint 4625395103 + 31381059609 z. -/
def route115 : Chain :=
  ⟨⟨45579923218, 309237645312⟩, 35, [], 35⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45579923218 309237645312 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 19420 (mod 131072): B = 45818212114 (mod 309237645312), clock 35, endpoint 172206533 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨45818212114, 309237645312⟩, 35, [], 35⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45818212114 309237645312 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 19512 (mod 131072): B = 46035267346 (mod 309237645312), clock 35, endpoint 173022329 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨46035267346, 309237645312⟩, 35, [], 35⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46035267346 309237645312 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 19521 (mod 131072): B = 46056501010 (mod 309237645312), clock 35, endpoint 57700712 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨46056501010, 309237645312⟩, 35, [], 35⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46056501010 309237645312 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 19527 (mod 131072): B = 46070656786 (mod 309237645312), clock 35, endpoint 173155340 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨46070656786, 309237645312⟩, 35, [], 35⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46070656786 309237645312 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 19753 (mod 131072): B = 46603857682 (mod 309237645312), clock 35, endpoint 175159361 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨46603857682, 309237645312⟩, 35, [], 35⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46603857682 309237645312 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 19785 (mod 131072): B = 46679355154 (mod 309237645312), clock 35, endpoint 58481039 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨46679355154, 309237645312⟩, 35, [], 35⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46679355154 309237645312 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 19803 (mod 131072): B = 46721822482 (mod 309237645312), clock 35, endpoint 175602728 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨46721822482, 309237645312⟩, 35, [], 35⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46721822482 309237645312 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 20002 (mod 131072): B = 47191322386 (mod 309237645312), clock 35, endpoint 177367331 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨47191322386, 309237645312⟩, 35, [], 35⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47191322386 309237645312 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 20030 (mod 131072): B = 47257382674 (mod 309237645312), clock 35, endpoint 59205206 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨47257382674, 309237645312⟩, 35, [], 35⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47257382674 309237645312 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 20827 (mod 131072): B = 49137741586 (mod 309237645312), clock 35, endpoint 554048687 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨49137741586, 309237645312⟩, 35, [], 35⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49137741586 309237645312 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 21047 (mod 131072): B = 49656786706 (mod 309237645312), clock 35, endpoint 186633713 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨49656786706, 309237645312⟩, 35, [], 35⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49656786706 309237645312 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 21280 (mod 131072): B = 50206502674 (mod 309237645312), clock 35, endpoint 188699807 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨50206502674, 309237645312⟩, 35, [], 35⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50206502674 309237645312 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 22011 (mod 131072): B = 51931148050 (mod 309237645312), clock 35, endpoint 1756636553 + 10460353203 z. -/
def route128 : Chain :=
  ⟨⟨51931148050, 309237645312⟩, 35, [], 35⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51931148050 309237645312 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 22071 (mod 131072): B = 52072705810 (mod 309237645312), clock 35, endpoint 587141642 + 3486784401 z. -/
def route129 : Chain :=
  ⟨⟨52072705810, 309237645312⟩, 35, [], 35⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52072705810 309237645312 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 22280 (mod 131072): B = 52565798674 (mod 309237645312), clock 35, endpoint 65855720 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨52565798674, 309237645312⟩, 35, [], 35⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52565798674 309237645312 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 22404 (mod 131072): B = 52858351378 (mod 309237645312), clock 35, endpoint 596000126 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨52858351378, 309237645312⟩, 35, [], 35⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52858351378 309237645312 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 22499 (mod 131072): B = 53082484498 (mod 309237645312), clock 35, endpoint 66503036 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨53082484498, 309237645312⟩, 35, [], 35⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53082484498 309237645312 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 22570 (mod 131072): B = 53249994514 (mod 309237645312), clock 35, endpoint 600416066 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨53249994514, 309237645312⟩, 35, [], 35⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53249994514 309237645312 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 22782 (mod 131072): B = 53750165266 (mod 309237645312), clock 35, endpoint 67339523 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨53750165266, 309237645312⟩, 35, [], 35⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53750165266 309237645312 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 22996 (mod 131072): B = 54255054610 (mod 309237645312), clock 35, endpoint 67972061 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨54255054610, 309237645312⟩, 35, [], 35⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54255054610 309237645312 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 23401 (mod 131072): B = 55210569490 (mod 309237645312), clock 35, endpoint 207507458 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨55210569490, 309237645312⟩, 35, [], 35⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55210569490 309237645312 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 23489 (mod 131072): B = 55418187538 (mod 309237645312), clock 35, endpoint 208287785 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨55418187538, 309237645312⟩, 35, [], 35⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55418187538 309237645312 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 23734 (mod 131072): B = 55996215058 (mod 309237645312), clock 35, endpoint 210460286 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨55996215058, 309237645312⟩, 35, [], 35⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55996215058 309237645312 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 23736 (mod 131072): B = 56000933650 (mod 309237645312), clock 35, endpoint 631434062 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨56000933650, 309237645312⟩, 35, [], 35⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56000933650 309237645312 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 23768 (mod 131072): B = 56076431122 (mod 309237645312), clock 35, endpoint 210761777 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨56076431122, 309237645312⟩, 35, [], 35⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56076431122 309237645312 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 23822 (mod 131072): B = 56203833106 (mod 309237645312), clock 35, endpoint 211240613 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨56203833106, 309237645312⟩, 35, [], 35⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56203833106 309237645312 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 23887 (mod 131072): B = 56357187346 (mod 309237645312), clock 35, endpoint 211816991 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨56357187346, 309237645312⟩, 35, [], 35⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56357187346 309237645312 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 24072 (mod 131072): B = 56793657106 (mod 309237645312), clock 35, endpoint 23717495 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨56793657106, 309237645312⟩, 35, [], 35⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56793657106 309237645312 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 24352 (mod 131072): B = 57454259986 (mod 309237645312), clock 35, endpoint 647820929 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨57454259986, 309237645312⟩, 35, [], 35⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57454259986 309237645312 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 24641 (mod 131072): B = 58136096530 (mod 309237645312), clock 35, endpoint 218502974 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨58136096530, 309237645312⟩, 35, [], 35⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58136096530 309237645312 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 24975 (mod 131072): B = 58924101394 (mod 309237645312), clock 35, endpoint 73821557 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨58924101394, 309237645312⟩, 35, [], 35⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58924101394 309237645312 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 25128 (mod 131072): B = 59285073682 (mod 309237645312), clock 35, endpoint 24757931 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨59285073682, 309237645312⟩, 35, [], 35⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59285073682 309237645312 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 25150 (mod 131072): B = 59336978194 (mod 309237645312), clock 35, endpoint 223016456 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨59336978194, 309237645312⟩, 35, [], 35⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59336978194 309237645312 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 25257 (mod 131072): B = 59589422866 (mod 309237645312), clock 35, endpoint 223965263 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨59589422866, 309237645312⟩, 35, [], 35⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59589422866 309237645312 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 25806 (mod 131072): B = 60884676370 (mod 309237645312), clock 35, endpoint 25425938 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨60884676370, 309237645312⟩, 35, [], 35⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60884676370 309237645312 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 25824 (mod 131072): B = 60927143698 (mod 309237645312), clock 35, endpoint 76331018 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨60927143698, 309237645312⟩, 35, [], 35⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60927143698 309237645312 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 26024 (mod 131072): B = 61399002898 (mod 309237645312), clock 35, endpoint 76922174 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨61399002898, 309237645312⟩, 35, [], 35⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61399002898 309237645312 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 26379 (mod 131072): B = 62236552978 (mod 309237645312), clock 35, endpoint 233914430 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨62236552978, 309237645312⟩, 35, [], 35⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62236552978 309237645312 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 26388 (mod 131072): B = 62257786642 (mod 309237645312), clock 35, endpoint 701982713 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨62257786642, 309237645312⟩, 35, [], 35⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62257786642 309237645312 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 26398 (mod 131072): B = 62281379602 (mod 309237645312), clock 35, endpoint 234082910 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨62281379602, 309237645312⟩, 35, [], 35⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62281379602 309237645312 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 26407 (mod 131072): B = 62302613266 (mod 309237645312), clock 35, endpoint 78054239 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨62302613266, 309237645312⟩, 35, [], 35⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62302613266 309237645312 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 26620 (mod 131072): B = 62805143314 (mod 309237645312), clock 35, endpoint 236051462 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨62805143314, 309237645312⟩, 35, [], 35⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62805143314 309237645312 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 26728 (mod 131072): B = 63059947282 (mod 309237645312), clock 35, endpoint 79003046 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨63059947282, 309237645312⟩, 35, [], 35⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63059947282 309237645312 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 26840 (mod 131072): B = 63324188434 (mod 309237645312), clock 35, endpoint 714006839 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨63324188434, 309237645312⟩, 35, [], 35⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63324188434 309237645312 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 26985 (mod 131072): B = 63666286354 (mod 309237645312), clock 35, endpoint 79762682 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨63666286354, 309237645312⟩, 35, [], 35⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63666286354 309237645312 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 27292 (mod 131072): B = 64390590226 (mod 309237645312), clock 35, endpoint 6534278687 + 31381059609 z. -/
def route161 : Chain :=
  ⟨⟨64390590226, 309237645312⟩, 35, [], 35⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64390590226 309237645312 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 27466 (mod 131072): B = 64801107730 (mod 309237645312), clock 35, endpoint 243553241 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨64801107730, 309237645312⟩, 35, [], 35⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64801107730 309237645312 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 27500 (mod 131072): B = 64881323794 (mod 309237645312), clock 35, endpoint 243854732 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨64881323794, 309237645312⟩, 35, [], 35⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64881323794 309237645312 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 27546 (mod 131072): B = 64989851410 (mod 309237645312), clock 35, endpoint 732787886 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨64989851410, 309237645312⟩, 35, [], 35⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64989851410 309237645312 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 27761 (mod 131072): B = 65497100050 (mod 309237645312), clock 35, endpoint 2215521983 + 10460353203 z. -/
def route165 : Chain :=
  ⟨⟨65497100050, 309237645312⟩, 35, [], 35⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65497100050 309237645312 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 27896 (mod 131072): B = 65815605010 (mod 309237645312), clock 35, endpoint 82455401 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨65815605010, 309237645312⟩, 35, [], 35⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65815605010 309237645312 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 28217 (mod 131072): B = 66572939026 (mod 309237645312), clock 35, endpoint 83404208 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨66572939026, 309237645312⟩, 35, [], 35⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66572939026 309237645312 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 29479 (mod 131072): B = 69550370578 (mod 309237645312), clock 35, endpoint 261403220 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨69550370578, 309237645312⟩, 35, [], 35⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69550370578 309237645312 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 29914 (mod 131072): B = 70576664338 (mod 309237645312), clock 35, endpoint 795781550 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨70576664338, 309237645312⟩, 35, [], 35⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70576664338 309237645312 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 30161 (mod 131072): B = 71159410450 (mod 309237645312), clock 35, endpoint 2407056770 + 10460353203 z. -/
def route170 : Chain :=
  ⟨⟨71159410450, 309237645312⟩, 35, [], 35⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71159410450 309237645312 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 30199 (mod 131072): B = 71249063698 (mod 309237645312), clock 35, endpoint 267787712 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨71249063698, 309237645312⟩, 35, [], 35⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71249063698 309237645312 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 30308 (mod 131072): B = 71506226962 (mod 309237645312), clock 35, endpoint 806262761 + 3486784401 z. -/
def route172 : Chain :=
  ⟨⟨71506226962, 309237645312⟩, 35, [], 35⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71506226962 309237645312 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 30572 (mod 131072): B = 72129081106 (mod 309237645312), clock 35, endpoint 813285704 + 3486784401 z. -/
def route173 : Chain :=
  ⟨⟨72129081106, 309237645312⟩, 35, [], 35⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72129081106 309237645312 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 30865 (mod 131072): B = 72820354834 (mod 309237645312), clock 35, endpoint 273693368 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨72820354834, 309237645312⟩, 35, [], 35⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72820354834 309237645312 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 30953 (mod 131072): B = 73027972882 (mod 309237645312), clock 35, endpoint 274473695 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨73027972882, 309237645312⟩, 35, [], 35⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73027972882 309237645312 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 30968 (mod 131072): B = 73063362322 (mod 309237645312), clock 35, endpoint 274606706 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨73063362322, 309237645312⟩, 35, [], 35⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73063362322 309237645312 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 31130 (mod 131072): B = 73445568274 (mod 309237645312), clock 35, endpoint 828129647 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨73445568274, 309237645312⟩, 35, [], 35⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73445568274 309237645312 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 31214 (mod 131072): B = 73643749138 (mod 309237645312), clock 35, endpoint 92262692 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨73643749138, 309237645312⟩, 35, [], 35⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73643749138 309237645312 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 31263 (mod 131072): B = 73759354642 (mod 309237645312), clock 35, endpoint 277222574 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨73759354642, 309237645312⟩, 35, [], 35⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73759354642 309237645312 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 31310 (mod 131072): B = 73870241554 (mod 309237645312), clock 35, endpoint 30848816 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨73870241554, 309237645312⟩, 35, [], 35⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73870241554 309237645312 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 31351 (mod 131072): B = 73966972690 (mod 309237645312), clock 35, endpoint 278002901 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨73966972690, 309237645312⟩, 35, [], 35⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73966972690 309237645312 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 32105 (mod 131072): B = 75745881874 (mod 309237645312), clock 35, endpoint 284688884 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨75745881874, 309237645312⟩, 35, [], 35⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75745881874 309237645312 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 32470 (mod 131072): B = 76607024914 (mod 309237645312), clock 35, endpoint 95975156 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨76607024914, 309237645312⟩, 35, [], 35⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76607024914 309237645312 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 32476 (mod 131072): B = 76621180690 (mod 309237645312), clock 35, endpoint 287978672 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨76621180690, 309237645312⟩, 35, [], 35⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76621180690 309237645312 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 32599 (mod 131072): B = 76911374098 (mod 309237645312), clock 35, endpoint 289069355 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨76911374098, 309237645312⟩, 35, [], 35⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76911374098 309237645312 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 32664 (mod 131072): B = 77064728338 (mod 309237645312), clock 35, endpoint 2606811599 + 10460353203 z. -/
def route186 : Chain :=
  ⟨⟨77064728338, 309237645312⟩, 35, [], 35⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77064728338 309237645312 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 32734 (mod 131072): B = 77229879058 (mod 309237645312), clock 35, endpoint 96755483 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨77229879058, 309237645312⟩, 35, [], 35⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77229879058 309237645312 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 32796 (mod 131072): B = 77376155410 (mod 309237645312), clock 35, endpoint 872448671 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨77376155410, 309237645312⟩, 35, [], 35⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77376155410 309237645312 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 33044 (mod 131072): B = 77961260818 (mod 309237645312), clock 35, endpoint 32557259 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨77961260818, 309237645312⟩, 35, [], 35⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77961260818 309237645312 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 33288 (mod 131072): B = 78536929042 (mod 309237645312), clock 35, endpoint 98392988 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨78536929042, 309237645312⟩, 35, [], 35⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78536929042 309237645312 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 33537 (mod 131072): B = 79124393746 (mod 309237645312), clock 35, endpoint 2676482372 + 10460353203 z. -/
def route191 : Chain :=
  ⟨⟨79124393746, 309237645312⟩, 35, [], 35⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79124393746 309237645312 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 34011 (mod 131072): B = 80242700050 (mod 309237645312), clock 35, endpoint 904770164 + 3486784401 z. -/
def route192 : Chain :=
  ⟨⟨80242700050, 309237645312⟩, 35, [], 35⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80242700050 309237645312 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 34065 (mod 131072): B = 80370102034 (mod 309237645312), clock 35, endpoint 302068892 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨80370102034, 309237645312⟩, 35, [], 35⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80370102034 309237645312 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 34427 (mod 131072): B = 81224167186 (mod 309237645312), clock 35, endpoint 8242529564 + 31381059609 z. -/
def route194 : Chain :=
  ⟨⟨81224167186, 309237645312⟩, 35, [], 35⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81224167186 309237645312 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 34842 (mod 131072): B = 82203275026 (mod 309237645312), clock 35, endpoint 308958824 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨82203275026, 309237645312⟩, 35, [], 35⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82203275026 309237645312 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 34958 (mod 131072): B = 82476953362 (mod 309237645312), clock 35, endpoint 103329146 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨82476953362, 309237645312⟩, 35, [], 35⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82476953362 309237645312 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 35089 (mod 131072): B = 82786021138 (mod 309237645312), clock 35, endpoint 933447179 + 3486784401 z. -/
def route197 : Chain :=
  ⟨⟨82786021138, 309237645312⟩, 35, [], 35⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82786021138 309237645312 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 35255 (mod 131072): B = 83177664274 (mod 309237645312), clock 35, endpoint 937863119 + 3486784401 z. -/
def route198 : Chain :=
  ⟨⟨83177664274, 309237645312⟩, 35, [], 35⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83177664274 309237645312 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 35360 (mod 131072): B = 83425390354 (mod 309237645312), clock 35, endpoint 104517371 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨83425390354, 309237645312⟩, 35, [], 35⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83425390354 309237645312 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 35548 (mod 131072): B = 83868938002 (mod 309237645312), clock 35, endpoint 945657524 + 3486784401 z. -/
def route200 : Chain :=
  ⟨⟨83868938002, 309237645312⟩, 35, [], 35⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83868938002 309237645312 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 35713 (mod 131072): B = 84258221842 (mod 309237645312), clock 35, endpoint 950046860 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨84258221842, 309237645312⟩, 35, [], 35⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84258221842 309237645312 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 36075 (mod 131072): B = 85112286994 (mod 309237645312), clock 35, endpoint 959676803 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨85112286994, 309237645312⟩, 35, [], 35⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85112286994 309237645312 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 36129 (mod 131072): B = 85239688978 (mod 309237645312), clock 35, endpoint 961113314 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨85239688978, 309237645312⟩, 35, [], 35⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85239688978 309237645312 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 36183 (mod 131072): B = 85367090962 (mod 309237645312), clock 35, endpoint 106949981 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨85367090962, 309237645312⟩, 35, [], 35⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85367090962 309237645312 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 36327 (mod 131072): B = 85706829586 (mod 309237645312), clock 35, endpoint 322126841 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨85706829586, 309237645312⟩, 35, [], 35⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85706829586 309237645312 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 36379 (mod 131072): B = 85829512978 (mod 309237645312), clock 35, endpoint 967763828 + 3486784401 z. -/
def route206 : Chain :=
  ⟨⟨85829512978, 309237645312⟩, 35, [], 35⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85829512978 309237645312 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 36396 (mod 131072): B = 85869621010 (mod 309237645312), clock 35, endpoint 2904648194 + 10460353203 z. -/
def route207 : Chain :=
  ⟨⟨85869621010, 309237645312⟩, 35, [], 35⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85869621010 309237645312 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 36937 (mod 131072): B = 87146000146 (mod 309237645312), clock 35, endpoint 109178642 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨87146000146, 309237645312⟩, 35, [], 35⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87146000146 309237645312 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 37350 (mod 131072): B = 88120389394 (mod 309237645312), clock 35, endpoint 993594422 + 3486784401 z. -/
def route209 : Chain :=
  ⟨⟨88120389394, 309237645312⟩, 35, [], 35⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88120389394 309237645312 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 37575 (mod 131072): B = 88651230994 (mod 309237645312), clock 35, endpoint 333193295 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨88651230994, 309237645312⟩, 35, [], 35⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88651230994 309237645312 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 37577 (mod 131072): B = 88655949586 (mod 309237645312), clock 35, endpoint 999633089 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨88655949586, 309237645312⟩, 35, [], 35⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88655949586 309237645312 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 37595 (mod 131072): B = 88698416914 (mod 309237645312), clock 35, endpoint 1000111925 + 3486784401 z. -/
def route212 : Chain :=
  ⟨⟨88698416914, 309237645312⟩, 35, [], 35⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88698416914 309237645312 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 37623 (mod 131072): B = 88764477202 (mod 309237645312), clock 35, endpoint 1000856783 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨88764477202, 309237645312⟩, 35, [], 35⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88764477202 309237645312 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 37710 (mod 131072): B = 88969735954 (mod 309237645312), clock 35, endpoint 111463463 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨88969735954, 309237645312⟩, 35, [], 35⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88969735954 309237645312 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 37848 (mod 131072): B = 89295318802 (mod 309237645312), clock 35, endpoint 111871361 + 387420489 z. -/
def route215 : Chain :=
  ⟨⟨89295318802, 309237645312⟩, 35, [], 35⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89295318802 309237645312 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 38042 (mod 131072): B = 89753022226 (mod 309237645312), clock 35, endpoint 337334348 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨89753022226, 309237645312⟩, 35, [], 35⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89753022226 309237645312 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 38329 (mod 131072): B = 90430140178 (mod 309237645312), clock 35, endpoint 339879278 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨90430140178, 309237645312⟩, 35, [], 35⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90430140178 309237645312 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 38506 (mod 131072): B = 90847735570 (mod 309237645312), clock 35, endpoint 1024346396 + 3486784401 z. -/
def route218 : Chain :=
  ⟨⟨90847735570, 309237645312⟩, 35, [], 35⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90847735570 309237645312 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 38671 (mod 131072): B = 91237019410 (mod 309237645312), clock 35, endpoint 114303971 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨91237019410, 309237645312⟩, 35, [], 35⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91237019410 309237645312 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 38674 (mod 131072): B = 91244097298 (mod 309237645312), clock 35, endpoint 1028815541 + 3486784401 z. -/
def route220 : Chain :=
  ⟨⟨91244097298, 309237645312⟩, 35, [], 35⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91244097298 309237645312 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 38705 (mod 131072): B = 91317235474 (mod 309237645312), clock 35, endpoint 1029640205 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨91317235474, 309237645312⟩, 35, [], 35⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91317235474 309237645312 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 38779 (mod 131072): B = 91491823378 (mod 309237645312), clock 35, endpoint 1031608757 + 3486784401 z. -/
def route222 : Chain :=
  ⟨⟨91491823378, 309237645312⟩, 35, [], 35⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91491823378 309237645312 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 38839 (mod 131072): B = 91633381138 (mod 309237645312), clock 35, endpoint 1033204880 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨91633381138, 309237645312⟩, 35, [], 35⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91633381138 309237645312 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 39356 (mod 131072): B = 92853137170 (mod 309237645312), clock 35, endpoint 116328683 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨92853137170, 309237645312⟩, 35, [], 35⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92853137170 309237645312 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 39751 (mod 131072): B = 93785059090 (mod 309237645312), clock 35, endpoint 1057465955 + 3486784401 z. -/
def route225 : Chain :=
  ⟨⟨93785059090, 309237645312⟩, 35, [], 35⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93785059090 309237645312 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 39778 (mod 131072): B = 93848760082 (mod 309237645312), clock 35, endpoint 1058184209 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨93848760082, 309237645312⟩, 35, [], 35⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93848760082 309237645312 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 39818 (mod 131072): B = 93943131922 (mod 309237645312), clock 35, endpoint 353082764 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨93943131922, 309237645312⟩, 35, [], 35⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93943131922 309237645312 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 39827 (mod 131072): B = 93964365586 (mod 309237645312), clock 35, endpoint 117720857 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨93964365586, 309237645312⟩, 35, [], 35⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93964365586 309237645312 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 39934 (mod 131072): B = 94216810258 (mod 309237645312), clock 35, endpoint 118037126 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨94216810258, 309237645312⟩, 35, [], 35⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94216810258 309237645312 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 40065 (mod 131072): B = 94525878034 (mod 309237645312), clock 35, endpoint 1065818999 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨94525878034, 309237645312⟩, 35, [], 35⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94525878034 309237645312 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 40282 (mod 131072): B = 95037845266 (mod 309237645312), clock 35, endpoint 1071591644 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨95037845266, 309237645312⟩, 35, [], 35⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95037845266 309237645312 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 40354 (mod 131072): B = 95207714578 (mod 309237645312), clock 35, endpoint 3220520978 + 10460353203 z. -/
def route232 : Chain :=
  ⟨⟨95207714578, 309237645312⟩, 35, [], 35⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95207714578 309237645312 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 40480 (mod 131072): B = 95504985874 (mod 309237645312), clock 35, endpoint 358952951 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨95504985874, 309237645312⟩, 35, [], 35⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95504985874 309237645312 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 40826 (mod 131072): B = 96321302290 (mod 309237645312), clock 35, endpoint 120673685 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨96321302290, 309237645312⟩, 35, [], 35⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96321302290 309237645312 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 40920 (mod 131072): B = 96543076114 (mod 309237645312), clock 35, endpoint 362854586 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨96543076114, 309237645312⟩, 35, [], 35⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96543076114 309237645312 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 41071 (mod 131072): B = 96899329810 (mod 309237645312), clock 35, endpoint 121397852 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨96899329810, 309237645312⟩, 35, [], 35⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96899329810 309237645312 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 41089 (mod 131072): B = 96941797138 (mod 309237645312), clock 35, endpoint 3279178505 + 10460353203 z. -/
def route237 : Chain :=
  ⟨⟨96941797138, 309237645312⟩, 35, [], 35⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96941797138 309237645312 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 41159 (mod 131072): B = 97106947858 (mod 309237645312), clock 35, endpoint 121657961 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨97106947858, 309237645312⟩, 35, [], 35⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97106947858 309237645312 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 41166 (mod 131072): B = 97123462930 (mod 309237645312), clock 35, endpoint 121678652 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨97123462930, 309237645312⟩, 35, [], 35⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97123462930 309237645312 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 41303 (mod 131072): B = 97446686482 (mod 309237645312), clock 35, endpoint 366250781 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨97446686482, 309237645312⟩, 35, [], 35⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97446686482 309237645312 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 41307 (mod 131072): B = 97456123666 (mod 309237645312), clock 35, endpoint 366286250 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨97456123666, 309237645312⟩, 35, [], 35⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97456123666 309237645312 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 41335 (mod 131072): B = 97522183954 (mod 309237645312), clock 35, endpoint 122178179 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨97522183954, 309237645312⟩, 35, [], 35⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97522183954 309237645312 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 41441 (mod 131072): B = 97772269330 (mod 309237645312), clock 35, endpoint 367474475 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨97772269330, 309237645312⟩, 35, [], 35⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97772269330 309237645312 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 41580 (mod 131072): B = 98100211474 (mod 309237645312), clock 35, endpoint 122902346 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨98100211474, 309237645312⟩, 35, [], 35⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98100211474 309237645312 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 41668 (mod 131072): B = 98307829522 (mod 309237645312), clock 35, endpoint 123162455 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨98307829522, 309237645312⟩, 35, [], 35⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98307829522 309237645312 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 41812 (mod 131072): B = 98647568146 (mod 309237645312), clock 35, endpoint 370764263 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨98647568146, 309237645312⟩, 35, [], 35⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98647568146 309237645312 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 41913 (mod 131072): B = 98885857042 (mod 309237645312), clock 35, endpoint 123886622 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨98885857042, 309237645312⟩, 35, [], 35⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98885857042 309237645312 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 42057 (mod 131072): B = 99225595666 (mod 309237645312), clock 35, endpoint 372936764 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨99225595666, 309237645312⟩, 35, [], 35⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99225595666 309237645312 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 42406 (mod 131072): B = 100048989970 (mod 309237645312), clock 35, endpoint 1128094406 + 3486784401 z. -/
def route249 : Chain :=
  ⟨⟨100048989970, 309237645312⟩, 35, [], 35⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100048989970 309237645312 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 42428 (mod 131072): B = 100100894482 (mod 309237645312), clock 35, endpoint 376226552 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨100100894482, 309237645312⟩, 35, [], 35⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100100894482 309237645312 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 42465 (mod 131072): B = 100188188434 (mod 309237645312), clock 35, endpoint 1129663928 + 3486784401 z. -/
def route251 : Chain :=
  ⟨⟨100188188434, 309237645312⟩, 35, [], 35⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100188188434 309237645312 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 42551 (mod 131072): B = 100391087890 (mod 309237645312), clock 35, endpoint 377317235 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨100391087890, 309237645312⟩, 35, [], 35⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100391087890 309237645312 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 42956 (mod 131072): B = 101346602770 (mod 309237645312), clock 35, endpoint 380908514 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨101346602770, 309237645312⟩, 35, [], 35⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101346602770 309237645312 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 42958 (mod 131072): B = 101351321362 (mod 309237645312), clock 35, endpoint 42325139 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨101351321362, 309237645312⟩, 35, [], 35⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101351321362 309237645312 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 43089 (mod 131072): B = 101660389138 (mod 309237645312), clock 35, endpoint 1146263609 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨101660389138, 309237645312⟩, 35, [], 35⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101660389138 309237645312 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 43305 (mod 131072): B = 102169997074 (mod 309237645312), clock 35, endpoint 384003218 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨102169997074, 309237645312⟩, 35, [], 35⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102169997074 309237645312 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 43482 (mod 131072): B = 102587592466 (mod 309237645312), clock 35, endpoint 1156718216 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨102587592466, 309237645312⟩, 35, [], 35⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102587592466 309237645312 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 43510 (mod 131072): B = 102653652754 (mod 309237645312), clock 35, endpoint 1157463074 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨102653652754, 309237645312⟩, 35, [], 35⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102653652754 309237645312 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 43672 (mod 131072): B = 103035858706 (mod 309237645312), clock 35, endpoint 387257537 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨103035858706, 309237645312⟩, 35, [], 35⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103035858706 309237645312 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 43791 (mod 131072): B = 103316614930 (mod 309237645312), clock 35, endpoint 388312751 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨103316614930, 309237645312⟩, 35, [], 35⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103316614930 309237645312 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 44017 (mod 131072): B = 103849815826 (mod 309237645312), clock 35, endpoint 390316772 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨103849815826, 309237645312⟩, 35, [], 35⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103849815826 309237645312 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 44086 (mod 131072): B = 104012607250 (mod 309237645312), clock 35, endpoint 3518357573 + 10460353203 z. -/
def route262 : Chain :=
  ⟨⟨104012607250, 309237645312⟩, 35, [], 35⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104012607250 309237645312 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 44199 (mod 131072): B = 104279207698 (mod 309237645312), clock 35, endpoint 10582127003 + 31381059609 z. -/
def route263 : Chain :=
  ⟨⟨104279207698, 309237645312⟩, 35, [], 35⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104279207698 309237645312 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 44216 (mod 131072): B = 104319315730 (mod 309237645312), clock 35, endpoint 392081375 + 1162261467 z. -/
def route264 : Chain :=
  ⟨⟨104319315730, 309237645312⟩, 35, [], 35⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104319315730 309237645312 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 44262 (mod 131072): B = 104427843346 (mod 309237645312), clock 35, endpoint 392489273 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨104427843346, 309237645312⟩, 35, [], 35⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104427843346 309237645312 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 44472 (mod 131072): B = 104923295506 (mod 309237645312), clock 35, endpoint 1183054250 + 3486784401 z. -/
def route266 : Chain :=
  ⟨⟨104923295506, 309237645312⟩, 35, [], 35⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104923295506 309237645312 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 44507 (mod 131072): B = 105005870866 (mod 309237645312), clock 35, endpoint 394661774 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨105005870866, 309237645312⟩, 35, [], 35⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105005870866 309237645312 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 44558 (mod 131072): B = 105126194962 (mod 309237645312), clock 35, endpoint 131704670 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨105126194962, 309237645312⟩, 35, [], 35⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105126194962 309237645312 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 44614 (mod 131072): B = 105258315538 (mod 309237645312), clock 35, endpoint 395610581 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨105258315538, 309237645312⟩, 35, [], 35⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105258315538 309237645312 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 44652 (mod 131072): B = 105347968786 (mod 309237645312), clock 35, endpoint 395947541 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨105347968786, 309237645312⟩, 35, [], 35⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105347968786 309237645312 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 45041 (mod 131072): B = 106265734930 (mod 309237645312), clock 35, endpoint 1198190819 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨106265734930, 309237645312⟩, 35, [], 35⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106265734930 309237645312 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 45226 (mod 131072): B = 106702204690 (mod 309237645312), clock 35, endpoint 3609336593 + 10460353203 z. -/
def route272 : Chain :=
  ⟨⟨106702204690, 309237645312⟩, 35, [], 35⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106702204690 309237645312 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 45286 (mod 131072): B = 106843762450 (mod 309237645312), clock 35, endpoint 1204708322 + 3486784401 z. -/
def route273 : Chain :=
  ⟨⟨106843762450, 309237645312⟩, 35, [], 35⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106843762450 309237645312 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 45858 (mod 131072): B = 108193279762 (mod 309237645312), clock 35, endpoint 406641566 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨108193279762, 309237645312⟩, 35, [], 35⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108193279762 309237645312 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 45936 (mod 131072): B = 108377304850 (mod 309237645312), clock 35, endpoint 45259247 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨108377304850, 309237645312⟩, 35, [], 35⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108377304850 309237645312 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 45970 (mod 131072): B = 108457520914 (mod 309237645312), clock 35, endpoint 1222904126 + 3486784401 z. -/
def route276 : Chain :=
  ⟨⟨108457520914, 309237645312⟩, 35, [], 35⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108457520914 309237645312 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 46279 (mod 131072): B = 109186543378 (mod 309237645312), clock 35, endpoint 410374721 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨109186543378, 309237645312⟩, 35, [], 35⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109186543378 309237645312 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 46556 (mod 131072): B = 109840068370 (mod 309237645312), clock 35, endpoint 137610326 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨109840068370, 309237645312⟩, 35, [], 35⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109840068370 309237645312 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 46688 (mod 131072): B = 110151495442 (mod 309237645312), clock 35, endpoint 414001469 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨110151495442, 309237645312⟩, 35, [], 35⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110151495442 309237645312 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 46744 (mod 131072): B = 110283616018 (mod 309237645312), clock 35, endpoint 1243494119 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨110283616018, 309237645312⟩, 35, [], 35⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110283616018 309237645312 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 46747 (mod 131072): B = 110290693906 (mod 309237645312), clock 35, endpoint 1243573922 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨110290693906, 309237645312⟩, 35, [], 35⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110290693906 309237645312 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 46788 (mod 131072): B = 110387425042 (mod 309237645312), clock 35, endpoint 414888203 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨110387425042, 309237645312⟩, 35, [], 35⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110387425042 309237645312 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 46881 (mod 131072): B = 110606839570 (mod 309237645312), clock 35, endpoint 1247138597 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨110606839570, 309237645312⟩, 35, [], 35⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110606839570 309237645312 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 47033 (mod 131072): B = 110965452562 (mod 309237645312), clock 35, endpoint 417060704 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨110965452562, 309237645312⟩, 35, [], 35⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110965452562 309237645312 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 47404 (mod 131072): B = 111840751378 (mod 309237645312), clock 35, endpoint 420350492 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨111840751378, 309237645312⟩, 35, [], 35⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111840751378 309237645312 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 47592 (mod 131072): B = 112284299026 (mod 309237645312), clock 35, endpoint 3798157979 + 10460353203 z. -/
def route286 : Chain :=
  ⟨⟨112284299026, 309237645312⟩, 35, [], 35⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112284299026 309237645312 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 48290 (mod 131072): B = 113931087634 (mod 309237645312), clock 35, endpoint 142735655 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨113931087634, 309237645312⟩, 35, [], 35⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113931087634 309237645312 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 48404 (mod 131072): B = 114200047378 (mod 309237645312), clock 35, endpoint 143072615 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨114200047378, 309237645312⟩, 35, [], 35⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114200047378 309237645312 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 48856 (mod 131072): B = 115266449170 (mod 309237645312), clock 35, endpoint 144408629 + 387420489 z. -/
def route289 : Chain :=
  ⟨⟨115266449170, 309237645312⟩, 35, [], 35⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115266449170 309237645312 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 49176 (mod 131072): B = 116021423890 (mod 309237645312), clock 35, endpoint 436063439 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨116021423890, 309237645312⟩, 35, [], 35⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116021423890 309237645312 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 49258 (mod 131072): B = 116214886162 (mod 309237645312), clock 35, endpoint 1310371679 + 3486784401 z. -/
def route291 : Chain :=
  ⟨⟨116214886162, 309237645312⟩, 35, [], 35⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116214886162 309237645312 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 49276 (mod 131072): B = 116257353490 (mod 309237645312), clock 35, endpoint 436950173 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨116257353490, 309237645312⟩, 35, [], 35⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116257353490 309237645312 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 49308 (mod 131072): B = 116332850962 (mod 309237645312), clock 35, endpoint 145744643 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨116332850962, 309237645312⟩, 35, [], 35⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116332850962 309237645312 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 49383 (mod 131072): B = 116509798162 (mod 309237645312), clock 35, endpoint 437898980 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨116509798162, 309237645312⟩, 35, [], 35⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116509798162 309237645312 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 49489 (mod 131072): B = 116759883538 (mod 309237645312), clock 35, endpoint 11848650779 + 31381059609 z. -/
def route295 : Chain :=
  ⟨⟨116759883538, 309237645312⟩, 35, [], 35⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116759883538 309237645312 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 49590 (mod 131072): B = 116998172434 (mod 309237645312), clock 35, endpoint 439734521 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨116998172434, 309237645312⟩, 35, [], 35⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116998172434 309237645312 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 49628 (mod 131072): B = 117087825682 (mod 309237645312), clock 35, endpoint 440071481 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨117087825682, 309237645312⟩, 35, [], 35⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117087825682 309237645312 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 49702 (mod 131072): B = 117262413586 (mod 309237645312), clock 35, endpoint 1322182991 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨117262413586, 309237645312⟩, 35, [], 35⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117262413586 309237645312 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 49703 (mod 131072): B = 117264772882 (mod 309237645312), clock 35, endpoint 1322209595 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨117264772882, 309237645312⟩, 35, [], 35⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117264772882 309237645312 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 49892 (mod 131072): B = 117710679826 (mod 309237645312), clock 35, endpoint 442412462 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨117710679826, 309237645312⟩, 35, [], 35⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117710679826 309237645312 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 49927 (mod 131072): B = 117793255186 (mod 309237645312), clock 35, endpoint 442722818 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨117793255186, 309237645312⟩, 35, [], 35⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117793255186 309237645312 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 49947 (mod 131072): B = 117840441106 (mod 309237645312), clock 35, endpoint 1328700494 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨117840441106, 309237645312⟩, 35, [], 35⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117840441106 309237645312 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 49975 (mod 131072): B = 117906501394 (mod 309237645312), clock 35, endpoint 1329445352 + 3486784401 z. -/
def route303 : Chain :=
  ⟨⟨117906501394, 309237645312⟩, 35, [], 35⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117906501394 309237645312 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 50196 (mod 131072): B = 118427905810 (mod 309237645312), clock 35, endpoint 49456460 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨118427905810, 309237645312⟩, 35, [], 35⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118427905810 309237645312 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 50308 (mod 131072): B = 118692146962 (mod 309237645312), clock 35, endpoint 1338303836 + 3486784401 z. -/
def route305 : Chain :=
  ⟨⟨118692146962, 309237645312⟩, 35, [], 35⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118692146962 309237645312 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 50476 (mod 131072): B = 119088508690 (mod 309237645312), clock 35, endpoint 1342772984 + 3486784401 z. -/
def route306 : Chain :=
  ⟨⟨119088508690, 309237645312⟩, 35, [], 35⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119088508690 309237645312 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 50555 (mod 131072): B = 119274893074 (mod 309237645312), clock 35, endpoint 4034623628 + 10460353203 z. -/
def route307 : Chain :=
  ⟨⟨119274893074, 309237645312⟩, 35, [], 35⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119274893074 309237645312 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 50666 (mod 131072): B = 119536774930 (mod 309237645312), clock 35, endpoint 4043482112 + 10460353203 z. -/
def route308 : Chain :=
  ⟨⟨119536774930, 309237645312⟩, 35, [], 35⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119536774930 309237645312 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 50835 (mod 131072): B = 119935495954 (mod 309237645312), clock 35, endpoint 150258125 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨119935495954, 309237645312⟩, 35, [], 35⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119935495954 309237645312 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 50858 (mod 131072): B = 119989759762 (mod 309237645312), clock 35, endpoint 1352934965 + 3486784401 z. -/
def route310 : Chain :=
  ⟨⟨119989759762, 309237645312⟩, 35, [], 35⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119989759762 309237645312 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 51023 (mod 131072): B = 120379043602 (mod 309237645312), clock 35, endpoint 150813812 + 387420489 z. -/
def route311 : Chain :=
  ⟨⟨120379043602, 309237645312⟩, 35, [], 35⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120379043602 309237645312 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 51079 (mod 131072): B = 120511164178 (mod 309237645312), clock 35, endpoint 452938007 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨120511164178, 309237645312⟩, 35, [], 35⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120511164178 309237645312 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 51130 (mod 131072): B = 120631488274 (mod 309237645312), clock 35, endpoint 151130081 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨120631488274, 309237645312⟩, 35, [], 35⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120631488274 309237645312 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 51362 (mod 131072): B = 121178844946 (mod 309237645312), clock 35, endpoint 455447468 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨121178844946, 309237645312⟩, 35, [], 35⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121178844946 309237645312 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 51481 (mod 131072): B = 121459601170 (mod 309237645312), clock 35, endpoint 456502682 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨121459601170, 309237645312⟩, 35, [], 35⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121459601170 309237645312 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 52022 (mod 131072): B = 122735980306 (mod 309237645312), clock 35, endpoint 153766640 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨122735980306, 309237645312⟩, 35, [], 35⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122735980306 309237645312 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 52079 (mod 131072): B = 122870460178 (mod 309237645312), clock 35, endpoint 153935120 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨122870460178, 309237645312⟩, 35, [], 35⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122870460178 309237645312 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 52374 (mod 131072): B = 123566452498 (mod 309237645312), clock 35, endpoint 154807076 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨123566452498, 309237645312⟩, 35, [], 35⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123566452498 309237645312 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 52442 (mod 131072): B = 123726884626 (mod 309237645312), clock 35, endpoint 4185217856 + 10460353203 z. -/
def route319 : Chain :=
  ⟨⟨123726884626, 309237645312⟩, 35, [], 35⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123726884626 309237645312 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 52455 (mod 131072): B = 123757555474 (mod 309237645312), clock 35, endpoint 1395418448 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨123757555474, 309237645312⟩, 35, [], 35⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123757555474 309237645312 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 52505 (mod 131072): B = 123875520274 (mod 309237645312), clock 35, endpoint 1396748549 + 3486784401 z. -/
def route321 : Chain :=
  ⟨⟨123875520274, 309237645312⟩, 35, [], 35⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123875520274 309237645312 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 52588 (mod 131072): B = 124071341842 (mod 309237645312), clock 35, endpoint 155439614 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨124071341842, 309237645312⟩, 35, [], 35⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124071341842 309237645312 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 52681 (mod 131072): B = 124290756370 (mod 309237645312), clock 35, endpoint 1401430511 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨124290756370, 309237645312⟩, 35, [], 35⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124290756370 309237645312 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 52882 (mod 131072): B = 124764974866 (mod 309237645312), clock 35, endpoint 468925841 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨124764974866, 309237645312⟩, 35, [], 35⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124764974866 309237645312 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 52908 (mod 131072): B = 124826316562 (mod 309237645312), clock 35, endpoint 469156394 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨124826316562, 309237645312⟩, 35, [], 35⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124826316562 309237645312 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 52964 (mod 131072): B = 124958437138 (mod 309237645312), clock 35, endpoint 1408958894 + 3486784401 z. -/
def route326 : Chain :=
  ⟨⟨124958437138, 309237645312⟩, 35, [], 35⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124958437138 309237645312 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 53078 (mod 131072): B = 125227396882 (mod 309237645312), clock 35, endpoint 156887948 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨125227396882, 309237645312⟩, 35, [], 35⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125227396882 309237645312 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 53416 (mod 131072): B = 126024838930 (mod 309237645312), clock 35, endpoint 12788847182 + 31381059609 z. -/
def route328 : Chain :=
  ⟨⟨126024838930, 309237645312⟩, 35, [], 35⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126024838930 309237645312 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 53457 (mod 131072): B = 126121570066 (mod 309237645312), clock 35, endpoint 1422073703 + 3486784401 z. -/
def route329 : Chain :=
  ⟨⟨126121570066, 309237645312⟩, 35, [], 35⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126121570066 309237645312 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 53832 (mod 131072): B = 127006306066 (mod 309237645312), clock 35, endpoint 159116609 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨127006306066, 309237645312⟩, 35, [], 35⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127006306066 309237645312 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 53906 (mod 131072): B = 127180893970 (mod 309237645312), clock 35, endpoint 1434018026 + 3486784401 z. -/
def route331 : Chain :=
  ⟨⟨127180893970, 309237645312⟩, 35, [], 35⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127180893970 309237645312 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 54038 (mod 131072): B = 127492321042 (mod 309237645312), clock 35, endpoint 4312588493 + 10460353203 z. -/
def route332 : Chain :=
  ⟨⟨127492321042, 309237645312⟩, 35, [], 35⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127492321042 309237645312 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 54095 (mod 131072): B = 127626800914 (mod 309237645312), clock 35, endpoint 479681939 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨127626800914, 309237645312⟩, 35, [], 35⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127626800914 309237645312 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 54152 (mod 131072): B = 127761280786 (mod 309237645312), clock 35, endpoint 480187379 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨127761280786, 309237645312⟩, 35, [], 35⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127761280786 309237645312 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 54234 (mod 131072): B = 127954743058 (mod 309237645312), clock 35, endpoint 1442743499 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨127954743058, 309237645312⟩, 35, [], 35⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127954743058 309237645312 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 54868 (mod 131072): B = 129450536722 (mod 309237645312), clock 35, endpoint 486536402 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨129450536722, 309237645312⟩, 35, [], 35⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129450536722 309237645312 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 54886 (mod 131072): B = 129493004050 (mod 309237645312), clock 35, endpoint 13140792344 + 31381059609 z. -/
def route337 : Chain :=
  ⟨⟨129493004050, 309237645312⟩, 35, [], 35⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129493004050 309237645312 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 55094 (mod 131072): B = 129983737618 (mod 309237645312), clock 35, endpoint 488540423 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨129983737618, 309237645312⟩, 35, [], 35⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129983737618 309237645312 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 55370 (mod 131072): B = 130634903314 (mod 309237645312), clock 35, endpoint 490987811 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨130634903314, 309237645312⟩, 35, [], 35⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130634903314 309237645312 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 55569 (mod 131072): B = 131104403218 (mod 309237645312), clock 35, endpoint 492752414 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨131104403218, 309237645312⟩, 35, [], 35⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131104403218 309237645312 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 55649 (mod 131072): B = 131293146898 (mod 309237645312), clock 35, endpoint 1480385405 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨131293146898, 309237645312⟩, 35, [], 35⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131293146898 309237645312 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 56107 (mod 131072): B = 132373704466 (mod 309237645312), clock 35, endpoint 1492569146 + 3486784401 z. -/
def route342 : Chain :=
  ⟨⟨132373704466, 309237645312⟩, 35, [], 35⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132373704466 309237645312 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 56394 (mod 131072): B = 133050822418 (mod 309237645312), clock 35, endpoint 1500203936 + 3486784401 z. -/
def route343 : Chain :=
  ⟨⟨133050822418, 309237645312⟩, 35, [], 35⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133050822418 309237645312 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 56614 (mod 131072): B = 133569867538 (mod 309237645312), clock 35, endpoint 502018796 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨133569867538, 309237645312⟩, 35, [], 35⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133569867538 309237645312 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 56841 (mod 131072): B = 134105427730 (mod 309237645312), clock 35, endpoint 168010562 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨134105427730, 309237645312⟩, 35, [], 35⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134105427730 309237645312 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 57393 (mod 131072): B = 135407759122 (mod 309237645312), clock 35, endpoint 1526779388 + 3486784401 z. -/
def route346 : Chain :=
  ⟨⟨135407759122, 309237645312⟩, 35, [], 35⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135407759122 309237645312 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 57564 (mod 131072): B = 135811198738 (mod 309237645312), clock 35, endpoint 170147594 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨135811198738, 309237645312⟩, 35, [], 35⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135811198738 309237645312 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 57578 (mod 131072): B = 135844228882 (mod 309237645312), clock 35, endpoint 4595102300 + 10460353203 z. -/
def route348 : Chain :=
  ⟨⟨135844228882, 309237645312⟩, 35, [], 35⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135844228882 309237645312 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 57582 (mod 131072): B = 135853666066 (mod 309237645312), clock 35, endpoint 510602393 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨135853666066, 309237645312⟩, 35, [], 35⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135853666066 309237645312 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 57638 (mod 131072): B = 135985786642 (mod 309237645312), clock 35, endpoint 1533296891 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨135985786642, 309237645312⟩, 35, [], 35⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135985786642 309237645312 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 57649 (mod 131072): B = 136011738898 (mod 309237645312), clock 35, endpoint 4600768538 + 10460353203 z. -/
def route351 : Chain :=
  ⟨⟨136011738898, 309237645312⟩, 35, [], 35⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136011738898 309237645312 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 57860 (mod 131072): B = 136509550354 (mod 309237645312), clock 35, endpoint 1539202547 + 3486784401 z. -/
def route352 : Chain :=
  ⟨⟨136509550354, 309237645312⟩, 35, [], 35⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136509550354 309237645312 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 57940 (mod 131072): B = 136698294034 (mod 309237645312), clock 35, endpoint 1541330714 + 3486784401 z. -/
def route353 : Chain :=
  ⟨⟨136698294034, 309237645312⟩, 35, [], 35⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136698294034 309237645312 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 57946 (mod 131072): B = 136712449810 (mod 309237645312), clock 35, endpoint 513830108 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨136712449810, 309237645312⟩, 35, [], 35⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136712449810 309237645312 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 58017 (mod 131072): B = 136879959826 (mod 309237645312), clock 35, endpoint 1543379069 + 3486784401 z. -/
def route355 : Chain :=
  ⟨⟨136879959826, 309237645312⟩, 35, [], 35⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136879959826 309237645312 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 58057 (mod 131072): B = 136974331666 (mod 309237645312), clock 35, endpoint 514814384 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨136974331666, 309237645312⟩, 35, [], 35⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136974331666 309237645312 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 58066 (mod 131072): B = 136995565330 (mod 309237645312), clock 35, endpoint 171631397 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨136995565330, 309237645312⟩, 35, [], 35⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136995565330 309237645312 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 58288 (mod 131072): B = 137519329042 (mod 309237645312), clock 35, endpoint 19143065 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨137519329042, 309237645312⟩, 35, [], 35⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137519329042 309237645312 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 58600 (mod 131072): B = 138255429394 (mod 309237645312), clock 35, endpoint 519629357 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨138255429394, 309237645312⟩, 35, [], 35⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138255429394 309237645312 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 58618 (mod 131072): B = 138297896722 (mod 309237645312), clock 35, endpoint 14034302129 + 31381059609 z. -/
def route360 : Chain :=
  ⟨⟨138297896722, 309237645312⟩, 35, [], 35⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138297896722 309237645312 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 58907 (mod 131072): B = 138979733266 (mod 309237645312), clock 35, endpoint 4701164690 + 10460353203 z. -/
def route361 : Chain :=
  ⟨⟨138979733266, 309237645312⟩, 35, [], 35⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138979733266 309237645312 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 59084 (mod 131072): B = 139397328658 (mod 309237645312), clock 35, endpoint 174640385 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨139397328658, 309237645312⟩, 35, [], 35⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139397328658 309237645312 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 59323 (mod 131072): B = 139961200402 (mod 309237645312), clock 35, endpoint 4734364052 + 10460353203 z. -/
def route363 : Chain :=
  ⟨⟨139961200402, 309237645312⟩, 35, [], 35⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139961200402 309237645312 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 59353 (mod 131072): B = 140031979282 (mod 309237645312), clock 35, endpoint 127892472392 + 282429536481 z. -/
def route364 : Chain :=
  ⟨⟨140031979282, 309237645312⟩, 35, [], 35⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140031979282 309237645312 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 59412 (mod 131072): B = 140171177746 (mod 309237645312), clock 35, endpoint 175609883 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨140171177746, 309237645312⟩, 35, [], 35⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140171177746 309237645312 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 59699 (mod 131072): B = 140848295698 (mod 309237645312), clock 35, endpoint 529374575 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨140848295698, 309237645312⟩, 35, [], 35⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140848295698 309237645312 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 59838 (mod 131072): B = 141176237842 (mod 309237645312), clock 35, endpoint 176869046 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨141176237842, 309237645312⟩, 35, [], 35⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141176237842 309237645312 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 60064 (mod 131072): B = 141709438738 (mod 309237645312), clock 35, endpoint 177537053 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨141709438738, 309237645312⟩, 35, [], 35⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141709438738 309237645312 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 60145 (mod 131072): B = 141900541714 (mod 309237645312), clock 35, endpoint 1599988241 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨141900541714, 309237645312⟩, 35, [], 35⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141900541714 309237645312 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 60151 (mod 131072): B = 141914697490 (mod 309237645312), clock 35, endpoint 4800443555 + 10460353203 z. -/
def route370 : Chain :=
  ⟨⟨141914697490, 309237645312⟩, 35, [], 35⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141914697490 309237645312 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 60316 (mod 131072): B = 142303981330 (mod 309237645312), clock 35, endpoint 178281911 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨142303981330, 309237645312⟩, 35, [], 35⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142303981330 309237645312 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 60542 (mod 131072): B = 142837182226 (mod 309237645312), clock 35, endpoint 178949918 + 387420489 z. -/
def route372 : Chain :=
  ⟨⟨142837182226, 309237645312⟩, 35, [], 35⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142837182226 309237645312 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 60545 (mod 131072): B = 142844260114 (mod 309237645312), clock 35, endpoint 536876354 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨142844260114, 309237645312⟩, 35, [], 35⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142844260114 309237645312 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 60638 (mod 131072): B = 143063674642 (mod 309237645312), clock 35, endpoint 59744558 + 129140163 z. -/
def route374 : Chain :=
  ⟨⟨143063674642, 309237645312⟩, 35, [], 35⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143063674642 309237645312 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 60698 (mod 131072): B = 143205232402 (mod 309237645312), clock 35, endpoint 538233059 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨143205232402, 309237645312⟩, 35, [], 35⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143205232402 309237645312 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 60699 (mod 131072): B = 143207591698 (mod 309237645312), clock 35, endpoint 1614725777 + 3486784401 z. -/
def route376 : Chain :=
  ⟨⟨143207591698, 309237645312⟩, 35, [], 35⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143207591698 309237645312 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 61502 (mod 131072): B = 145102106386 (mod 309237645312), clock 35, endpoint 4908261683 + 10460353203 z. -/
def route377 : Chain :=
  ⟨⟨145102106386, 309237645312⟩, 35, [], 35⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145102106386 309237645312 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 61540 (mod 131072): B = 145191759634 (mod 309237645312), clock 35, endpoint 545699369 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨145191759634, 309237645312⟩, 35, [], 35⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145191759634 309237645312 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 61672 (mod 131072): B = 145503186706 (mod 309237645312), clock 35, endpoint 1640609579 + 3486784401 z. -/
def route379 : Chain :=
  ⟨⟨145503186706, 309237645312⟩, 35, [], 35⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145503186706 309237645312 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 61703 (mod 131072): B = 145576324882 (mod 309237645312), clock 35, endpoint 1641434240 + 3486784401 z. -/
def route380 : Chain :=
  ⟨⟨145576324882, 309237645312⟩, 35, [], 35⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145576324882 309237645312 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 61974 (mod 131072): B = 146215694098 (mod 309237645312), clock 35, endpoint 183182600 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨146215694098, 309237645312⟩, 35, [], 35⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146215694098 309237645312 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 62351 (mod 131072): B = 147105148690 (mod 309237645312), clock 35, endpoint 552890792 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨147105148690, 309237645312⟩, 35, [], 35⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147105148690 309237645312 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 62727 (mod 131072): B = 147992243986 (mod 309237645312), clock 35, endpoint 5006024228 + 10460353203 z. -/
def route383 : Chain :=
  ⟨⟨147992243986, 309237645312⟩, 35, [], 35⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147992243986 309237645312 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 62816 (mod 131072): B = 148202221330 (mod 309237645312), clock 35, endpoint 185671370 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨148202221330, 309237645312⟩, 35, [], 35⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148202221330 309237645312 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 62945 (mod 131072): B = 148506570514 (mod 309237645312), clock 35, endpoint 558157997 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨148506570514, 309237645312⟩, 35, [], 35⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148506570514 309237645312 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 62972 (mod 131072): B = 148570271506 (mod 309237645312), clock 35, endpoint 45230190635 + 94143178827 z. -/
def route386 : Chain :=
  ⟨⟨148570271506, 309237645312⟩, 35, [], 35⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148570271506 309237645312 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 62993 (mod 131072): B = 148619816722 (mod 309237645312), clock 35, endpoint 1675750889 + 3486784401 z. -/
def route387 : Chain :=
  ⟨⟨148619816722, 309237645312⟩, 35, [], 35⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148619816722 309237645312 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 63127 (mod 131072): B = 148935962386 (mod 309237645312), clock 35, endpoint 1679315564 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨148935962386, 309237645312⟩, 35, [], 35⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148935962386 309237645312 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 63409 (mod 131072): B = 149601283858 (mod 309237645312), clock 35, endpoint 1686817343 + 3486784401 z. -/
def route389 : Chain :=
  ⟨⟨149601283858, 309237645312⟩, 35, [], 35⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149601283858 309237645312 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 63463 (mod 131072): B = 149728685842 (mod 309237645312), clock 35, endpoint 187583762 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨149728685842, 309237645312⟩, 35, [], 35⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149728685842 309237645312 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 64104 (mod 131072): B = 151240994578 (mod 309237645312), clock 35, endpoint 568435259 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨151240994578, 309237645312⟩, 35, [], 35⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151240994578 309237645312 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 64122 (mod 131072): B = 151283461906 (mod 309237645312), clock 35, endpoint 1705784609 + 3486784401 z. -/
def route392 : Chain :=
  ⟨⟨151283461906, 309237645312⟩, 35, [], 35⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151283461906 309237645312 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 64363 (mod 131072): B = 151852052242 (mod 309237645312), clock 35, endpoint 1712195702 + 3486784401 z. -/
def route393 : Chain :=
  ⟨⟨151852052242, 309237645312⟩, 35, [], 35⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151852052242 309237645312 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 64411 (mod 131072): B = 151965298450 (mod 309237645312), clock 35, endpoint 571157534 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨151965298450, 309237645312⟩, 35, [], 35⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151965298450 309237645312 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 64569 (mod 131072): B = 152338067218 (mod 309237645312), clock 35, endpoint 190852859 + 387420489 z. -/
def route395 : Chain :=
  ⟨⟨152338067218, 309237645312⟩, 35, [], 35⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152338067218 309237645312 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 64857 (mod 131072): B = 153017544466 (mod 309237645312), clock 35, endpoint 1725337118 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨153017544466, 309237645312⟩, 35, [], 35⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153017544466 309237645312 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 65046 (mod 131072): B = 153463451410 (mod 309237645312), clock 35, endpoint 576788303 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨153463451410, 309237645312⟩, 35, [], 35⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153463451410 309237645312 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 65518 (mod 131072): B = 154577039122 (mod 309237645312), clock 35, endpoint 193657898 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨154577039122, 309237645312⟩, 35, [], 35⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154577039122 309237645312 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 65521 (mod 131072): B = 154584117010 (mod 309237645312), clock 35, endpoint 581000294 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨154584117010, 309237645312⟩, 35, [], 35⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154584117010 309237645312 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 65766 (mod 131072): B = 155162144530 (mod 309237645312), clock 35, endpoint 583172795 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨155162144530, 309237645312⟩, 35, [], 35⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155162144530 309237645312 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 66215 (mod 131072): B = 156221468434 (mod 309237645312), clock 35, endpoint 195718079 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨156221468434, 309237645312⟩, 35, [], 35⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156221468434 309237645312 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 66535 (mod 131072): B = 156976443154 (mod 309237645312), clock 35, endpoint 589991789 + 1162261467 z. -/
def route402 : Chain :=
  ⟨⟨156976443154, 309237645312⟩, 35, [], 35⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156976443154 309237645312 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 66632 (mod 131072): B = 157205294866 (mod 309237645312), clock 35, endpoint 65650214 + 129140163 z. -/
def route403 : Chain :=
  ⟨⟨157205294866, 309237645312⟩, 35, [], 35⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157205294866 309237645312 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 66679 (mod 131072): B = 157316181778 (mod 309237645312), clock 35, endpoint 1773806060 + 3486784401 z. -/
def route404 : Chain :=
  ⟨⟨157316181778, 309237645312⟩, 35, [], 35⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157316181778 309237645312 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 66918 (mod 131072): B = 157880053522 (mod 309237645312), clock 35, endpoint 593387984 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨157880053522, 309237645312⟩, 35, [], 35⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157880053522 309237645312 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 66970 (mod 131072): B = 158002736914 (mod 309237645312), clock 35, endpoint 1781547257 + 3486784401 z. -/
def route406 : Chain :=
  ⟨⟨158002736914, 309237645312⟩, 35, [], 35⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158002736914 309237645312 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 67019 (mod 131072): B = 158118342418 (mod 309237645312), clock 35, endpoint 198094529 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨158118342418, 309237645312⟩, 35, [], 35⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158118342418 309237645312 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 67090 (mod 131072): B = 158285852434 (mod 309237645312), clock 35, endpoint 1784739503 + 3486784401 z. -/
def route408 : Chain :=
  ⟨⟨158285852434, 309237645312⟩, 35, [], 35⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158285852434 309237645312 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 67163 (mod 131072): B = 158458081042 (mod 309237645312), clock 35, endpoint 595560485 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨158458081042, 309237645312⟩, 35, [], 35⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158458081042 309237645312 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 67609 (mod 131072): B = 159510327058 (mod 309237645312), clock 35, endpoint 1798545971 + 3486784401 z. -/
def route410 : Chain :=
  ⟨⟨159510327058, 309237645312⟩, 35, [], 35⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159510327058 309237645312 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 67672 (mod 131072): B = 159658962706 (mod 309237645312), clock 35, endpoint 600073967 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨159658962706, 309237645312⟩, 35, [], 35⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159658962706 309237645312 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 67703 (mod 131072): B = 159732100882 (mod 309237645312), clock 35, endpoint 5403139688 + 10460353203 z. -/
def route412 : Chain :=
  ⟨⟨159732100882, 309237645312⟩, 35, [], 35⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159732100882 309237645312 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 67854 (mod 131072): B = 160088354578 (mod 309237645312), clock 35, endpoint 1805063474 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨160088354578, 309237645312⟩, 35, [], 35⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160088354578 309237645312 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 67898 (mod 131072): B = 160192163602 (mod 309237645312), clock 35, endpoint 602077988 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨160192163602, 309237645312⟩, 35, [], 35⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160192163602 309237645312 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 68103 (mod 131072): B = 160675819282 (mod 309237645312), clock 35, endpoint 1811687384 + 3486784401 z. -/
def route415 : Chain :=
  ⟨⟨160675819282, 309237645312⟩, 35, [], 35⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160675819282 309237645312 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 68166 (mod 131072): B = 160824454930 (mod 309237645312), clock 35, endpoint 604454438 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨160824454930, 309237645312⟩, 35, [], 35⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160824454930 309237645312 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 68760 (mod 131072): B = 162225876754 (mod 309237645312), clock 35, endpoint 203240549 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨162225876754, 309237645312⟩, 35, [], 35⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162225876754 309237645312 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 68929 (mod 131072): B = 162624597778 (mod 309237645312), clock 35, endpoint 203740076 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨162624597778, 309237645312⟩, 35, [], 35⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162624597778 309237645312 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 68948 (mod 131072): B = 162669424402 (mod 309237645312), clock 35, endpoint 203796236 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨162669424402, 309237645312⟩, 35, [], 35⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162669424402 309237645312 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 69410 (mod 131072): B = 163759419154 (mod 309237645312), clock 35, endpoint 615485423 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨163759419154, 309237645312⟩, 35, [], 35⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163759419154 309237645312 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 69438 (mod 131072): B = 163825479442 (mod 309237645312), clock 35, endpoint 205244570 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨163825479442, 309237645312⟩, 35, [], 35⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163825479442 309237645312 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 69578 (mod 131072): B = 164155780882 (mod 309237645312), clock 35, endpoint 1850925413 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨164155780882, 309237645312⟩, 35, [], 35⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164155780882 309237645312 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 69771 (mod 131072): B = 164611125010 (mod 309237645312), clock 35, endpoint 206228846 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨164611125010, 309237645312⟩, 35, [], 35⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164611125010 309237645312 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 69790 (mod 131072): B = 164655951634 (mod 309237645312), clock 35, endpoint 206285006 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨164655951634, 309237645312⟩, 35, [], 35⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164655951634 309237645312 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 69994 (mod 131072): B = 165137248018 (mod 309237645312), clock 35, endpoint 16757926805 + 31381059609 z. -/
def route425 : Chain :=
  ⟨⟨165137248018, 309237645312⟩, 35, [], 35⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165137248018 309237645312 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 70280 (mod 131072): B = 165812006674 (mod 309237645312), clock 35, endpoint 207733340 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨165812006674, 309237645312⟩, 35, [], 35⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165812006674 309237645312 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 70520 (mod 131072): B = 166378237714 (mod 309237645312), clock 35, endpoint 625328183 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨166378237714, 309237645312⟩, 35, [], 35⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166378237714 309237645312 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 70650 (mod 131072): B = 166684946194 (mod 309237645312), clock 35, endpoint 626480939 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨166684946194, 309237645312⟩, 35, [], 35⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166684946194 309237645312 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 70674 (mod 131072): B = 166741569298 (mod 309237645312), clock 35, endpoint 1880081264 + 3486784401 z. -/
def route429 : Chain :=
  ⟨⟨166741569298, 309237645312⟩, 35, [], 35⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166741569298 309237645312 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 70822 (mod 131072): B = 167090745106 (mod 309237645312), clock 35, endpoint 1884018368 + 3486784401 z. -/
def route430 : Chain :=
  ⟨⟨167090745106, 309237645312⟩, 35, [], 35⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167090745106 309237645312 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 70873 (mod 131072): B = 167211069202 (mod 309237645312), clock 35, endpoint 1885375073 + 3486784401 z. -/
def route431 : Chain :=
  ⟨⟨167211069202, 309237645312⟩, 35, [], 35⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167211069202 309237645312 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 71260 (mod 131072): B = 168124116754 (mod 309237645312), clock 35, endpoint 210630008 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨168124116754, 309237645312⟩, 35, [], 35⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168124116754 309237645312 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 71404 (mod 131072): B = 168463855378 (mod 309237645312), clock 35, endpoint 633166922 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨168463855378, 309237645312⟩, 35, [], 35⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168463855378 309237645312 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 71585 (mod 131072): B = 168890887954 (mod 309237645312), clock 35, endpoint 1904315735 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨168890887954, 309237645312⟩, 35, [], 35⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168890887954 309237645312 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 71586 (mod 131072): B = 168893247250 (mod 309237645312), clock 35, endpoint 1904342339 + 3486784401 z. -/
def route435 : Chain :=
  ⟨⟨168893247250, 309237645312⟩, 35, [], 35⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168893247250 309237645312 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 71750 (mod 131072): B = 169280171794 (mod 309237645312), clock 35, endpoint 212078342 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨169280171794, 309237645312⟩, 35, [], 35⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169280171794 309237645312 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 71894 (mod 131072): B = 169619910418 (mod 309237645312), clock 35, endpoint 637511924 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨169619910418, 309237645312⟩, 35, [], 35⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169619910418 309237645312 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 71898 (mod 131072): B = 169629347602 (mod 309237645312), clock 35, endpoint 637547393 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨169629347602, 309237645312⟩, 35, [], 35⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169629347602 309237645312 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 71946 (mod 131072): B = 169742593810 (mod 309237645312), clock 35, endpoint 1913919077 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨169742593810, 309237645312⟩, 35, [], 35⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169742593810 309237645312 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 71969 (mod 131072): B = 169796857618 (mod 309237645312), clock 35, endpoint 1914530924 + 3486784401 z. -/
def route440 : Chain :=
  ⟨⟨169796857618, 309237645312⟩, 35, [], 35⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169796857618 309237645312 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 72020 (mod 131072): B = 169917181714 (mod 309237645312), clock 35, endpoint 638629211 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨169917181714, 309237645312⟩, 35, [], 35⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169917181714 309237645312 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 72492 (mod 131072): B = 171030769426 (mod 309237645312), clock 35, endpoint 214271534 + 387420489 z. -/
def route442 : Chain :=
  ⟨⟨171030769426, 309237645312⟩, 35, [], 35⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171030769426 309237645312 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 72503 (mod 131072): B = 171056721682 (mod 309237645312), clock 35, endpoint 5786209262 + 10460353203 z. -/
def route443 : Chain :=
  ⟨⟨171056721682, 309237645312⟩, 35, [], 35⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171056721682 309237645312 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 72504 (mod 131072): B = 171059080978 (mod 309237645312), clock 35, endpoint 214307003 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨171059080978, 309237645312⟩, 35, [], 35⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171059080978 309237645312 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 72510 (mod 131072): B = 171073236754 (mod 309237645312), clock 35, endpoint 642974213 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨171073236754, 309237645312⟩, 35, [], 35⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171073236754 309237645312 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 72985 (mod 131072): B = 172193902354 (mod 309237645312), clock 35, endpoint 647186204 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨172193902354, 309237645312⟩, 35, [], 35⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172193902354 309237645312 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 72994 (mod 131072): B = 172215136018 (mod 309237645312), clock 35, endpoint 215755337 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨172215136018, 309237645312⟩, 35, [], 35⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172215136018 309237645312 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 73142 (mod 131072): B = 172564311826 (mod 309237645312), clock 35, endpoint 648578378 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨172564311826, 309237645312⟩, 35, [], 35⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172564311826 309237645312 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 73162 (mod 131072): B = 172611497746 (mod 309237645312), clock 35, endpoint 1946267174 + 3486784401 z. -/
def route449 : Chain :=
  ⟨⟨172611497746, 309237645312⟩, 35, [], 35⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172611497746 309237645312 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 73190 (mod 131072): B = 172677558034 (mod 309237645312), clock 35, endpoint 1947012032 + 3486784401 z. -/
def route450 : Chain :=
  ⟨⟨172677558034, 309237645312⟩, 35, [], 35⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172677558034 309237645312 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 73435 (mod 131072): B = 173255585554 (mod 309237645312), clock 35, endpoint 1953529535 + 3486784401 z. -/
def route451 : Chain :=
  ⟨⟨173255585554, 309237645312⟩, 35, [], 35⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173255585554 309237645312 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 73980 (mod 131072): B = 174541401874 (mod 309237645312), clock 35, endpoint 656009219 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨174541401874, 309237645312⟩, 35, [], 35⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174541401874 309237645312 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 74012 (mod 131072): B = 174616899346 (mod 309237645312), clock 35, endpoint 218764325 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨174616899346, 309237645312⟩, 35, [], 35⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174616899346 309237645312 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 74346 (mod 131072): B = 175404904210 (mod 309237645312), clock 35, endpoint 1977764006 + 3486784401 z. -/
def route454 : Chain :=
  ⟨⟨175404904210, 309237645312⟩, 35, [], 35⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175404904210 309237645312 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 74382 (mod 131072): B = 175489838866 (mod 309237645312), clock 35, endpoint 659573894 + 1162261467 z. -/
def route455 : Chain :=
  ⟨⟨175489838866, 309237645312⟩, 35, [], 35⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175489838866 309237645312 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 74386 (mod 131072): B = 175499276050 (mod 309237645312), clock 35, endpoint 659609363 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨175499276050, 309237645312⟩, 35, [], 35⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175499276050 309237645312 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 74406 (mod 131072): B = 175546461970 (mod 309237645312), clock 35, endpoint 1979360129 + 3486784401 z. -/
def route457 : Chain :=
  ⟨⟨175546461970, 309237645312⟩, 35, [], 35⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175546461970 309237645312 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 74471 (mod 131072): B = 175699816210 (mod 309237645312), clock 35, endpoint 220121030 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨175699816210, 309237645312⟩, 35, [], 35⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175699816210 309237645312 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 74631 (mod 131072): B = 176077303570 (mod 309237645312), clock 35, endpoint 661781864 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨176077303570, 309237645312⟩, 35, [], 35⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176077303570 309237645312 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 74980 (mod 131072): B = 176900697874 (mod 309237645312), clock 35, endpoint 221625524 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨176900697874, 309237645312⟩, 35, [], 35⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176900697874 309237645312 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 75318 (mod 131072): B = 177698139922 (mod 309237645312), clock 35, endpoint 2003621204 + 3486784401 z. -/
def route461 : Chain :=
  ⟨⟨177698139922, 309237645312⟩, 35, [], 35⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177698139922 309237645312 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 75394 (mod 131072): B = 177877446418 (mod 309237645312), clock 35, endpoint 222849218 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨177877446418, 309237645312⟩, 35, [], 35⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177877446418 309237645312 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 75432 (mod 131072): B = 177967099666 (mod 309237645312), clock 35, endpoint 222961538 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨177967099666, 309237645312⟩, 35, [], 35⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177967099666 309237645312 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 75470 (mod 131072): B = 178056752914 (mod 309237645312), clock 35, endpoint 223073858 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨178056752914, 309237645312⟩, 35, [], 35⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178056752914 309237645312 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 75569 (mod 131072): B = 178290323218 (mod 309237645312), clock 35, endpoint 6030894953 + 10460353203 z. -/
def route465 : Chain :=
  ⟨⟨178290323218, 309237645312⟩, 35, [], 35⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178290323218 309237645312 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 75998 (mod 131072): B = 179302461202 (mod 309237645312), clock 35, endpoint 224634512 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨179302461202, 309237645312⟩, 35, [], 35⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179302461202 309237645312 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 76122 (mod 131072): B = 179595013906 (mod 309237645312), clock 35, endpoint 2025009254 + 3486784401 z. -/
def route467 : Chain :=
  ⟨⟨179595013906, 309237645312⟩, 35, [], 35⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179595013906 309237645312 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 76236 (mod 131072): B = 179863973650 (mod 309237645312), clock 35, endpoint 225337988 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨179863973650, 309237645312⟩, 35, [], 35⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179863973650 309237645312 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 76393 (mod 131072): B = 180234383122 (mod 309237645312), clock 35, endpoint 225802046 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨180234383122, 309237645312⟩, 35, [], 35⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180234383122 309237645312 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 76726 (mod 131072): B = 181020028690 (mod 309237645312), clock 35, endpoint 226786322 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨181020028690, 309237645312⟩, 35, [], 35⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181020028690 309237645312 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 76870 (mod 131072): B = 181359767314 (mod 309237645312), clock 35, endpoint 681635864 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨181359767314, 309237645312⟩, 35, [], 35⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181359767314 309237645312 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 76874 (mod 131072): B = 181369204498 (mod 309237645312), clock 35, endpoint 681671333 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨181369204498, 309237645312⟩, 35, [], 35⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181369204498 309237645312 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 76902 (mod 131072): B = 181435264786 (mod 309237645312), clock 35, endpoint 227306540 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨181435264786, 309237645312⟩, 35, [], 35⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181435264786 309237645312 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 76951 (mod 131072): B = 181550870290 (mod 309237645312), clock 35, endpoint 2047062356 + 3486784401 z. -/
def route474 : Chain :=
  ⟨⟨181550870290, 309237645312⟩, 35, [], 35⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181550870290 309237645312 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 77223 (mod 131072): B = 182192598802 (mod 309237645312), clock 35, endpoint 228255347 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨182192598802, 309237645312⟩, 35, [], 35⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182192598802 309237645312 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 77624 (mod 131072): B = 183138676498 (mod 309237645312), clock 35, endpoint 688321847 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨183138676498, 309237645312⟩, 35, [], 35⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183138676498 309237645312 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 77873 (mod 131072): B = 183726141202 (mod 309237645312), clock 35, endpoint 690529817 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨183726141202, 309237645312⟩, 35, [], 35⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183726141202 309237645312 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 78114 (mod 131072): B = 184294731538 (mod 309237645312), clock 35, endpoint 692666849 + 1162261467 z. -/
def route478 : Chain :=
  ⟨⟨184294731538, 309237645312⟩, 35, [], 35⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184294731538 309237645312 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 78118 (mod 131072): B = 184304168722 (mod 309237645312), clock 35, endpoint 692702318 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨184304168722, 309237645312⟩, 35, [], 35⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184304168722 309237645312 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 78363 (mod 131072): B = 184882196242 (mod 309237645312), clock 35, endpoint 694874819 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨184882196242, 309237645312⟩, 35, [], 35⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184882196242 309237645312 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 78409 (mod 131072): B = 184990723858 (mod 309237645312), clock 35, endpoint 6257544455 + 10460353203 z. -/
def route481 : Chain :=
  ⟨⟨184990723858, 309237645312⟩, 35, [], 35⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184990723858 309237645312 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 79072 (mod 131072): B = 186554937106 (mod 309237645312), clock 35, endpoint 77906864 + 129140163 z. -/
def route482 : Chain :=
  ⟨⟨186554937106, 309237645312⟩, 35, [], 35⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186554937106 309237645312 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 79322 (mod 131072): B = 187144761106 (mod 309237645312), clock 35, endpoint 2110135826 + 3486784401 z. -/
def route483 : Chain :=
  ⟨⟨187144761106, 309237645312⟩, 35, [], 35⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187144761106 309237645312 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 79358 (mod 131072): B = 187229695762 (mod 309237645312), clock 35, endpoint 703697834 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨187229695762, 309237645312⟩, 35, [], 35⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187229695762 309237645312 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 79484 (mod 131072): B = 187526967058 (mod 309237645312), clock 35, endpoint 704815121 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨187526967058, 309237645312⟩, 35, [], 35⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187526967058 309237645312 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 79766 (mod 131072): B = 188192288530 (mod 309237645312), clock 35, endpoint 19097524244 + 31381059609 z. -/
def route486 : Chain :=
  ⟨⟨188192288530, 309237645312⟩, 35, [], 35⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188192288530 309237645312 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 79956 (mod 131072): B = 188640554770 (mod 309237645312), clock 35, endpoint 236333504 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨188640554770, 309237645312⟩, 35, [], 35⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188640554770 309237645312 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 79968 (mod 131072): B = 188668866322 (mod 309237645312), clock 35, endpoint 236368973 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨188668866322, 309237645312⟩, 35, [], 35⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188668866322 309237645312 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 80074 (mod 131072): B = 188918951698 (mod 309237645312), clock 35, endpoint 710046857 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨188918951698, 309237645312⟩, 35, [], 35⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188918951698 309237645312 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 80472 (mod 131072): B = 189857951506 (mod 309237645312), clock 35, endpoint 713576063 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨189857951506, 309237645312⟩, 35, [], 35⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189857951506 309237645312 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 80545 (mod 131072): B = 190030180114 (mod 309237645312), clock 35, endpoint 6428010413 + 10460353203 z. -/
def route491 : Chain :=
  ⟨⟨190030180114, 309237645312⟩, 35, [], 35⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190030180114 309237645312 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 80634 (mod 131072): B = 190240157458 (mod 309237645312), clock 35, endpoint 238337525 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨190240157458, 309237645312⟩, 35, [], 35⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190240157458 309237645312 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 80967 (mod 131072): B = 191025803026 (mod 309237645312), clock 35, endpoint 239321801 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨191025803026, 309237645312⟩, 35, [], 35⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191025803026 309237645312 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 81762 (mod 131072): B = 192901443346 (mod 309237645312), clock 35, endpoint 725014946 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨192901443346, 309237645312⟩, 35, [], 35⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192901443346 309237645312 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 81810 (mod 131072): B = 193014689554 (mod 309237645312), clock 35, endpoint 2176321736 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨193014689554, 309237645312⟩, 35, [], 35⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193014689554 309237645312 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 81846 (mod 131072): B = 193099624210 (mod 309237645312), clock 35, endpoint 725759804 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨193099624210, 309237645312⟩, 35, [], 35⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193099624210 309237645312 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 81927 (mod 131072): B = 193290727186 (mod 309237645312), clock 35, endpoint 2179434176 + 3486784401 z. -/
def route497 : Chain :=
  ⟨⟨193290727186, 309237645312⟩, 35, [], 35⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193290727186 309237645312 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 81952 (mod 131072): B = 193349709586 (mod 309237645312), clock 35, endpoint 726699743 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨193349709586, 309237645312⟩, 35, [], 35⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193349709586 309237645312 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 82095 (mod 131072): B = 193687088914 (mod 309237645312), clock 35, endpoint 727967774 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨193687088914, 309237645312⟩, 35, [], 35⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193687088914 309237645312 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 82183 (mod 131072): B = 193894706962 (mod 309237645312), clock 35, endpoint 728748101 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨193894706962, 309237645312⟩, 35, [], 35⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193894706962 309237645312 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 82314 (mod 131072): B = 194203774738 (mod 309237645312), clock 35, endpoint 2189729171 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨194203774738, 309237645312⟩, 35, [], 35⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194203774738 309237645312 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 82337 (mod 131072): B = 194258038546 (mod 309237645312), clock 35, endpoint 2190341018 + 3486784401 z. -/
def route502 : Chain :=
  ⟨⟨194258038546, 309237645312⟩, 35, [], 35⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194258038546 309237645312 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 82456 (mod 131072): B = 194538794770 (mod 309237645312), clock 35, endpoint 243722963 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨194538794770, 309237645312⟩, 35, [], 35⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194538794770 309237645312 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 82587 (mod 131072): B = 194847862546 (mod 309237645312), clock 35, endpoint 2196991532 + 3486784401 z. -/
def route504 : Chain :=
  ⟨⟨194847862546, 309237645312⟩, 35, [], 35⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194847862546 309237645312 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 82720 (mod 131072): B = 195161648914 (mod 309237645312), clock 35, endpoint 244503290 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨195161648914, 309237645312⟩, 35, [], 35⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195161648914 309237645312 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 82871 (mod 131072): B = 195517902610 (mod 309237645312), clock 35, endpoint 6613639544 + 10460353203 z. -/
def route506 : Chain :=
  ⟨⟨195517902610, 309237645312⟩, 35, [], 35⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195517902610 309237645312 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 82914 (mod 131072): B = 195619352338 (mod 309237645312), clock 35, endpoint 735230135 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨195619352338, 309237645312⟩, 35, [], 35⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195619352338 309237645312 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 83251 (mod 131072): B = 196414435090 (mod 309237645312), clock 35, endpoint 738218432 + 1162261467 z. -/
def route508 : Chain :=
  ⟨⟨196414435090, 309237645312⟩, 35, [], 35⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196414435090 309237645312 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 83339 (mod 131072): B = 196622053138 (mod 309237645312), clock 35, endpoint 738998759 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨196622053138, 309237645312⟩, 35, [], 35⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196622053138 309237645312 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 83688 (mod 131072): B = 197445447442 (mod 309237645312), clock 35, endpoint 247364489 + 387420489 z. -/
def route510 : Chain :=
  ⟨⟨197445447442, 309237645312⟩, 35, [], 35⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197445447442 309237645312 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 83745 (mod 131072): B = 197579927314 (mod 309237645312), clock 35, endpoint 6683390129 + 10460353203 z. -/
def route511 : Chain :=
  ⟨⟨197579927314, 309237645312⟩, 35, [], 35⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197579927314 309237645312 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 83913 (mod 131072): B = 197976289042 (mod 309237645312), clock 35, endpoint 744088619 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨197976289042, 309237645312⟩, 35, [], 35⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197976289042 309237645312 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 84204 (mod 131072): B = 198662844178 (mod 309237645312), clock 35, endpoint 746669018 + 1162261467 z. -/
def route513 : Chain :=
  ⟨⟨198662844178, 309237645312⟩, 35, [], 35⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198662844178 309237645312 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 84950 (mod 131072): B = 200422878994 (mod 309237645312), clock 35, endpoint 753284063 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨200422878994, 309237645312⟩, 35, [], 35⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200422878994 309237645312 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 85092 (mod 131072): B = 200757899026 (mod 309237645312), clock 35, endpoint 754543226 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨200757899026, 309237645312⟩, 35, [], 35⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200757899026 309237645312 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 85208 (mod 131072): B = 201031577362 (mod 309237645312), clock 35, endpoint 251857280 + 387420489 z. -/
def route516 : Chain :=
  ⟨⟨201031577362, 309237645312⟩, 35, [], 35⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201031577362 309237645312 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 85270 (mod 131072): B = 201177853714 (mod 309237645312), clock 35, endpoint 2268364844 + 3486784401 z. -/
def route517 : Chain :=
  ⟨⟨201177853714, 309237645312⟩, 35, [], 35⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201177853714 309237645312 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 85337 (mod 131072): B = 201335926546 (mod 309237645312), clock 35, endpoint 756715727 + 1162261467 z. -/
def route518 : Chain :=
  ⟨⟨201335926546, 309237645312⟩, 35, [], 35⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201335926546 309237645312 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 85494 (mod 131072): B = 201706336018 (mod 309237645312), clock 35, endpoint 758107901 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨201706336018, 309237645312⟩, 35, [], 35⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201706336018 309237645312 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 85514 (mod 131072): B = 201753521938 (mod 309237645312), clock 35, endpoint 2274855743 + 3486784401 z. -/
def route520 : Chain :=
  ⟨⟨201753521938, 309237645312⟩, 35, [], 35⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201753521938 309237645312 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 85521 (mod 131072): B = 201770037010 (mod 309237645312), clock 35, endpoint 6825125873 + 10460353203 z. -/
def route521 : Chain :=
  ⟨⟨201770037010, 309237645312⟩, 35, [], 35⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201770037010 309237645312 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 85542 (mod 131072): B = 201819582226 (mod 309237645312), clock 35, endpoint 2275600601 + 3486784401 z. -/
def route522 : Chain :=
  ⟨⟨201819582226, 309237645312⟩, 35, [], 35⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201819582226 309237645312 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 85722 (mod 131072): B = 202244255506 (mod 309237645312), clock 35, endpoint 20523500732 + 31381059609 z. -/
def route523 : Chain :=
  ⟨⟨202244255506, 309237645312⟩, 35, [], 35⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202244255506 309237645312 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 85787 (mod 131072): B = 202397609746 (mod 309237645312), clock 35, endpoint 2282118104 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨202397609746, 309237645312⟩, 35, [], 35⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202397609746 309237645312 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 86122 (mod 131072): B = 203187973906 (mod 309237645312), clock 35, endpoint 6873089375 + 10460353203 z. -/
def route525 : Chain :=
  ⟨⟨203187973906, 309237645312⟩, 35, [], 35⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203187973906 309237645312 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 86188 (mod 131072): B = 203343687442 (mod 309237645312), clock 35, endpoint 254753948 + 387420489 z. -/
def route526 : Chain :=
  ⟨⟨203343687442, 309237645312⟩, 35, [], 35⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203343687442 309237645312 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 86203 (mod 131072): B = 203379076882 (mod 309237645312), clock 35, endpoint 2293184558 + 3486784401 z. -/
def route527 : Chain :=
  ⟨⟨203379076882, 309237645312⟩, 35, [], 35⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203379076882 309237645312 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 86345 (mod 131072): B = 203714096914 (mod 309237645312), clock 35, endpoint 255218006 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨203714096914, 309237645312⟩, 35, [], 35⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203714096914 309237645312 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 86402 (mod 131072): B = 203848576786 (mod 309237645312), clock 35, endpoint 255386486 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨203848576786, 309237645312⟩, 35, [], 35⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203848576786 309237645312 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 86440 (mod 131072): B = 203938230034 (mod 309237645312), clock 35, endpoint 255498806 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨203938230034, 309237645312⟩, 35, [], 35⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203938230034 309237645312 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 86496 (mod 131072): B = 204070350610 (mod 309237645312), clock 35, endpoint 766992989 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨204070350610, 309237645312⟩, 35, [], 35⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204070350610 309237645312 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 86536 (mod 131072): B = 204164722450 (mod 309237645312), clock 35, endpoint 85260854 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨204164722450, 309237645312⟩, 35, [], 35⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204164722450 309237645312 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 86558 (mod 131072): B = 204216626962 (mod 309237645312), clock 35, endpoint 767542763 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨204216626962, 309237645312⟩, 35, [], 35⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204216626962 309237645312 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 86646 (mod 131072): B = 204424245010 (mod 309237645312), clock 35, endpoint 768323090 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨204424245010, 309237645312⟩, 35, [], 35⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204424245010 309237645312 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 86697 (mod 131072): B = 204544569106 (mod 309237645312), clock 35, endpoint 256258442 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨204544569106, 309237645312⟩, 35, [], 35⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204544569106 309237645312 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 86721 (mod 131072): B = 204601192210 (mod 309237645312), clock 35, endpoint 20762679800 + 31381059609 z. -/
def route536 : Chain :=
  ⟨⟨204601192210, 309237645312⟩, 35, [], 35⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204601192210 309237645312 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 86988 (mod 131072): B = 205231124242 (mod 309237645312), clock 35, endpoint 85706192 + 129140163 z. -/
def route537 : Chain :=
  ⟨⟨205231124242, 309237645312⟩, 35, [], 35⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205231124242 309237645312 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 87031 (mod 131072): B = 205332573970 (mod 309237645312), clock 35, endpoint 2315211059 + 3486784401 z. -/
def route538 : Chain :=
  ⟨⟨205332573970, 309237645312⟩, 35, [], 35⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205332573970 309237645312 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 87159 (mod 131072): B = 205634563858 (mod 309237645312), clock 35, endpoint 772872041 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨205634563858, 309237645312⟩, 35, [], 35⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205634563858 309237645312 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 87230 (mod 131072): B = 205802073874 (mod 309237645312), clock 35, endpoint 20884543814 + 31381059609 z. -/
def route540 : Chain :=
  ⟨⟨205802073874, 309237645312⟩, 35, [], 35⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205802073874 309237645312 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 87432 (mod 131072): B = 206278651666 (mod 309237645312), clock 35, endpoint 258430943 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨206278651666, 309237645312⟩, 35, [], 35⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206278651666 309237645312 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 87438 (mod 131072): B = 206292807442 (mod 309237645312), clock 35, endpoint 775346033 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨206292807442, 309237645312⟩, 35, [], 35⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206292807442 309237645312 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 87740 (mod 131072): B = 207005314834 (mod 309237645312), clock 35, endpoint 778023974 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨207005314834, 309237645312⟩, 35, [], 35⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207005314834 309237645312 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 88022 (mod 131072): B = 207670636306 (mod 309237645312), clock 35, endpoint 2341573697 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨207670636306, 309237645312⟩, 35, [], 35⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207670636306 309237645312 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 88167 (mod 131072): B = 208012734226 (mod 309237645312), clock 35, endpoint 260603444 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨208012734226, 309237645312⟩, 35, [], 35⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208012734226 309237645312 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 88449 (mod 131072): B = 208678055698 (mod 309237645312), clock 35, endpoint 784310924 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨208678055698, 309237645312⟩, 35, [], 35⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208678055698 309237645312 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 88676 (mod 131072): B = 209213615890 (mod 309237645312), clock 35, endpoint 262107938 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨209213615890, 309237645312⟩, 35, [], 35⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209213615890 309237645312 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 88913 (mod 131072): B = 209772769042 (mod 309237645312), clock 35, endpoint 2365276124 + 3486784401 z. -/
def route548 : Chain :=
  ⟨⟨209772769042, 309237645312⟩, 35, [], 35⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209772769042 309237645312 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 88940 (mod 131072): B = 209836470034 (mod 309237645312), clock 35, endpoint 262888265 + 387420489 z. -/
def route549 : Chain :=
  ⟨⟨209836470034, 309237645312⟩, 35, [], 35⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209836470034 309237645312 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 89297 (mod 131072): B = 210678738706 (mod 309237645312), clock 35, endpoint 2375491313 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨210678738706, 309237645312⟩, 35, [], 35⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210678738706 309237645312 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 89339 (mod 131072): B = 210777829138 (mod 309237645312), clock 35, endpoint 7129825796 + 10460353203 z. -/
def route551 : Chain :=
  ⟨⟨210777829138, 309237645312⟩, 35, [], 35⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210777829138 309237645312 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 89417 (mod 131072): B = 210961854226 (mod 309237645312), clock 35, endpoint 792894521 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨210961854226, 309237645312⟩, 35, [], 35⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210961854226 309237645312 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 89473 (mod 131072): B = 211093974802 (mod 309237645312), clock 35, endpoint 2380173275 + 3486784401 z. -/
def route553 : Chain :=
  ⟨⟨211093974802, 309237645312⟩, 35, [], 35⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211093974802 309237645312 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 89498 (mod 131072): B = 211152957202 (mod 309237645312), clock 35, endpoint 7142514977 + 10460353203 z. -/
def route554 : Chain :=
  ⟨⟨211152957202, 309237645312⟩, 35, [], 35⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211152957202 309237645312 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 89521 (mod 131072): B = 211207221010 (mod 309237645312), clock 35, endpoint 7144350518 + 10460353203 z. -/
def route555 : Chain :=
  ⟨⟨211207221010, 309237645312⟩, 35, [], 35⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211207221010 309237645312 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 90510 (mod 131072): B = 213540564754 (mod 309237645312), clock 35, endpoint 2407759607 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨213540564754, 309237645312⟩, 35, [], 35⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213540564754 309237645312 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 90554 (mod 131072): B = 213644373778 (mod 309237645312), clock 35, endpoint 802976699 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨213644373778, 309237645312⟩, 35, [], 35⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213644373778 309237645312 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 90657 (mod 131072): B = 213887381266 (mod 309237645312), clock 35, endpoint 7235010317 + 10460353203 z. -/
def route558 : Chain :=
  ⟨⟨213887381266, 309237645312⟩, 35, [], 35⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213887381266 309237645312 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 90720 (mod 131072): B = 214036016914 (mod 309237645312), clock 35, endpoint 89383187 + 129140163 z. -/
def route559 : Chain :=
  ⟨⟨214036016914, 309237645312⟩, 35, [], 35⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214036016914 309237645312 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 90919 (mod 131072): B = 214505516818 (mod 309237645312), clock 35, endpoint 268737761 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨214505516818, 309237645312⟩, 35, [], 35⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214505516818 309237645312 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 91025 (mod 131072): B = 214755602194 (mod 309237645312), clock 35, endpoint 807153221 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨214755602194, 309237645312⟩, 35, [], 35⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214755602194 309237645312 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 91098 (mod 131072): B = 214927830802 (mod 309237645312), clock 35, endpoint 7270204835 + 10460353203 z. -/
def route562 : Chain :=
  ⟨⟨214927830802, 309237645312⟩, 35, [], 35⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214927830802 309237645312 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 91164 (mod 131072): B = 215083544338 (mod 309237645312), clock 35, endpoint 269461928 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨215083544338, 309237645312⟩, 35, [], 35⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215083544338 309237645312 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 91224 (mod 131072): B = 215225102098 (mod 309237645312), clock 35, endpoint 808917824 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨215225102098, 309237645312⟩, 35, [], 35⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215225102098 309237645312 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 91321 (mod 131072): B = 215453953810 (mod 309237645312), clock 35, endpoint 269925986 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨215453953810, 309237645312⟩, 35, [], 35⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215453953810 309237645312 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 91674 (mod 131072): B = 216286785298 (mod 309237645312), clock 35, endpoint 2438724395 + 3486784401 z. -/
def route566 : Chain :=
  ⟨⟨216286785298, 309237645312⟩, 35, [], 35⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216286785298 309237645312 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 92187 (mod 131072): B = 217497104146 (mod 309237645312), clock 35, endpoint 22071341234 + 31381059609 z. -/
def route567 : Chain :=
  ⟨⟨217497104146, 309237645312⟩, 35, [], 35⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217497104146 309237645312 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 92225 (mod 131072): B = 217586757394 (mod 309237645312), clock 35, endpoint 2453382128 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨217586757394, 309237645312⟩, 35, [], 35⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217586757394 309237645312 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 92408 (mod 131072): B = 218018508562 (mod 309237645312), clock 35, endpoint 273138923 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨218018508562, 309237645312⟩, 35, [], 35⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218018508562 309237645312 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 92414 (mod 131072): B = 218032664338 (mod 309237645312), clock 35, endpoint 819469973 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨218032664338, 309237645312⟩, 35, [], 35⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218032664338 309237645312 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 92734 (mod 131072): B = 218787639058 (mod 309237645312), clock 35, endpoint 2466922574 + 3486784401 z. -/
def route571 : Chain :=
  ⟨⟨218787639058, 309237645312⟩, 35, [], 35⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218787639058 309237645312 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 93208 (mod 131072): B = 219905945362 (mod 309237645312), clock 35, endpoint 91834517 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨219905945362, 309237645312⟩, 35, [], 35⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219905945362 309237645312 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 93538 (mod 131072): B = 220684513042 (mod 309237645312), clock 35, endpoint 2488310624 + 3486784401 z. -/
def route573 : Chain :=
  ⟨⟨220684513042, 309237645312⟩, 35, [], 35⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220684513042 309237645312 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 93647 (mod 131072): B = 220941676306 (mod 309237645312), clock 35, endpoint 830403416 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨220941676306, 309237645312⟩, 35, [], 35⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220941676306 309237645312 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 93652 (mod 131072): B = 220953472786 (mod 309237645312), clock 35, endpoint 276815918 + 387420489 z. -/
def route575 : Chain :=
  ⟨⟨220953472786, 309237645312⟩, 35, [], 35⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220953472786 309237645312 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 93783 (mod 131072): B = 221262540562 (mod 309237645312), clock 35, endpoint 2494828127 + 3486784401 z. -/
def route576 : Chain :=
  ⟨⟨221262540562, 309237645312⟩, 35, [], 35⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221262540562 309237645312 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 93796 (mod 131072): B = 221293211410 (mod 309237645312), clock 35, endpoint 831724652 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨221293211410, 309237645312⟩, 35, [], 35⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221293211410 309237645312 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 93916 (mod 131072): B = 221576326930 (mod 309237645312), clock 35, endpoint 277596245 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨221576326930, 309237645312⟩, 35, [], 35⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221576326930 309237645312 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 93960 (mod 131072): B = 221680135954 (mod 309237645312), clock 35, endpoint 833178899 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨221680135954, 309237645312⟩, 35, [], 35⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221680135954 309237645312 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 94185 (mod 131072): B = 222210977554 (mod 309237645312), clock 35, endpoint 22549699370 + 31381059609 z. -/
def route580 : Chain :=
  ⟨⟨222210977554, 309237645312⟩, 35, [], 35⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222210977554 309237645312 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 94474 (mod 131072): B = 222892814098 (mod 309237645312), clock 35, endpoint 7539630437 + 10460353203 z. -/
def route581 : Chain :=
  ⟨⟨222892814098, 309237645312⟩, 35, [], 35⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222892814098 309237645312 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 94562 (mod 131072): B = 223100432146 (mod 309237645312), clock 35, endpoint 7546653380 + 10460353203 z. -/
def route582 : Chain :=
  ⟨⟨223100432146, 309237645312⟩, 35, [], 35⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223100432146 309237645312 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 94776 (mod 131072): B = 223605321490 (mod 309237645312), clock 35, endpoint 840414656 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨223605321490, 309237645312⟩, 35, [], 35⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223605321490 309237645312 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 94890 (mod 131072): B = 223874281234 (mod 309237645312), clock 35, endpoint 7572829799 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨223874281234, 309237645312⟩, 35, [], 35⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223874281234 309237645312 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 94956 (mod 131072): B = 224029994770 (mod 309237645312), clock 35, endpoint 842010779 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨224029994770, 309237645312⟩, 35, [], 35⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224029994770 309237645312 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 95354 (mod 131072): B = 224968994578 (mod 309237645312), clock 35, endpoint 845539985 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨224968994578, 309237645312⟩, 35, [], 35⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224968994578 309237645312 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 95486 (mod 131072): B = 225280421650 (mod 309237645312), clock 35, endpoint 2540131427 + 3486784401 z. -/
def route587 : Chain :=
  ⟨⟨225280421650, 309237645312⟩, 35, [], 35⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225280421650 309237645312 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 95631 (mod 131072): B = 225622519570 (mod 309237645312), clock 35, endpoint 282665414 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨225622519570, 309237645312⟩, 35, [], 35⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225622519570 309237645312 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 95718 (mod 131072): B = 225827778322 (mod 309237645312), clock 35, endpoint 7638909302 + 10460353203 z. -/
def route589 : Chain :=
  ⟨⟨225827778322, 309237645312⟩, 35, [], 35⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225827778322 309237645312 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 95963 (mod 131072): B = 226405805842 (mod 309237645312), clock 35, endpoint 7658461811 + 10460353203 z. -/
def route590 : Chain :=
  ⟨⟨226405805842, 309237645312⟩, 35, [], 35⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226405805842 309237645312 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 96026 (mod 131072): B = 226554441490 (mod 309237645312), clock 35, endpoint 2554496534 + 3486784401 z. -/
def route591 : Chain :=
  ⟨⟨226554441490, 309237645312⟩, 35, [], 35⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226554441490 309237645312 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 96265 (mod 131072): B = 227118313234 (mod 309237645312), clock 35, endpoint 853618142 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨227118313234, 309237645312⟩, 35, [], 35⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227118313234 309237645312 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 96266 (mod 131072): B = 227120672530 (mod 309237645312), clock 35, endpoint 2560881026 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨227120672530, 309237645312⟩, 35, [], 35⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227120672530 309237645312 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 96284 (mod 131072): B = 227163139858 (mod 309237645312), clock 35, endpoint 853786622 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨227163139858, 309237645312⟩, 35, [], 35⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227163139858 309237645312 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 96334 (mod 131072): B = 227281104658 (mod 309237645312), clock 35, endpoint 7688069903 + 10460353203 z. -/
def route595 : Chain :=
  ⟨⟨227281104658, 309237645312⟩, 35, [], 35⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227281104658 309237645312 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 96940 (mod 131072): B = 228710838034 (mod 309237645312), clock 35, endpoint 95511512 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨228710838034, 309237645312⟩, 35, [], 35⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228710838034 309237645312 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 97050 (mod 131072): B = 228970360594 (mod 309237645312), clock 35, endpoint 7745211110 + 10460353203 z. -/
def route597 : Chain :=
  ⟨⟨228970360594, 309237645312⟩, 35, [], 35⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228970360594 309237645312 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 97270 (mod 131072): B = 229489405714 (mod 309237645312), clock 35, endpoint 2587589489 + 3486784401 z. -/
def route598 : Chain :=
  ⟨⟨229489405714, 309237645312⟩, 35, [], 35⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229489405714 309237645312 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 97384 (mod 131072): B = 229758365458 (mod 309237645312), clock 35, endpoint 287846903 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨229758365458, 309237645312⟩, 35, [], 35⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229758365458 309237645312 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 97532 (mod 131072): B = 230107541266 (mod 309237645312), clock 35, endpoint 864853076 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨230107541266, 309237645312⟩, 35, [], 35⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230107541266 309237645312 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 97563 (mod 131072): B = 230180679442 (mod 309237645312), clock 35, endpoint 7786151669 + 10460353203 z. -/
def route601 : Chain :=
  ⟨⟨230180679442, 309237645312⟩, 35, [], 35⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230180679442 309237645312 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 97649 (mod 131072): B = 230383578898 (mod 309237645312), clock 35, endpoint 2597671667 + 3486784401 z. -/
def route602 : Chain :=
  ⟨⟨230383578898, 309237645312⟩, 35, [], 35⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230383578898 309237645312 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 97920 (mod 131072): B = 231022948114 (mod 309237645312), clock 35, endpoint 96477068 + 129140163 z. -/
def route603 : Chain :=
  ⟨⟨231022948114, 309237645312⟩, 35, [], 35⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231022948114 309237645312 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 98091 (mod 131072): B = 231426387730 (mod 309237645312), clock 35, endpoint 869809925 + 1162261467 z. -/
def route604 : Chain :=
  ⟨⟨231426387730, 309237645312⟩, 35, [], 35⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231426387730 309237645312 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 98119 (mod 131072): B = 231492448018 (mod 309237645312), clock 35, endpoint 290019404 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨231492448018, 309237645312⟩, 35, [], 35⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231492448018 309237645312 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 98139 (mod 131072): B = 231539633938 (mod 309237645312), clock 35, endpoint 2610706673 + 3486784401 z. -/
def route606 : Chain :=
  ⟨⟨231539633938, 309237645312⟩, 35, [], 35⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231539633938 309237645312 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 98184 (mod 131072): B = 231645802258 (mod 309237645312), clock 35, endpoint 96737177 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨231645802258, 309237645312⟩, 35, [], 35⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231645802258 309237645312 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 98244 (mod 131072): B = 231787360018 (mod 309237645312), clock 35, endpoint 871166630 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨231787360018, 309237645312⟩, 35, [], 35⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231787360018 309237645312 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 98294 (mod 131072): B = 231905324818 (mod 309237645312), clock 35, endpoint 7844489975 + 10460353203 z. -/
def route609 : Chain :=
  ⟨⟨231905324818, 309237645312⟩, 35, [], 35⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231905324818 309237645312 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 98694 (mod 131072): B = 232849043218 (mod 309237645312), clock 35, endpoint 2625470813 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨232849043218, 309237645312⟩, 35, [], 35⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232849043218 309237645312 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 98712 (mod 131072): B = 232891510546 (mod 309237645312), clock 35, endpoint 97257395 + 129140163 z. -/
def route611 : Chain :=
  ⟨⟨232891510546, 309237645312⟩, 35, [], 35⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232891510546 309237645312 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 98753 (mod 131072): B = 232988241682 (mod 309237645312), clock 35, endpoint 875680112 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨232988241682, 309237645312⟩, 35, [], 35⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232988241682 309237645312 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 98759 (mod 131072): B = 233002397458 (mod 309237645312), clock 35, endpoint 2627199947 + 3486784401 z. -/
def route613 : Chain :=
  ⟨⟨233002397458, 309237645312⟩, 35, [], 35⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233002397458 309237645312 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 99030 (mod 131072): B = 233641766674 (mod 309237645312), clock 35, endpoint 292712123 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨233641766674, 309237645312⟩, 35, [], 35⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233641766674 309237645312 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 99249 (mod 131072): B = 234158452498 (mod 309237645312), clock 35, endpoint 2640234953 + 3486784401 z. -/
def route615 : Chain :=
  ⟨⟨234158452498, 309237645312⟩, 35, [], 35⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234158452498 309237645312 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 99268 (mod 131072): B = 234203279122 (mod 309237645312), clock 35, endpoint 2640740393 + 3486784401 z. -/
def route616 : Chain :=
  ⟨⟨234203279122, 309237645312⟩, 35, [], 35⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234203279122 309237645312 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 99294 (mod 131072): B = 234264620818 (mod 309237645312), clock 35, endpoint 293492450 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨234264620818, 309237645312⟩, 35, [], 35⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234264620818 309237645312 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 99383 (mod 131072): B = 234474598162 (mod 309237645312), clock 35, endpoint 2643799628 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨234474598162, 309237645312⟩, 35, [], 35⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234474598162 309237645312 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 99665 (mod 131072): B = 235139919634 (mod 309237645312), clock 35, endpoint 2651301407 + 3486784401 z. -/
def route619 : Chain :=
  ⟨⟨235139919634, 309237645312⟩, 35, [], 35⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235139919634 309237645312 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 99689 (mod 131072): B = 235196542738 (mod 309237645312), clock 35, endpoint 2651939858 + 3486784401 z. -/
def route620 : Chain :=
  ⟨⟨235196542738, 309237645312⟩, 35, [], 35⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235196542738 309237645312 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 99938 (mod 131072): B = 235784007442 (mod 309237645312), clock 35, endpoint 2658563768 + 3486784401 z. -/
def route621 : Chain :=
  ⟨⟨235784007442, 309237645312⟩, 35, [], 35⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235784007442 309237645312 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 99978 (mod 131072): B = 235878379282 (mod 309237645312), clock 35, endpoint 886542617 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨235878379282, 309237645312⟩, 35, [], 35⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235878379282 309237645312 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 100001 (mod 131072): B = 235932643090 (mod 309237645312), clock 35, endpoint 886746566 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨235932643090, 309237645312⟩, 35, [], 35⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235932643090 309237645312 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 100049 (mod 131072): B = 236045889298 (mod 309237645312), clock 35, endpoint 2661516596 + 3486784401 z. -/
def route624 : Chain :=
  ⟨⟨236045889298, 309237645312⟩, 35, [], 35⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236045889298 309237645312 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 101518 (mod 131072): B = 239511695122 (mod 309237645312), clock 35, endpoint 300066113 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨239511695122, 309237645312⟩, 35, [], 35⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239511695122 309237645312 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 101782 (mod 131072): B = 240134549266 (mod 309237645312), clock 35, endpoint 300846440 + 387420489 z. -/
def route626 : Chain :=
  ⟨⟨240134549266, 309237645312⟩, 35, [], 35⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240134549266 309237645312 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 102102 (mod 131072): B = 240889523986 (mod 309237645312), clock 35, endpoint 905376872 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨240889523986, 309237645312⟩, 35, [], 35⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240889523986 309237645312 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 102246 (mod 131072): B = 241229262610 (mod 309237645312), clock 35, endpoint 2719961309 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨241229262610, 309237645312⟩, 35, [], 35⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241229262610 309237645312 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 102348 (mod 131072): B = 241469910802 (mod 309237645312), clock 35, endpoint 302519414 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨241469910802, 309237645312⟩, 35, [], 35⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241469910802 309237645312 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 102360 (mod 131072): B = 241498222354 (mod 309237645312), clock 35, endpoint 302554883 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨241498222354, 309237645312⟩, 35, [], 35⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241498222354 309237645312 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 102366 (mod 131072): B = 241512378130 (mod 309237645312), clock 35, endpoint 907717853 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨241512378130, 309237645312⟩, 35, [], 35⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241512378130 309237645312 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 102444 (mod 131072): B = 241696403218 (mod 309237645312), clock 35, endpoint 100934390 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨241696403218, 309237645312⟩, 35, [], 35⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241696403218 309237645312 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 102491 (mod 131072): B = 241807290130 (mod 309237645312), clock 35, endpoint 2726478812 + 3486784401 z. -/
def route633 : Chain :=
  ⟨⟨241807290130, 309237645312⟩, 35, [], 35⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241807290130 309237645312 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 102657 (mod 131072): B = 242198933266 (mod 309237645312), clock 35, endpoint 2730894752 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨242198933266, 309237645312⟩, 35, [], 35⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242198933266 309237645312 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 102730 (mod 131072): B = 242371161874 (mod 309237645312), clock 35, endpoint 910945568 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨242371161874, 309237645312⟩, 35, [], 35⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242371161874 309237645312 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 102894 (mod 131072): B = 242758086418 (mod 309237645312), clock 35, endpoint 912399815 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨242758086418, 309237645312⟩, 35, [], 35⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242758086418 309237645312 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 102952 (mod 131072): B = 242894925586 (mod 309237645312), clock 35, endpoint 304304708 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨242894925586, 309237645312⟩, 35, [], 35⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242894925586 309237645312 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 103239 (mod 131072): B = 243572043538 (mod 309237645312), clock 35, endpoint 915459050 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨243572043538, 309237645312⟩, 35, [], 35⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243572043538 309237645312 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 103270 (mod 131072): B = 243645181714 (mod 309237645312), clock 35, endpoint 8241605435 + 10460353203 z. -/
def route639 : Chain :=
  ⟨⟨243645181714, 309237645312⟩, 35, [], 35⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243645181714 309237645312 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 103465 (mod 131072): B = 244105244434 (mod 309237645312), clock 35, endpoint 917463071 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨244105244434, 309237645312⟩, 35, [], 35⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244105244434 309237645312 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 103515 (mod 131072): B = 244223209234 (mod 309237645312), clock 35, endpoint 8261157944 + 10460353203 z. -/
def route641 : Chain :=
  ⟨⟨244223209234, 309237645312⟩, 35, [], 35⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244223209234 309237645312 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 103670 (mod 131072): B = 244588900114 (mod 309237645312), clock 35, endpoint 2757842633 + 3486784401 z. -/
def route642 : Chain :=
  ⟨⟨244588900114, 309237645312⟩, 35, [], 35⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244588900114 309237645312 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 103868 (mod 131072): B = 245056040722 (mod 309237645312), clock 35, endpoint 307012205 + 387420489 z. -/
def route643 : Chain :=
  ⟨⟨245056040722, 309237645312⟩, 35, [], 35⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245056040722 309237645312 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 104026 (mod 131072): B = 245428809490 (mod 309237645312), clock 35, endpoint 2767312964 + 3486784401 z. -/
def route644 : Chain :=
  ⟨⟨245428809490, 309237645312⟩, 35, [], 35⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245428809490 309237645312 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 104250 (mod 131072): B = 245957291794 (mod 309237645312), clock 35, endpoint 74878339241 + 94143178827 z. -/
def route645 : Chain :=
  ⟨⟨245957291794, 309237645312⟩, 35, [], 35⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245957291794 309237645312 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 104338 (mod 131072): B = 246164909842 (mod 309237645312), clock 35, endpoint 8326838414 + 10460353203 z. -/
def route646 : Chain :=
  ⟨⟨246164909842, 309237645312⟩, 35, [], 35⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246164909842 309237645312 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 104590 (mod 131072): B = 246759452434 (mod 309237645312), clock 35, endpoint 927438842 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨246759452434, 309237645312⟩, 35, [], 35⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246759452434 309237645312 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 104977 (mod 131072): B = 247672499986 (mod 309237645312), clock 35, endpoint 930870506 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨247672499986, 309237645312⟩, 35, [], 35⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247672499986 309237645312 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 105111 (mod 131072): B = 247988645650 (mod 309237645312), clock 35, endpoint 932058731 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨247988645650, 309237645312⟩, 35, [], 35⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247988645650 309237645312 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 105112 (mod 131072): B = 247991004946 (mod 309237645312), clock 35, endpoint 310689200 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨247991004946, 309237645312⟩, 35, [], 35⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247991004946 309237645312 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 105306 (mod 131072): B = 248448708370 (mod 309237645312), clock 35, endpoint 933787865 + 1162261467 z. -/
def route651 : Chain :=
  ⟨⟨248448708370, 309237645312⟩, 35, [], 35⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248448708370 309237645312 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 105978 (mod 131072): B = 250034155282 (mod 309237645312), clock 35, endpoint 2819240174 + 3486784401 z. -/
def route652 : Chain :=
  ⟨⟨250034155282, 309237645312⟩, 35, [], 35⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250034155282 309237645312 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 106080 (mod 131072): B = 250274803474 (mod 309237645312), clock 35, endpoint 313550399 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨250274803474, 309237645312⟩, 35, [], 35⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250274803474 309237645312 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 106092 (mod 131072): B = 250303115026 (mod 309237645312), clock 35, endpoint 313585868 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨250303115026, 309237645312⟩, 35, [], 35⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250303115026 309237645312 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 106116 (mod 131072): B = 250359738130 (mod 309237645312), clock 35, endpoint 228655811756 + 282429536481 z. -/
def route655 : Chain :=
  ⟨⟨250359738130, 309237645312⟩, 35, [], 35⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250359738130 309237645312 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 106217 (mod 131072): B = 250598027026 (mod 309237645312), clock 35, endpoint 941866022 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨250598027026, 309237645312⟩, 35, [], 35⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250598027026 309237645312 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 106241 (mod 131072): B = 250654650130 (mod 309237645312), clock 35, endpoint 2826236513 + 3486784401 z. -/
def route657 : Chain :=
  ⟨⟨250654650130, 309237645312⟩, 35, [], 35⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250654650130 309237645312 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 106383 (mod 131072): B = 250989670162 (mod 309237645312), clock 35, endpoint 104815334 + 129140163 z. -/
def route658 : Chain :=
  ⟨⟨250989670162, 309237645312⟩, 35, [], 35⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250989670162 309237645312 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 106466 (mod 131072): B = 251185491730 (mod 309237645312), clock 35, endpoint 944073992 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨251185491730, 309237645312⟩, 35, [], 35⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251185491730 309237645312 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 106494 (mod 131072): B = 251251552018 (mod 309237645312), clock 35, endpoint 314774093 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨251251552018, 309237645312⟩, 35, [], 35⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251251552018 309237645312 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 106713 (mod 131072): B = 251768237842 (mod 309237645312), clock 35, endpoint 2838792683 + 3486784401 z. -/
def route661 : Chain :=
  ⟨⟨251768237842, 309237645312⟩, 35, [], 35⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251768237842 309237645312 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 107002 (mod 131072): B = 252450074386 (mod 309237645312), clock 35, endpoint 8539442030 + 10460353203 z. -/
def route662 : Chain :=
  ⟨⟨252450074386, 309237645312⟩, 35, [], 35⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252450074386 309237645312 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 107131 (mod 131072): B = 252754423570 (mod 309237645312), clock 35, endpoint 8549737022 + 10460353203 z. -/
def route663 : Chain :=
  ⟨⟨252754423570, 309237645312⟩, 35, [], 35⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252754423570 309237645312 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 107342 (mod 131072): B = 253252235026 (mod 309237645312), clock 35, endpoint 951841793 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨253252235026, 309237645312⟩, 35, [], 35⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253252235026 309237645312 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 107425 (mod 131072): B = 253448056594 (mod 309237645312), clock 35, endpoint 2857733345 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨253448056594, 309237645312⟩, 35, [], 35⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253448056594 309237645312 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 107465 (mod 131072): B = 253542428434 (mod 309237645312), clock 35, endpoint 952932476 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨253542428434, 309237645312⟩, 35, [], 35⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253542428434 309237645312 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 108070 (mod 131072): B = 254969802514 (mod 309237645312), clock 35, endpoint 8624675009 + 10460353203 z. -/
def route667 : Chain :=
  ⟨⟨254969802514, 309237645312⟩, 35, [], 35⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254969802514 309237645312 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 108071 (mod 131072): B = 254972161810 (mod 309237645312), clock 35, endpoint 319435364 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨254972161810, 309237645312⟩, 35, [], 35⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254972161810 309237645312 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 108136 (mod 131072): B = 255125516050 (mod 309237645312), clock 35, endpoint 106542497 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨255125516050, 309237645312⟩, 35, [], 35⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255125516050 309237645312 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 108568 (mod 131072): B = 256144731922 (mod 309237645312), clock 35, endpoint 320904389 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨256144731922, 309237645312⟩, 35, [], 35⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256144731922 309237645312 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 108737 (mod 131072): B = 256543452946 (mod 309237645312), clock 35, endpoint 321403916 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨256543452946, 309237645312⟩, 35, [], 35⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256543452946 309237645312 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 108844 (mod 131072): B = 256795897618 (mod 309237645312), clock 35, endpoint 321720185 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨256795897618, 309237645312⟩, 35, [], 35⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256795897618 309237645312 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 108887 (mod 131072): B = 256897347346 (mod 309237645312), clock 35, endpoint 2896625549 + 3486784401 z. -/
def route673 : Chain :=
  ⟨⟨256897347346, 309237645312⟩, 35, [], 35⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256897347346 309237645312 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 109002 (mod 131072): B = 257168666386 (mod 309237645312), clock 35, endpoint 2899684784 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨257168666386, 309237645312⟩, 35, [], 35⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257168666386 309237645312 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 109214 (mod 131072): B = 257668837138 (mod 309237645312), clock 35, endpoint 968441474 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨257668837138, 309237645312⟩, 35, [], 35⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257668837138 309237645312 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 109246 (mod 131072): B = 257744334610 (mod 309237645312), clock 35, endpoint 322908410 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨257744334610, 309237645312⟩, 35, [], 35⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257744334610 309237645312 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 109307 (mod 131072): B = 257888251666 (mod 309237645312), clock 35, endpoint 2907798410 + 3486784401 z. -/
def route677 : Chain :=
  ⟨⟨257888251666, 309237645312⟩, 35, [], 35⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257888251666 309237645312 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 109566 (mod 131072): B = 258499309330 (mod 309237645312), clock 35, endpoint 971562782 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨258499309330, 309237645312⟩, 35, [], 35⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258499309330 309237645312 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 109641 (mod 131072): B = 258676256530 (mod 309237645312), clock 35, endpoint 2916683498 + 3486784401 z. -/
def route679 : Chain :=
  ⟨⟨258676256530, 309237645312⟩, 35, [], 35⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258676256530 309237645312 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 109953 (mod 131072): B = 259412356882 (mod 309237645312), clock 35, endpoint 974994446 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨259412356882, 309237645312⟩, 35, [], 35⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259412356882 309237645312 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 110038 (mod 131072): B = 259612897042 (mod 309237645312), clock 35, endpoint 325249391 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨259612897042, 309237645312⟩, 35, [], 35⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259612897042 309237645312 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 110087 (mod 131072): B = 259728502546 (mod 309237645312), clock 35, endpoint 976182671 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨259728502546, 309237645312⟩, 35, [], 35⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259728502546 309237645312 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 110198 (mod 131072): B = 259990384402 (mod 309237645312), clock 35, endpoint 977166947 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨259990384402, 309237645312⟩, 35, [], 35⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259990384402 309237645312 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 110360 (mod 131072): B = 260372590354 (mod 309237645312), clock 35, endpoint 108733718 + 129140163 z. -/
def route684 : Chain :=
  ⟨⟨260372590354, 309237645312⟩, 35, [], 35⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260372590354 309237645312 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 110414 (mod 131072): B = 260499992338 (mod 309237645312), clock 35, endpoint 2937246887 + 3486784401 z. -/
def route685 : Chain :=
  ⟨⟨260499992338, 309237645312⟩, 35, [], 35⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260499992338 309237645312 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 110491 (mod 131072): B = 260681658130 (mod 309237645312), clock 35, endpoint 2939295242 + 3486784401 z. -/
def route686 : Chain :=
  ⟨⟨260681658130, 309237645312⟩, 35, [], 35⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260681658130 309237645312 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 110823 (mod 131072): B = 261464944402 (mod 309237645312), clock 35, endpoint 327569681 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨261464944402, 309237645312⟩, 35, [], 35⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261464944402 309237645312 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 111049 (mod 131072): B = 261998145298 (mod 309237645312), clock 35, endpoint 328237688 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨261998145298, 309237645312⟩, 35, [], 35⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261998145298 309237645312 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 111068 (mod 131072): B = 262042971922 (mod 309237645312), clock 35, endpoint 328293848 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨262042971922, 309237645312⟩, 35, [], 35⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262042971922 309237645312 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 111332 (mod 131072): B = 262665826066 (mod 309237645312), clock 35, endpoint 329074175 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨262665826066, 309237645312⟩, 35, [], 35⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262665826066 309237645312 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 111620 (mod 131072): B = 263345303314 (mod 309237645312), clock 35, endpoint 2969328962 + 3486784401 z. -/
def route691 : Chain :=
  ⟨⟨263345303314, 309237645312⟩, 35, [], 35⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263345303314 309237645312 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 111771 (mod 131072): B = 263701557010 (mod 309237645312), clock 35, endpoint 991115291 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨263701557010, 309237645312⟩, 35, [], 35⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263701557010 309237645312 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 111960 (mod 131072): B = 264147463954 (mod 309237645312), clock 35, endpoint 330930407 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨264147463954, 309237645312⟩, 35, [], 35⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264147463954 309237645312 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 112300 (mod 131072): B = 264949624594 (mod 309237645312), clock 35, endpoint 331935374 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨264949624594, 309237645312⟩, 35, [], 35⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264949624594 309237645312 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 112518 (mod 131072): B = 265463951122 (mod 309237645312), clock 35, endpoint 2993217605 + 3486784401 z. -/
def route695 : Chain :=
  ⟨⟨265463951122, 309237645312⟩, 35, [], 35⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265463951122 309237645312 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 112526 (mod 131072): B = 265482825490 (mod 309237645312), clock 35, endpoint 332603381 + 387420489 z. -/
def route696 : Chain :=
  ⟨⟨265482825490, 309237645312⟩, 35, [], 35⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265482825490 309237645312 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 112660 (mod 131072): B = 265798971154 (mod 309237645312), clock 35, endpoint 110999819 + 129140163 z. -/
def route697 : Chain :=
  ⟨⟨265798971154, 309237645312⟩, 35, [], 35⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265798971154 309237645312 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 112790 (mod 131072): B = 266105679634 (mod 309237645312), clock 35, endpoint 333383708 + 387420489 z. -/
def route698 : Chain :=
  ⟨⟨266105679634, 309237645312⟩, 35, [], 35⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266105679634 309237645312 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 112802 (mod 131072): B = 266133991186 (mod 309237645312), clock 35, endpoint 333419177 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨266133991186, 309237645312⟩, 35, [], 35⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266133991186 309237645312 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 112846 (mod 131072): B = 266237800210 (mod 309237645312), clock 35, endpoint 1000647695 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨266237800210, 309237645312⟩, 35, [], 35⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266237800210 309237645312 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 113153 (mod 131072): B = 266962104082 (mod 309237645312), clock 35, endpoint 1003369970 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨266962104082, 309237645312⟩, 35, [], 35⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266962104082 309237645312 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 113191 (mod 131072): B = 267051757330 (mod 309237645312), clock 35, endpoint 1003706930 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨267051757330, 309237645312⟩, 35, [], 35⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267051757330 309237645312 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 113544 (mod 131072): B = 267884588818 (mod 309237645312), clock 35, endpoint 335612369 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨267884588818, 309237645312⟩, 35, [], 35⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267884588818 309237645312 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 113640 (mod 131072): B = 268111081234 (mod 309237645312), clock 35, endpoint 111965375 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨268111081234, 309237645312⟩, 35, [], 35⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268111081234 309237645312 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 113762 (mod 131072): B = 268398915346 (mod 309237645312), clock 35, endpoint 3026310560 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨268398915346, 309237645312⟩, 35, [], 35⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268398915346 309237645312 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 113825 (mod 131072): B = 268547550994 (mod 309237645312), clock 35, endpoint 27251878403 + 31381059609 z. -/
def route706 : Chain :=
  ⟨⟨268547550994, 309237645312⟩, 35, [], 35⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268547550994 309237645312 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 113863 (mod 131072): B = 268637204242 (mod 309237645312), clock 35, endpoint 3028997369 + 3486784401 z. -/
def route707 : Chain :=
  ⟨⟨268637204242, 309237645312⟩, 35, [], 35⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268637204242 309237645312 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 113930 (mod 131072): B = 268795277074 (mod 309237645312), clock 35, endpoint 1010259902 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨268795277074, 309237645312⟩, 35, [], 35⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268795277074 309237645312 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 113976 (mod 131072): B = 268903804690 (mod 309237645312), clock 35, endpoint 9096010202 + 10460353203 z. -/
def route709 : Chain :=
  ⟨⟨268903804690, 309237645312⟩, 35, [], 35⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268903804690 309237645312 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 114018 (mod 131072): B = 269002895122 (mod 309237645312), clock 35, endpoint 1011040229 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨269002895122, 309237645312⟩, 35, [], 35⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269002895122 309237645312 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 114092 (mod 131072): B = 269177483026 (mod 309237645312), clock 35, endpoint 112410713 + 129140163 z. -/
def route711 : Chain :=
  ⟨⟨269177483026, 309237645312⟩, 35, [], 35⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269177483026 309237645312 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 114263 (mod 131072): B = 269580922642 (mod 309237645312), clock 35, endpoint 1013212730 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨269580922642, 309237645312⟩, 35, [], 35⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269580922642 309237645312 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 114372 (mod 131072): B = 269838085906 (mod 309237645312), clock 35, endpoint 3042537815 + 3486784401 z. -/
def route713 : Chain :=
  ⟨⟨269838085906, 309237645312⟩, 35, [], 35⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269838085906 309237645312 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 114617 (mod 131072): B = 270416113426 (mod 309237645312), clock 35, endpoint 3049055318 + 3486784401 z. -/
def route714 : Chain :=
  ⟨⟨270416113426, 309237645312⟩, 35, [], 35⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270416113426 309237645312 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 114706 (mod 131072): B = 270626090770 (mod 309237645312), clock 35, endpoint 9154268696 + 10460353203 z. -/
def route715 : Chain :=
  ⟨⟨270626090770, 309237645312⟩, 35, [], 35⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270626090770 309237645312 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 114801 (mod 131072): B = 270850223890 (mod 309237645312), clock 35, endpoint 3053950094 + 3486784401 z. -/
def route716 : Chain :=
  ⟨⟨270850223890, 309237645312⟩, 35, [], 35⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270850223890 309237645312 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 115258 (mod 131072): B = 271928422162 (mod 309237645312), clock 35, endpoint 1022035745 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨271928422162, 309237645312⟩, 35, [], 35⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271928422162 309237645312 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 115535 (mod 131072): B = 272581947154 (mod 309237645312), clock 35, endpoint 341497334 + 387420489 z. -/
def route718 : Chain :=
  ⟨⟨272581947154, 309237645312⟩, 35, [], 35⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272581947154 309237645312 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 115692 (mod 131072): B = 272952356626 (mod 309237645312), clock 35, endpoint 341961392 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨272952356626, 309237645312⟩, 35, [], 35⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272952356626 309237645312 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 116169 (mod 131072): B = 274077740818 (mod 309237645312), clock 35, endpoint 1030113902 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨274077740818, 309237645312⟩, 35, [], 35⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274077740818 309237645312 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 116201 (mod 131072): B = 274153238290 (mod 309237645312), clock 35, endpoint 343465886 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨274153238290, 309237645312⟩, 35, [], 35⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274153238290 309237645312 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 116308 (mod 131072): B = 274405682962 (mod 309237645312), clock 35, endpoint 343782155 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨274405682962, 309237645312⟩, 35, [], 35⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274405682962 309237645312 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 116506 (mod 131072): B = 274872823570 (mod 309237645312), clock 35, endpoint 1033102199 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨274872823570, 309237645312⟩, 35, [], 35⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274872823570 309237645312 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 116534 (mod 131072): B = 274938883858 (mod 309237645312), clock 35, endpoint 344450162 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨274938883858, 309237645312⟩, 35, [], 35⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274938883858 309237645312 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 117024 (mod 131072): B = 276094938898 (mod 309237645312), clock 35, endpoint 345898496 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨276094938898, 309237645312⟩, 35, [], 35⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276094938898 309237645312 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 117494 (mod 131072): B = 277203808018 (mod 309237645312), clock 35, endpoint 3125589425 + 3486784401 z. -/
def route726 : Chain :=
  ⟨⟨277203808018, 309237645312⟩, 35, [], 35⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277203808018 309237645312 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 117502 (mod 131072): B = 277222682386 (mod 309237645312), clock 35, endpoint 347311361 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨277222682386, 309237645312⟩, 35, [], 35⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277222682386 309237645312 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 117636 (mod 131072): B = 277538828050 (mod 309237645312), clock 35, endpoint 3129366917 + 3486784401 z. -/
def route728 : Chain :=
  ⟨⟨277538828050, 309237645312⟩, 35, [], 35⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277538828050 309237645312 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 117750 (mod 131072): B = 277807787794 (mod 309237645312), clock 35, endpoint 1044133184 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨277807787794, 309237645312⟩, 35, [], 35⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277807787794 309237645312 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 118075 (mod 131072): B = 278574558994 (mod 309237645312), clock 35, endpoint 3141045218 + 3486784401 z. -/
def route730 : Chain :=
  ⟨⟨278574558994, 309237645312⟩, 35, [], 35⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278574558994 309237645312 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 118154 (mod 131072): B = 278760943378 (mod 309237645312), clock 35, endpoint 3143146781 + 3486784401 z. -/
def route731 : Chain :=
  ⟨⟨278760943378, 309237645312⟩, 35, [], 35⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278760943378 309237645312 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 118328 (mod 131072): B = 279171460882 (mod 309237645312), clock 35, endpoint 1049258513 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨279171460882, 309237645312⟩, 35, [], 35⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279171460882 309237645312 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 118438 (mod 131072): B = 279430983442 (mod 309237645312), clock 35, endpoint 9452105291 + 10460353203 z. -/
def route733 : Chain :=
  ⟨⟨279430983442, 309237645312⟩, 35, [], 35⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279430983442 309237645312 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 118513 (mod 131072): B = 279607930642 (mod 309237645312), clock 35, endpoint 350299658 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨279607930642, 309237645312⟩, 35, [], 35⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279607930642 309237645312 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 118609 (mod 131072): B = 279834423058 (mod 309237645312), clock 35, endpoint 9465752144 + 10460353203 z. -/
def route735 : Chain :=
  ⟨⟨279834423058, 309237645312⟩, 35, [], 35⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279834423058 309237645312 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 118801 (mod 131072): B = 280287407890 (mod 309237645312), clock 35, endpoint 28443224783 + 31381059609 z. -/
def route736 : Chain :=
  ⟨⟨280287407890, 309237645312⟩, 35, [], 35⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280287407890 309237645312 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 118906 (mod 131072): B = 280535133970 (mod 309237645312), clock 35, endpoint 1054383842 + 1162261467 z. -/
def route737 : Chain :=
  ⟨⟨280535133970, 309237645312⟩, 35, [], 35⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280535133970 309237645312 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 119022 (mod 131072): B = 280808812306 (mod 309237645312), clock 35, endpoint 351804152 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨280808812306, 309237645312⟩, 35, [], 35⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280808812306 309237645312 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 119201 (mod 131072): B = 281231126290 (mod 309237645312), clock 35, endpoint 9512997392 + 10460353203 z. -/
def route739 : Chain :=
  ⟨⟨281231126290, 309237645312⟩, 35, [], 35⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281231126290 309237645312 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 119239 (mod 131072): B = 281320779538 (mod 309237645312), clock 35, endpoint 1057336670 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨281320779538, 309237645312⟩, 35, [], 35⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281320779538 309237645312 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 119480 (mod 131072): B = 281889369874 (mod 309237645312), clock 35, endpoint 1059473702 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨281889369874, 309237645312⟩, 35, [], 35⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281889369874 309237645312 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 119748 (mod 131072): B = 282521661202 (mod 309237645312), clock 35, endpoint 1061850152 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨282521661202, 309237645312⟩, 35, [], 35⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282521661202 309237645312 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 119777 (mod 131072): B = 282590080786 (mod 309237645312), clock 35, endpoint 3186321914 + 3486784401 z. -/
def route743 : Chain :=
  ⟨⟨282590080786, 309237645312⟩, 35, [], 35⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282590080786 309237645312 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 120040 (mod 131072): B = 283210575634 (mod 309237645312), clock 35, endpoint 354813140 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨283210575634, 309237645312⟩, 35, [], 35⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283210575634 309237645312 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 120084 (mod 131072): B = 283314384658 (mod 309237645312), clock 35, endpoint 1064829584 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨283314384658, 309237645312⟩, 35, [], 35⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283314384658 309237645312 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 120177 (mod 131072): B = 283533799186 (mod 309237645312), clock 35, endpoint 9590888207 + 10460353203 z. -/
def route746 : Chain :=
  ⟨⟨283533799186, 309237645312⟩, 35, [], 35⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283533799186 309237645312 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 120254 (mod 131072): B = 283715464978 (mod 309237645312), clock 35, endpoint 355445678 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨283715464978, 309237645312⟩, 35, [], 35⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283715464978 309237645312 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 120480 (mod 131072): B = 284248665874 (mod 309237645312), clock 35, endpoint 356113685 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨284248665874, 309237645312⟩, 35, [], 35⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284248665874 309237645312 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 120751 (mod 131072): B = 284888035090 (mod 309237645312), clock 35, endpoint 1070744105 + 1162261467 z. -/
def route749 : Chain :=
  ⟨⟨284888035090, 309237645312⟩, 35, [], 35⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284888035090 309237645312 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 120762 (mod 131072): B = 284913987346 (mod 309237645312), clock 35, endpoint 1070841647 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨284913987346, 309237645312⟩, 35, [], 35⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284913987346 309237645312 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 121265 (mod 131072): B = 286100713234 (mod 309237645312), clock 35, endpoint 9677717309 + 10460353203 z. -/
def route751 : Chain :=
  ⟨⟨286100713234, 309237645312⟩, 35, [], 35⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286100713234 309237645312 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 121354 (mod 131072): B = 286310690578 (mod 309237645312), clock 35, endpoint 3228273353 + 3486784401 z. -/
def route752 : Chain :=
  ⟨⟨286310690578, 309237645312⟩, 35, [], 35⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286310690578 309237645312 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 121743 (mod 131072): B = 287228456722 (mod 309237645312), clock 35, endpoint 359846840 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨287228456722, 309237645312⟩, 35, [], 35⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287228456722 309237645312 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 121770 (mod 131072): B = 287292157714 (mod 309237645312), clock 35, endpoint 3239339807 + 3486784401 z. -/
def route754 : Chain :=
  ⟨⟨287292157714, 309237645312⟩, 35, [], 35⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287292157714 309237645312 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 121969 (mod 131072): B = 287761657618 (mod 309237645312), clock 35, endpoint 3244633616 + 3486784401 z. -/
def route755 : Chain :=
  ⟨⟨287761657618, 309237645312⟩, 35, [], 35⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287761657618 309237645312 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 122144 (mod 131072): B = 288174534418 (mod 309237645312), clock 35, endpoint 1083096326 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨288174534418, 309237645312⟩, 35, [], 35⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288174534418 309237645312 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 122490 (mod 131072): B = 288990850834 (mod 309237645312), clock 35, endpoint 362054810 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨288990850834, 309237645312⟩, 35, [], 35⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288990850834 309237645312 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 122577 (mod 131072): B = 289196109586 (mod 309237645312), clock 35, endpoint 9782422994 + 10460353203 z. -/
def route758 : Chain :=
  ⟨⟨289196109586, 309237645312⟩, 35, [], 35⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289196109586 309237645312 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 122598 (mod 131072): B = 289245654802 (mod 309237645312), clock 35, endpoint 3261366308 + 3486784401 z. -/
def route759 : Chain :=
  ⟨⟨289245654802, 309237645312⟩, 35, [], 35⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289245654802 309237645312 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 122726 (mod 131072): B = 289547644690 (mod 309237645312), clock 35, endpoint 1088257124 + 1162261467 z. -/
def route760 : Chain :=
  ⟨⟨289547644690, 309237645312⟩, 35, [], 35⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289547644690 309237645312 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 122910 (mod 131072): B = 289981755154 (mod 309237645312), clock 35, endpoint 88280986016 + 94143178827 z. -/
def route761 : Chain :=
  ⟨⟨289981755154, 309237645312⟩, 35, [], 35⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289981755154 309237645312 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 122971 (mod 131072): B = 290125672210 (mod 309237645312), clock 35, endpoint 1090429625 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨290125672210, 309237645312⟩, 35, [], 35⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290125672210 309237645312 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 123401 (mod 131072): B = 291140169490 (mod 309237645312), clock 35, endpoint 364747529 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨291140169490, 309237645312⟩, 35, [], 35⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291140169490 309237645312 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 123457 (mod 131072): B = 291272290066 (mod 309237645312), clock 35, endpoint 1094739158 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨291272290066, 309237645312⟩, 35, [], 35⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291272290066 309237645312 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 123496 (mod 131072): B = 291364302610 (mod 309237645312), clock 35, endpoint 365028329 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨291364302610, 309237645312⟩, 35, [], 35⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291364302610 309237645312 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 123535 (mod 131072): B = 291456315154 (mod 309237645312), clock 35, endpoint 121714535 + 129140163 z. -/
def route766 : Chain :=
  ⟨⟨291456315154, 309237645312⟩, 35, [], 35⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291456315154 309237645312 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 123633 (mod 131072): B = 291687526162 (mod 309237645312), clock 35, endpoint 1096299812 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨291687526162, 309237645312⟩, 35, [], 35⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291687526162 309237645312 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 123734 (mod 131072): B = 291925815058 (mod 309237645312), clock 35, endpoint 365731805 + 387420489 z. -/
def route768 : Chain :=
  ⟨⟨291925815058, 309237645312⟩, 35, [], 35⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291925815058 309237645312 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 123872 (mod 131072): B = 292251397906 (mod 309237645312), clock 35, endpoint 3295257329 + 3486784401 z. -/
def route769 : Chain :=
  ⟨⟨292251397906, 309237645312⟩, 35, [], 35⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292251397906 309237645312 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 124369 (mod 131072): B = 293423968018 (mod 309237645312), clock 35, endpoint 3308478545 + 3486784401 z. -/
def route770 : Chain :=
  ⟨⟨293423968018, 309237645312⟩, 35, [], 35⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293423968018 309237645312 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 124906 (mod 131072): B = 294690909970 (mod 309237645312), clock 35, endpoint 9968291543 + 10460353203 z. -/
def route771 : Chain :=
  ⟨⟨294690909970, 309237645312⟩, 35, [], 35⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294690909970 309237645312 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 125288 (mod 131072): B = 295592161042 (mod 309237645312), clock 35, endpoint 123441698 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨295592161042, 309237645312⟩, 35, [], 35⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295592161042 309237645312 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 125977 (mod 131072): B = 297217715986 (mod 309237645312), clock 35, endpoint 372361628 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨297217715986, 309237645312⟩, 35, [], 35⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297217715986 309237645312 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 126121 (mod 131072): B = 297557454610 (mod 309237645312), clock 35, endpoint 1118361782 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨297557454610, 309237645312⟩, 35, [], 35⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297557454610 309237645312 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 126458 (mod 131072): B = 298352537362 (mod 309237645312), clock 35, endpoint 1121350079 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨298352537362, 309237645312⟩, 35, [], 35⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298352537362 309237645312 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 126473 (mod 131072): B = 298387926802 (mod 309237645312), clock 35, endpoint 1121483090 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨298387926802, 309237645312⟩, 35, [], 35⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298387926802 309237645312 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 126486 (mod 131072): B = 298418597650 (mod 309237645312), clock 35, endpoint 373866122 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨298418597650, 309237645312⟩, 35, [], 35⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298418597650 309237645312 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 127153 (mod 131072): B = 299992248082 (mod 309237645312), clock 35, endpoint 3382538663 + 3486784401 z. -/
def route778 : Chain :=
  ⟨⟨299992248082, 309237645312⟩, 35, [], 35⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299992248082 309237645312 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 127377 (mod 131072): B = 300520730386 (mod 309237645312), clock 35, endpoint 91489433114 + 94143178827 z. -/
def route779 : Chain :=
  ⟨⟨300520730386, 309237645312⟩, 35, [], 35⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300520730386 309237645312 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 127610 (mod 131072): B = 301070446354 (mod 309237645312), clock 35, endpoint 1131565268 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨301070446354, 309237645312⟩, 35, [], 35⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301070446354 309237645312 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 127754 (mod 131072): B = 301410184978 (mod 309237645312), clock 35, endpoint 30586738475 + 31381059609 z. -/
def route781 : Chain :=
  ⟨⟨301410184978, 309237645312⟩, 35, [], 35⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301410184978 309237645312 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 127975 (mod 131072): B = 301931589394 (mod 309237645312), clock 35, endpoint 378267284 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨301931589394, 309237645312⟩, 35, [], 35⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301931589394 309237645312 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 128081 (mod 131072): B = 302181674770 (mod 309237645312), clock 35, endpoint 1135741790 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨302181674770, 309237645312⟩, 35, [], 35⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302181674770 309237645312 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 128716 (mod 131072): B = 303679827730 (mod 309237645312), clock 35, endpoint 1141372559 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨303679827730, 309237645312⟩, 35, [], 35⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303679827730 309237645312 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 128858 (mod 131072): B = 304014847762 (mod 309237645312), clock 35, endpoint 1142631722 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨304014847762, 309237645312⟩, 35, [], 35⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304014847762 309237645312 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 129350 (mod 131072): B = 305175621394 (mod 309237645312), clock 35, endpoint 3440983376 + 3486784401 z. -/
def route786 : Chain :=
  ⟨⟨305175621394, 309237645312⟩, 35, [], 35⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305175621394 309237645312 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 129954 (mod 131072): B = 306600636178 (mod 309237645312), clock 35, endpoint 384116780 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨306600636178, 309237645312⟩, 35, [], 35⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306600636178 309237645312 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 130104 (mod 131072): B = 306954530578 (mod 309237645312), clock 35, endpoint 3461041325 + 3486784401 z. -/
def route788 : Chain :=
  ⟨⟨306954530578, 309237645312⟩, 35, [], 35⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306954530578 309237645312 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 130528 (mod 131072): B = 307954872082 (mod 309237645312), clock 35, endpoint 128604467 + 129140163 z. -/
def route789 : Chain :=
  ⟨⟨307954872082, 309237645312⟩, 35, [], 35⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307954872082 309237645312 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 130594 (mod 131072): B = 308110585618 (mod 309237645312), clock 35, endpoint 3474076331 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨308110585618, 309237645312⟩, 35, [], 35⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308110585618 309237645312 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 130921 (mod 131072): B = 308882075410 (mod 309237645312), clock 35, endpoint 1160925068 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨308882075410, 309237645312⟩, 35, [], 35⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308882075410 309237645312 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 130944 (mod 131072): B = 308936339218 (mod 309237645312), clock 35, endpoint 129014336 + 129140163 z. -/
def route792 : Chain :=
  ⟨⟨308936339218, 309237645312⟩, 35, [], 35⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308936339218 309237645312 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 130972 (mod 131072): B = 309002399506 (mod 309237645312), clock 35, endpoint 387125768 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨309002399506, 309237645312⟩, 35, [], 35⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309002399506 309237645312 :=
  path (face J) hinv route793 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Depth17
