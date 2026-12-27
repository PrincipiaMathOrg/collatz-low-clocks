import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 18: 967 merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(UnifiedMergedRow1, UnifiedMergedRow1Depth13, UnifiedMergedRow1Depth14,
UnifiedMergedRow1Depth15, UnifiedMergedRow1Depth16, UnifiedMergedRow1Depth17); these are the
minimal equal-clock merged classes at depth 18:
n = 30, 241, 1058, 1359, 1811, 1838, 1963, 2030, 2186, 2281, 2904, 3014, 3299, 3375, 3857, 3943, 4015, 4055, 4663, 4743, 4875, 5586, 5702, 6099, 6942, 7039, 7167, 7219, 7406, 7571, 7919, 8047, 8241, 8850, 8856, 9199, 9464, 9758, 10087, 10687, 10790, 11846, 12176, 12248, 12461, 12702, 12983, 13266, 13471, 13715, 13950, 13966, 14037, 14303, 14577, 15175, 15410, 15416, 15754, 15999, 16039, 16647, 16696, 17319, 17391, 17562, 18071, 18199, 18462, 18578, 18581, 18675, 18821, 18983, 18994, 18999, 19930, 20031, 20062, 20447, 20618, 20715, 20825, 20977, 21039, 21509, 21558, 22383, 22878, 22941, 22981, 23237, 23309, 23537, 23807, 24187, 24343, 24423, 24578, 24997, 25107, 25406, 25471, 25778, 26353, 26363, 26679, 26949, 27408, 27599, 28313, 28901, 29175, 29254, 29816, 29847, 29871, 29896, 30072, 30338, 30743, 31343, 31667, 31941, 32103, 32146, 32338, 32382, 32564, 33011, 33075, 33182, 33407, 33607, 33683, 33922, 34159, 34323, 34648, 35735, 35894, 36999, 37255, 37714, 37873, 38146, 38207, 38227, 38355, 39039, 39054, 39507, 39529, 40423, 40627, 41030, 41098, 41208, 41342, 41348, 41669, 41728, 41823, 43006, 43010, 43046, 43175, 43213, 43230, 43590, 43635, 44015, 44274, 44345, 44677, 44821, 44951, 45614, 46062, 46127, 46307, 46590, 46856, 47699, 48170, 48330, 48360, 48391, 48615, 48889, 49454, 49478, 49861, 49972, 51023, 51046, 51347, 51551, 52062, 52288, 52622, 52691, 52862, 52954, 53013, 53115, 53839, 55469, 55604, 55779, 55909, 56105, 56276, 56755, 57382, 57486, 57583, 57663, 57687, 57815, 58071, 58206, 58341, 58799, 58806, 59135, 59438, 60179, 60675, 60763, 60785, 60869, 60895, 61550, 61651, 61761, 62341, 62422, 62515, 62567, 62677, 62696, 63294, 63490, 64152, 64158, 64173, 64467, 64559, 64766, 65279, 65438, 66312, 66342, 66612, 67102, 67736, 68150, 68191, 68479, 68566, 68568, 68906, 68955, 69029, 69103, 69158, 69362, 69983, 70612, 70712, 71278, 71335, 71631, 72074, 72542, 73320, 73354, 73519, 74296, 74323, 74616, 75187, 75718, 75922, 76370, 76435, 76518, 76615, 77263, 77691, 77966, 78243, 79637, 79762, 80222, 80773, 81063, 81080, 81726, 81799, 82349, 82605, 82687, 82734, 82930, 83572, 84081, 84421, 84423, 85039, 85118, 85198, 85374, 85811, 86132, 86326, 87063, 87781, 87794, 87891, 88195, 88343, 88542, 88709, 88807, 88911, 89027, 89107, 89395, 89746, 90359, 90463, 90797, 91294, 91619, 91858, 92202, 92472, 92599, 93016, 93563, 94023, 94223, 94466, 94538, 94867, 95471, 95579, 95667, 95746, 96215, 96503, 96510, 96734, 97008, 97023, 97695, 98143, 98409, 98762, 98931, 99142, 99159, 99411, 99576, 99655, 99735, 100468, 101039, 101586, 101816, 101957, 101958, 102288, 102515, 102551, 103590, 103662, 103827, 104566, 105200, 105384, 105495, 105592, 105782, 106435, 106759, 107343, 108274, 108659, 108942, 109014, 109159, 109231, 109417, 109783, 110222, 110686, 110996, 112055, 112167, 112775, 113042, 113903, 114021, 114455, 114655, 115347, 115506, 115630, 115671, 116159, 116930, 117295, 117551, 117973, 118055, 118104, 118570, 118615, 119323, 119454, 119750, 119779, 120133, 120389, 120793, 121262, 123781, 123864, 123999, 124216, 124664, 124734, 125287, 125382, 125779, 125975, 126202, 126730, 126886, 127370, 127448, 127923, 128277, 128581, 128616, 128622, 129151, 129182, 129253, 129279, 129918, 129955, 130431, 130495, 130954, 131175, 131347, 131406, 131429, 131672, 131735, 131824, 131847, 132165, 132200, 132542, 132675, 133970, 134111, 134499, 134829, 135399, 135630, 135655, 135816, 136536, 136926, 137030, 137231, 137336, 137879, 137966, 138099, 138232, 138344, 138407, 138623, 138859, 139129, 139227, 139250, 139539, 139694, 139881, 140053, 140530, 141119, 141177, 142142, 142190, 142342, 142415, 142446, 142691, 143096, 143189, 143193, 143615, 143843, 144211, 144519, 145415, 145716, 145814, 145938, 146106, 146821, 147284, 147371, 147603, 147774, 147859, 147951, 148079, 148709, 149130, 149423, 149525, 149762, 150279, 150351, 151079, 151570, 151928, 151975, 152215, 152231, 152423, 152435, 152549, 152575, 153346, 153439, 153779, 154136, 154878, 155082, 155391, 155462, 155568, 155861, 155973, 155995, 156058, 156911, 156913, 156967, 157016, 157278, 157563, 157669, 158072, 158084, 158136, 158231, 158487, 158930, 159111, 159131, 159337, 159493, 159895, 160130, 160286, 160894, 161027, 161242, 161714, 162095, 162774, 163576, 163598, 163697, 164119, 164199, 164229, 164238, 164278, 164719, 165247, 165255, 165555, 165938, 166174, 166257, 166383, 166489, 166713, 166964, 167257, 167685, 167759, 167784, 167822, 168274, 169315, 169399, 169443, 169445, 170002, 170033, 170087, 170413, 170759, 170967, 170986, 171522, 172005, 172498, 172754, 173015, 173391, 173406, 174319, 174775, 174857, 175347, 175959, 176183, 176735, 177655, 177837, 177893, 178040, 178259, 178387, 178497, 178614, 178815, 179139, 179294, 179303, 179413, 179438, 179731, 179951, 179966, 180209, 180293, 180319, 180593, 180866, 180874, 181189, 181957, 182120, 182230, 182584, 182743, 183078, 183388, 183518, 183573, 183616, 183774, 183799, 184133, 184238, 184691, 185223, 185350, 185390, 185998, 186526, 186615, 186713, 187219, 187992, 188521, 189238, 189272, 189767, 189895, 190335, 190359, 190534, 190571, 190890, 191667, 191950, 192240, 192241, 192403, 192436, 192533, 192638, 192973, 193059, 193071, 193534, 193906, 193944, 194309, 194546, 194552, 195027, 195380, 195704, 195832, 195863, 196015, 196271, 196415, 196691, 197021, 197029, 197553, 197952, 198130, 198135, 198267, 198385, 198398, 198470, 198491, 198510, 198853, 199198, 199631, 199718, 199999, 200047, 200094, 200350, 200542, 200804, 201108, 201317, 201735, 201903, 202050, 202867, 202887, 203015, 203266, 203479, 203699, 204005, 204133, 204231, 204627, 205032, 205086, 205098, 205543, 206143, 206191, 206554, 206989, 207045, 207230, 207672, 208197, 208295, 208648, 209062, 209079, 209391, 209721, 209746, 209769, 210259, 210378, 211182, 212318, 212526, 212838, 212948, 213043, 213374, 213432, 213962, 214055, 214376, 214437, 214546, 214633, 214680, 214792, 215181, 215698, 215793, 215878, 216306, 216386, 216506, 216703, 216709, 216942, 217016, 217039, 217742, 218031, 218206, 218878, 219727, 220333, 220746, 220792, 220906, 220967, 221168, 221240, 221302, 221510, 221620, 222243, 222258, 222323, 222771, 222787, 223171, 223379, 223398, 223481, 223599, 223783, 224739, 224815, 225749, 225871, 226104, 226193, 226323, 226579, 226727, 227422, 227975, 228795, 228803, 228818, 229023, 229719, 229731, 229829, 230129, 230208, 230355, 230391, 230647, 231479, 232211, 232487, 232552, 233205, 233268, 233342, 233647, 233669, 233797, 234087, 234117, 235046, 235135, 235241, 235443, 235583, 235674, 236244, 236499, 236903, 236933, 236951, 237186, 237422, 237886, 237935, 238014, 238501, 239224, 239242, 239407, 239411, 239431, 239699, 240686, 240858, 241190, 241203, 241490, 242804, 242834, 243279, 243288, 243298, 243359, 244534, 244768, 245013, 245102, 245551, 245637, 245673, 246362, 246407, 246584, 246872, 247207, 247246, 247250, 247750, 248050, 248118, 248165, 248184, 248339, 248642, 249011, 249848, 249854, 249919, 250071, 250414, 250792, 250830, 251006, 251134, 251700, 251734, 252008, 252350, 252407, 253079, 253432, 253656, 253662, 253675, 253797, 253907, 254231, 254262, 254725, 255055, 255123, 255240, 255367, 256414, 256943, 257031, 257255, 257614, 257615, 258181, 258598, 258659, 258967, 259704, 260615, 260663, 260677, 261290, 261463, 261634, 261683 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 25, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 967/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 30 (mod 262144): B = 34642 (mod 301989888), clock 25, endpoint 14816 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨34642, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34642 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 241 (mod 262144): B = 277714 (mod 301989888), clock 25, endpoint 13196 + 14348907 z. -/
def route1 : Chain :=
  ⟨⟨277714, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277714 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1058 (mod 262144): B = 1218898 (mod 301989888), clock 25, endpoint 173747 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨1218898, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218898 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1359 (mod 262144): B = 1565650 (mod 301989888), clock 25, endpoint 223175 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨1565650, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1565650 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1811 (mod 262144): B = 2086354 (mod 301989888), clock 25, endpoint 297398 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨2086354, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086354 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1838 (mod 262144): B = 2117458 (mod 301989888), clock 25, endpoint 905492 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨2117458, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117458 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1963 (mod 262144): B = 2261458 (mod 301989888), clock 25, endpoint 107453 + 14348907 z. -/
def route6 : Chain :=
  ⟨⟨2261458, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2261458 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2030 (mod 262144): B = 2338642 (mod 301989888), clock 25, endpoint 333359 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨2338642, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338642 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2186 (mod 262144): B = 2518354 (mod 301989888), clock 25, endpoint 358976 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨2518354, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2518354 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2281 (mod 262144): B = 2627794 (mod 301989888), clock 25, endpoint 124859 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨2627794, 301989888⟩, 25, [], 25⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2627794 301989888 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2904 (mod 262144): B = 3345490 (mod 301989888), clock 25, endpoint 158960 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨3345490, 301989888⟩, 25, [], 25⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3345490 301989888 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3014 (mod 262144): B = 3472210 (mod 301989888), clock 25, endpoint 164981 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨3472210, 301989888⟩, 25, [], 25⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3472210 301989888 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3299 (mod 262144): B = 3800530 (mod 301989888), clock 25, endpoint 60194 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨3800530, 301989888⟩, 25, [], 25⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3800530 301989888 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3375 (mod 262144): B = 3888082 (mod 301989888), clock 25, endpoint 4988000 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨3888082, 301989888⟩, 25, [], 25⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888082 301989888 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3857 (mod 262144): B = 4443346 (mod 301989888), clock 25, endpoint 211124 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨4443346, 301989888⟩, 25, [], 25⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4443346 301989888 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3943 (mod 262144): B = 4542418 (mod 301989888), clock 25, endpoint 1942481 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨4542418, 301989888⟩, 25, [], 25⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4542418 301989888 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4015 (mod 262144): B = 4625362 (mod 301989888), clock 25, endpoint 219773 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨4625362, 301989888⟩, 25, [], 25⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625362 301989888 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4055 (mod 262144): B = 4671442 (mod 301989888), clock 25, endpoint 665885 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨4671442, 301989888⟩, 25, [], 25⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4671442 301989888 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4663 (mod 262144): B = 5371858 (mod 301989888), clock 25, endpoint 255242 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨5371858, 301989888⟩, 25, [], 25⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5371858 301989888 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4743 (mod 262144): B = 5464018 (mod 301989888), clock 25, endpoint 778862 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨5464018, 301989888⟩, 25, [], 25⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464018 301989888 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4875 (mod 262144): B = 5616082 (mod 301989888), clock 25, endpoint 88949 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨5616082, 301989888⟩, 25, [], 25⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5616082 301989888 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5586 (mod 262144): B = 6435154 (mod 301989888), clock 25, endpoint 917291 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨6435154, 301989888⟩, 25, [], 25⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6435154 301989888 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5702 (mod 262144): B = 6568786 (mod 301989888), clock 25, endpoint 2809019 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨6568786, 301989888⟩, 25, [], 25⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6568786 301989888 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6099 (mod 262144): B = 7026130 (mod 301989888), clock 25, endpoint 1001531 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨7026130, 301989888⟩, 25, [], 25⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7026130 301989888 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6942 (mod 262144): B = 7997266 (mod 301989888), clock 25, endpoint 1139960 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨7997266, 301989888⟩, 25, [], 25⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7997266 301989888 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7039 (mod 262144): B = 8109010 (mod 301989888), clock 25, endpoint 1155890 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨8109010, 301989888⟩, 25, [], 25⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8109010 301989888 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7167 (mod 262144): B = 8256466 (mod 301989888), clock 25, endpoint 392303 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨8256466, 301989888⟩, 25, [], 25⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256466 301989888 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7219 (mod 262144): B = 8316370 (mod 301989888), clock 25, endpoint 1185446 + 43046721 z. -/
def route27 : Chain :=
  ⟨⟨8316370, 301989888⟩, 25, [], 25⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8316370 301989888 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7406 (mod 262144): B = 8531794 (mod 301989888), clock 25, endpoint 1216154 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨8531794, 301989888⟩, 25, [], 25⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8531794 301989888 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7571 (mod 262144): B = 8721874 (mod 301989888), clock 25, endpoint 3729746 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨8721874, 301989888⟩, 25, [], 25⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8721874 301989888 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7919 (mod 262144): B = 9122770 (mod 301989888), clock 25, endpoint 1300394 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨9122770, 301989888⟩, 25, [], 25⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9122770 301989888 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 8047 (mod 262144): B = 9270226 (mod 301989888), clock 25, endpoint 440471 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨9270226, 301989888⟩, 25, [], 25⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9270226 301989888 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 8241 (mod 262144): B = 9493714 (mod 301989888), clock 25, endpoint 1353269 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨9493714, 301989888⟩, 25, [], 25⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9493714 301989888 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8850 (mod 262144): B = 10195282 (mod 301989888), clock 25, endpoint 4359818 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨10195282, 301989888⟩, 25, [], 25⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10195282 301989888 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8856 (mod 262144): B = 10202194 (mod 301989888), clock 25, endpoint 1454258 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨10202194, 301989888⟩, 25, [], 25⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10202194 301989888 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 9199 (mod 262144): B = 10597330 (mod 301989888), clock 25, endpoint 167843 + 4782969 z. -/
def route35 : Chain :=
  ⟨⟨10597330, 301989888⟩, 25, [], 25⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10597330 301989888 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 9464 (mod 262144): B = 10902610 (mod 301989888), clock 25, endpoint 518033 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨10902610, 301989888⟩, 25, [], 25⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10902610 301989888 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9758 (mod 262144): B = 11241298 (mod 301989888), clock 25, endpoint 4807127 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨11241298, 301989888⟩, 25, [], 25⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11241298 301989888 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 10087 (mod 262144): B = 11620306 (mod 301989888), clock 25, endpoint 552134 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨11620306, 301989888⟩, 25, [], 25⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11620306 301989888 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 10687 (mod 262144): B = 12311506 (mod 301989888), clock 25, endpoint 1754927 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨12311506, 301989888⟩, 25, [], 25⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12311506 301989888 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 10790 (mod 262144): B = 12430162 (mod 301989888), clock 25, endpoint 1771841 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨12430162, 301989888⟩, 25, [], 25⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12430162 301989888 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 11846 (mod 262144): B = 13646674 (mod 301989888), clock 25, endpoint 648416 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨13646674, 301989888⟩, 25, [], 25⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13646674 301989888 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 12176 (mod 262144): B = 14026834 (mod 301989888), clock 25, endpoint 666479 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨14026834, 301989888⟩, 25, [], 25⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14026834 301989888 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 12248 (mod 262144): B = 14109778 (mod 301989888), clock 25, endpoint 2011259 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨14109778, 301989888⟩, 25, [], 25⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14109778 301989888 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 12461 (mod 262144): B = 14355154 (mod 301989888), clock 25, endpoint 227360 + 4782969 z. -/
def route44 : Chain :=
  ⟨⟨14355154, 301989888⟩, 25, [], 25⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14355154 301989888 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 12702 (mod 262144): B = 14632786 (mod 301989888), clock 25, endpoint 6257432 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨14632786, 301989888⟩, 25, [], 25⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14632786 301989888 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 12983 (mod 262144): B = 14956498 (mod 301989888), clock 25, endpoint 6395861 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨14956498, 301989888⟩, 25, [], 25⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14956498 301989888 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 13266 (mod 262144): B = 15282514 (mod 301989888), clock 25, endpoint 2178425 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨15282514, 301989888⟩, 25, [], 25⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15282514 301989888 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 13471 (mod 262144): B = 15518674 (mod 301989888), clock 25, endpoint 737363 + 14348907 z. -/
def route48 : Chain :=
  ⟨⟨15518674, 301989888⟩, 25, [], 25⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15518674 301989888 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 13715 (mod 262144): B = 15799762 (mod 301989888), clock 25, endpoint 750719 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨15799762, 301989888⟩, 25, [], 25⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15799762 301989888 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 13950 (mod 262144): B = 16070482 (mod 301989888), clock 25, endpoint 2290745 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨16070482, 301989888⟩, 25, [], 25⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16070482 301989888 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 13966 (mod 262144): B = 16088914 (mod 301989888), clock 25, endpoint 2293373 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨16088914, 301989888⟩, 25, [], 25⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16088914 301989888 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 14037 (mod 262144): B = 16170706 (mod 301989888), clock 25, endpoint 256115 + 4782969 z. -/
def route52 : Chain :=
  ⟨⟨16170706, 301989888⟩, 25, [], 25⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16170706 301989888 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 14303 (mod 262144): B = 16477138 (mod 301989888), clock 25, endpoint 2348711 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨16477138, 301989888⟩, 25, [], 25⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16477138 301989888 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 14577 (mod 262144): B = 16792786 (mod 301989888), clock 25, endpoint 2393705 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨16792786, 301989888⟩, 25, [], 25⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16792786 301989888 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 15175 (mod 262144): B = 17481682 (mod 301989888), clock 25, endpoint 2491904 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨17481682, 301989888⟩, 25, [], 25⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17481682 301989888 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 15410 (mod 262144): B = 17752402 (mod 301989888), clock 25, endpoint 7591475 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨17752402, 301989888⟩, 25, [], 25⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17752402 301989888 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 15416 (mod 262144): B = 17759314 (mod 301989888), clock 25, endpoint 2531477 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨17759314, 301989888⟩, 25, [], 25⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17759314 301989888 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 15754 (mod 262144): B = 18148690 (mod 301989888), clock 25, endpoint 2586980 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨18148690, 301989888⟩, 25, [], 25⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18148690 301989888 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 15999 (mod 262144): B = 18430930 (mod 301989888), clock 25, endpoint 875738 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨18430930, 301989888⟩, 25, [], 25⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18430930 301989888 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 16039 (mod 262144): B = 18477010 (mod 301989888), clock 25, endpoint 2633780 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨18477010, 301989888⟩, 25, [], 25⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18477010 301989888 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 16647 (mod 262144): B = 19177426 (mod 301989888), clock 25, endpoint 911207 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨19177426, 301989888⟩, 25, [], 25⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19177426 301989888 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 16696 (mod 262144): B = 19233874 (mod 301989888), clock 25, endpoint 913889 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨19233874, 301989888⟩, 25, [], 25⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19233874 301989888 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 17319 (mod 262144): B = 19951570 (mod 301989888), clock 25, endpoint 947990 + 14348907 z. -/
def route63 : Chain :=
  ⟨⟨19951570, 301989888⟩, 25, [], 25⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19951570 301989888 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 17391 (mod 262144): B = 20034514 (mod 301989888), clock 25, endpoint 951932 + 14348907 z. -/
def route64 : Chain :=
  ⟨⟨20034514, 301989888⟩, 25, [], 25⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20034514 301989888 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 17562 (mod 262144): B = 20231506 (mod 301989888), clock 25, endpoint 2883872 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨20231506, 301989888⟩, 25, [], 25⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20231506 301989888 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 18071 (mod 262144): B = 20817874 (mod 301989888), clock 25, endpoint 26707097 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨20817874, 301989888⟩, 25, [], 25⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20817874 301989888 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 18199 (mod 262144): B = 20965330 (mod 301989888), clock 25, endpoint 8965424 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨20965330, 301989888⟩, 25, [], 25⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20965330 301989888 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 18462 (mod 262144): B = 21268306 (mod 301989888), clock 25, endpoint 27284951 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨21268306, 301989888⟩, 25, [], 25⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21268306 301989888 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 18578 (mod 262144): B = 21401938 (mod 301989888), clock 25, endpoint 9152129 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨21401938, 301989888⟩, 25, [], 25⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21401938 301989888 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 18581 (mod 262144): B = 21405394 (mod 301989888), clock 25, endpoint 339023 + 4782969 z. -/
def route70 : Chain :=
  ⟨⟨21405394, 301989888⟩, 25, [], 25⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21405394 301989888 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 18675 (mod 262144): B = 21513682 (mod 301989888), clock 25, endpoint 1022213 + 14348907 z. -/
def route71 : Chain :=
  ⟨⟨21513682, 301989888⟩, 25, [], 25⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21513682 301989888 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 18821 (mod 262144): B = 21681874 (mod 301989888), clock 25, endpoint 1030205 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨21681874, 301989888⟩, 25, [], 25⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21681874 301989888 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 18983 (mod 262144): B = 21868498 (mod 301989888), clock 25, endpoint 3117215 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨21868498, 301989888⟩, 25, [], 25⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21868498 301989888 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 18994 (mod 262144): B = 21881170 (mod 301989888), clock 25, endpoint 3119021 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨21881170, 301989888⟩, 25, [], 25⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21881170 301989888 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 18999 (mod 262144): B = 21886930 (mod 301989888), clock 25, endpoint 3119843 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨21886930, 301989888⟩, 25, [], 25⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21886930 301989888 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 19930 (mod 262144): B = 22959442 (mod 301989888), clock 25, endpoint 9818165 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨22959442, 301989888⟩, 25, [], 25⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22959442 301989888 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 20031 (mod 262144): B = 23075794 (mod 301989888), clock 25, endpoint 1096436 + 14348907 z. -/
def route77 : Chain :=
  ⟨⟨23075794, 301989888⟩, 25, [], 25⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23075794 301989888 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 20062 (mod 262144): B = 23111506 (mod 301989888), clock 25, endpoint 3294398 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨23111506, 301989888⟩, 25, [], 25⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23111506 301989888 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 20447 (mod 262144): B = 23555026 (mod 301989888), clock 25, endpoint 10072856 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨23555026, 301989888⟩, 25, [], 25⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23555026 301989888 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 20618 (mod 262144): B = 23752018 (mod 301989888), clock 25, endpoint 10157096 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨23752018, 301989888⟩, 25, [], 25⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23752018 301989888 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 20715 (mod 262144): B = 23863762 (mod 301989888), clock 25, endpoint 1133876 + 14348907 z. -/
def route81 : Chain :=
  ⟨⟨23863762, 301989888⟩, 25, [], 25⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23863762 301989888 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 20825 (mod 262144): B = 23990482 (mod 301989888), clock 25, endpoint 1139897 + 14348907 z. -/
def route82 : Chain :=
  ⟨⟨23990482, 301989888⟩, 25, [], 25⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23990482 301989888 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 20977 (mod 262144): B = 24165586 (mod 301989888), clock 25, endpoint 3444650 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨24165586, 301989888⟩, 25, [], 25⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24165586 301989888 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 21039 (mod 262144): B = 24237010 (mod 301989888), clock 25, endpoint 3454832 + 43046721 z. -/
def route84 : Chain :=
  ⟨⟨24237010, 301989888⟩, 25, [], 25⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24237010 301989888 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 21509 (mod 262144): B = 24778450 (mod 301989888), clock 25, endpoint 1177337 + 14348907 z. -/
def route85 : Chain :=
  ⟨⟨24778450, 301989888⟩, 25, [], 25⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24778450 301989888 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 21558 (mod 262144): B = 24834898 (mod 301989888), clock 25, endpoint 1180019 + 14348907 z. -/
def route86 : Chain :=
  ⟨⟨24834898, 301989888⟩, 25, [], 25⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24834898 301989888 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 22383 (mod 262144): B = 25785298 (mod 301989888), clock 25, endpoint 3675530 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨25785298, 301989888⟩, 25, [], 25⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25785298 301989888 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 22878 (mod 262144): B = 26355538 (mod 301989888), clock 25, endpoint 11270441 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨26355538, 301989888⟩, 25, [], 25⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26355538 301989888 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 22941 (mod 262144): B = 26428114 (mod 301989888), clock 25, endpoint 418574 + 4782969 z. -/
def route89 : Chain :=
  ⟨⟨26428114, 301989888⟩, 25, [], 25⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26428114 301989888 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 22981 (mod 262144): B = 26474194 (mod 301989888), clock 25, endpoint 3773729 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨26474194, 301989888⟩, 25, [], 25⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26474194 301989888 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 23237 (mod 262144): B = 26769106 (mod 301989888), clock 25, endpoint 3815768 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨26769106, 301989888⟩, 25, [], 25⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26769106 301989888 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 23309 (mod 262144): B = 26852050 (mod 301989888), clock 25, endpoint 425288 + 4782969 z. -/
def route92 : Chain :=
  ⟨⟨26852050, 301989888⟩, 25, [], 25⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26852050 301989888 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 23537 (mod 262144): B = 27114706 (mod 301989888), clock 25, endpoint 1288343 + 14348907 z. -/
def route93 : Chain :=
  ⟨⟨27114706, 301989888⟩, 25, [], 25⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27114706 301989888 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 23807 (mod 262144): B = 27425746 (mod 301989888), clock 25, endpoint 3909365 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨27425746, 301989888⟩, 25, [], 25⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27425746 301989888 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 24187 (mod 262144): B = 27863506 (mod 301989888), clock 25, endpoint 441308 + 4782969 z. -/
def route95 : Chain :=
  ⟨⟨27863506, 301989888⟩, 25, [], 25⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27863506 301989888 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 24343 (mod 262144): B = 28043218 (mod 301989888), clock 25, endpoint 1332461 + 14348907 z. -/
def route96 : Chain :=
  ⟨⟨28043218, 301989888⟩, 25, [], 25⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28043218 301989888 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 24423 (mod 262144): B = 28135378 (mod 301989888), clock 25, endpoint 4010519 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨28135378, 301989888⟩, 25, [], 25⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28135378 301989888 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 24578 (mod 262144): B = 28313938 (mod 301989888), clock 25, endpoint 4035971 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨28313938, 301989888⟩, 25, [], 25⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28313938 301989888 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 24997 (mod 262144): B = 28796626 (mod 301989888), clock 25, endpoint 4104776 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨28796626, 301989888⟩, 25, [], 25⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28796626 301989888 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 25107 (mod 262144): B = 28923346 (mod 301989888), clock 25, endpoint 4122839 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨28923346, 301989888⟩, 25, [], 25⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28923346 301989888 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 25406 (mod 262144): B = 29267794 (mod 301989888), clock 25, endpoint 1390646 + 14348907 z. -/
def route101 : Chain :=
  ⟨⟨29267794, 301989888⟩, 25, [], 25⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29267794 301989888 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 25471 (mod 262144): B = 29342674 (mod 301989888), clock 25, endpoint 464735 + 4782969 z. -/
def route102 : Chain :=
  ⟨⟨29342674, 301989888⟩, 25, [], 25⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29342674 301989888 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 25778 (mod 262144): B = 29696338 (mod 301989888), clock 25, endpoint 4233023 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨29696338, 301989888⟩, 25, [], 25⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29696338 301989888 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 26353 (mod 262144): B = 30358738 (mod 301989888), clock 25, endpoint 4327445 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨30358738, 301989888⟩, 25, [], 25⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30358738 301989888 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 26363 (mod 262144): B = 30370258 (mod 301989888), clock 25, endpoint 160337 + 1594323 z. -/
def route105 : Chain :=
  ⟨⟨30370258, 301989888⟩, 25, [], 25⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30370258 301989888 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 26679 (mod 262144): B = 30734290 (mod 301989888), clock 25, endpoint 4380977 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨30734290, 301989888⟩, 25, [], 25⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30734290 301989888 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 26949 (mod 262144): B = 31045330 (mod 301989888), clock 25, endpoint 163901 + 1594323 z. -/
def route107 : Chain :=
  ⟨⟨31045330, 301989888⟩, 25, [], 25⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31045330 301989888 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 27408 (mod 262144): B = 31574098 (mod 301989888), clock 25, endpoint 4500686 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨31574098, 301989888⟩, 25, [], 25⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31574098 301989888 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 27599 (mod 262144): B = 31794130 (mod 301989888), clock 25, endpoint 4532051 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨31794130, 301989888⟩, 25, [], 25⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31794130 301989888 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 28313 (mod 262144): B = 32616658 (mod 301989888), clock 25, endpoint 1549766 + 14348907 z. -/
def route110 : Chain :=
  ⟨⟨32616658, 301989888⟩, 25, [], 25⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32616658 301989888 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 28901 (mod 262144): B = 33294034 (mod 301989888), clock 25, endpoint 4745852 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨33294034, 301989888⟩, 25, [], 25⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33294034 301989888 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 29175 (mod 262144): B = 33609682 (mod 301989888), clock 25, endpoint 4790846 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨33609682, 301989888⟩, 25, [], 25⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33609682 301989888 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 29254 (mod 262144): B = 33700690 (mod 301989888), clock 25, endpoint 1601273 + 14348907 z. -/
def route113 : Chain :=
  ⟨⟨33700690, 301989888⟩, 25, [], 25⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33700690 301989888 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 29816 (mod 262144): B = 34348114 (mod 301989888), clock 25, endpoint 1632035 + 14348907 z. -/
def route114 : Chain :=
  ⟨⟨34348114, 301989888⟩, 25, [], 25⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34348114 301989888 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 29847 (mod 262144): B = 34383826 (mod 301989888), clock 25, endpoint 4901195 + 43046721 z. -/
def route115 : Chain :=
  ⟨⟨34383826, 301989888⟩, 25, [], 25⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34383826 301989888 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 29871 (mod 262144): B = 34411474 (mod 301989888), clock 25, endpoint 4905137 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨34411474, 301989888⟩, 25, [], 25⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34411474 301989888 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 29896 (mod 262144): B = 34440274 (mod 301989888), clock 25, endpoint 4909241 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨34440274, 301989888⟩, 25, [], 25⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34440274 301989888 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 30072 (mod 262144): B = 34643026 (mod 301989888), clock 25, endpoint 1646048 + 14348907 z. -/
def route118 : Chain :=
  ⟨⟨34643026, 301989888⟩, 25, [], 25⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34643026 301989888 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 30338 (mod 262144): B = 34949458 (mod 301989888), clock 25, endpoint 14945465 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨34949458, 301989888⟩, 25, [], 25⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34949458 301989888 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 30743 (mod 262144): B = 35416018 (mod 301989888), clock 25, endpoint 5048327 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨35416018, 301989888⟩, 25, [], 25⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35416018 301989888 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 31343 (mod 262144): B = 36107218 (mod 301989888), clock 25, endpoint 1715618 + 14348907 z. -/
def route121 : Chain :=
  ⟨⟨36107218, 301989888⟩, 25, [], 25⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36107218 301989888 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 31667 (mod 262144): B = 36480466 (mod 301989888), clock 25, endpoint 5200058 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨36480466, 301989888⟩, 25, [], 25⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36480466 301989888 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 31941 (mod 262144): B = 36796114 (mod 301989888), clock 25, endpoint 1748351 + 14348907 z. -/
def route123 : Chain :=
  ⟨⟨36796114, 301989888⟩, 25, [], 25⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36796114 301989888 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 32103 (mod 262144): B = 36982738 (mod 301989888), clock 25, endpoint 5271653 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨36982738, 301989888⟩, 25, [], 25⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36982738 301989888 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 32146 (mod 262144): B = 37032274 (mod 301989888), clock 25, endpoint 15836141 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨37032274, 301989888⟩, 25, [], 25⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37032274 301989888 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 32338 (mod 262144): B = 37253458 (mod 301989888), clock 25, endpoint 5310242 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨37253458, 301989888⟩, 25, [], 25⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37253458 301989888 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 32382 (mod 262144): B = 37304146 (mod 301989888), clock 25, endpoint 15952403 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨37304146, 301989888⟩, 25, [], 25⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37304146 301989888 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 32564 (mod 262144): B = 37513810 (mod 301989888), clock 25, endpoint 1782452 + 14348907 z. -/
def route128 : Chain :=
  ⟨⟨37513810, 301989888⟩, 25, [], 25⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37513810 301989888 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 33011 (mod 262144): B = 38028754 (mod 301989888), clock 25, endpoint 5420756 + 43046721 z. -/
def route129 : Chain :=
  ⟨⟨38028754, 301989888⟩, 25, [], 25⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38028754 301989888 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 33075 (mod 262144): B = 38102482 (mod 301989888), clock 25, endpoint 5431265 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨38102482, 301989888⟩, 25, [], 25⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38102482 301989888 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 33182 (mod 262144): B = 38225746 (mod 301989888), clock 25, endpoint 5448836 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨38225746, 301989888⟩, 25, [], 25⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38225746 301989888 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 33407 (mod 262144): B = 38484946 (mod 301989888), clock 25, endpoint 1828595 + 14348907 z. -/
def route132 : Chain :=
  ⟨⟨38484946, 301989888⟩, 25, [], 25⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38484946 301989888 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 33607 (mod 262144): B = 38715346 (mod 301989888), clock 25, endpoint 613181 + 4782969 z. -/
def route133 : Chain :=
  ⟨⟨38715346, 301989888⟩, 25, [], 25⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38715346 301989888 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 33683 (mod 262144): B = 38802898 (mod 301989888), clock 25, endpoint 49779947 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨38802898, 301989888⟩, 25, [], 25⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38802898 301989888 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 33922 (mod 262144): B = 39078226 (mod 301989888), clock 25, endpoint 5570351 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨39078226, 301989888⟩, 25, [], 25⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39078226 301989888 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 34159 (mod 262144): B = 39351250 (mod 301989888), clock 25, endpoint 5609270 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨39351250, 301989888⟩, 25, [], 25⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39351250 301989888 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 34323 (mod 262144): B = 39540178 (mod 301989888), clock 25, endpoint 1878734 + 14348907 z. -/
def route137 : Chain :=
  ⟨⟨39540178, 301989888⟩, 25, [], 25⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39540178 301989888 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 34648 (mod 262144): B = 39914578 (mod 301989888), clock 25, endpoint 5689568 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨39914578, 301989888⟩, 25, [], 25⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39914578 301989888 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 35735 (mod 262144): B = 41166802 (mod 301989888), clock 25, endpoint 5868065 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨41166802, 301989888⟩, 25, [], 25⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41166802 301989888 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 35894 (mod 262144): B = 41349970 (mod 301989888), clock 25, endpoint 5894174 + 43046721 z. -/
def route140 : Chain :=
  ⟨⟨41349970, 301989888⟩, 25, [], 25⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41349970 301989888 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 36999 (mod 262144): B = 42622930 (mod 301989888), clock 25, endpoint 2025209 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨42622930, 301989888⟩, 25, [], 25⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42622930 301989888 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 37255 (mod 262144): B = 42917842 (mod 301989888), clock 25, endpoint 2039222 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨42917842, 301989888⟩, 25, [], 25⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42917842 301989888 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 37714 (mod 262144): B = 43446610 (mod 301989888), clock 25, endpoint 6193037 + 43046721 z. -/
def route143 : Chain :=
  ⟨⟨43446610, 301989888⟩, 25, [], 25⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43446610 301989888 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 37873 (mod 262144): B = 43629778 (mod 301989888), clock 25, endpoint 6219146 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨43629778, 301989888⟩, 25, [], 25⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43629778 301989888 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 38146 (mod 262144): B = 43944274 (mod 301989888), clock 25, endpoint 6263975 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨43944274, 301989888⟩, 25, [], 25⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43944274 301989888 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 38207 (mod 262144): B = 44014546 (mod 301989888), clock 25, endpoint 6273992 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨44014546, 301989888⟩, 25, [], 25⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44014546 301989888 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 38227 (mod 262144): B = 44037586 (mod 301989888), clock 25, endpoint 6277277 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨44037586, 301989888⟩, 25, [], 25⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44037586 301989888 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 38355 (mod 262144): B = 44185042 (mod 301989888), clock 25, endpoint 2099432 + 14348907 z. -/
def route148 : Chain :=
  ⟨⟨44185042, 301989888⟩, 25, [], 25⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44185042 301989888 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 39039 (mod 262144): B = 44973010 (mod 301989888), clock 25, endpoint 2136872 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨44973010, 301989888⟩, 25, [], 25⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44973010 301989888 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 39054 (mod 262144): B = 44990290 (mod 301989888), clock 25, endpoint 6413078 + 43046721 z. -/
def route150 : Chain :=
  ⟨⟨44990290, 301989888⟩, 25, [], 25⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44990290 301989888 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 39507 (mod 262144): B = 45512146 (mod 301989888), clock 25, endpoint 720830 + 4782969 z. -/
def route151 : Chain :=
  ⟨⟨45512146, 301989888⟩, 25, [], 25⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45512146 301989888 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 39529 (mod 262144): B = 45537490 (mod 301989888), clock 25, endpoint 6491078 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨45537490, 301989888⟩, 25, [], 25⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45537490 301989888 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 40423 (mod 262144): B = 46567378 (mod 301989888), clock 25, endpoint 737543 + 4782969 z. -/
def route153 : Chain :=
  ⟨⟨46567378, 301989888⟩, 25, [], 25⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46567378 301989888 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 40627 (mod 262144): B = 46802386 (mod 301989888), clock 25, endpoint 2223794 + 14348907 z. -/
def route154 : Chain :=
  ⟨⟨46802386, 301989888⟩, 25, [], 25⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46802386 301989888 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 41030 (mod 262144): B = 47266642 (mod 301989888), clock 25, endpoint 2245853 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨47266642, 301989888⟩, 25, [], 25⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47266642 301989888 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 41098 (mod 262144): B = 47344978 (mod 301989888), clock 25, endpoint 6748724 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨47344978, 301989888⟩, 25, [], 25⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47344978 301989888 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 41208 (mod 262144): B = 47471698 (mod 301989888), clock 25, endpoint 6766787 + 43046721 z. -/
def route157 : Chain :=
  ⟨⟨47471698, 301989888⟩, 25, [], 25⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47471698 301989888 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 41342 (mod 262144): B = 47626066 (mod 301989888), clock 25, endpoint 6788792 + 43046721 z. -/
def route158 : Chain :=
  ⟨⟨47626066, 301989888⟩, 25, [], 25⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47626066 301989888 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 41348 (mod 262144): B = 47632978 (mod 301989888), clock 25, endpoint 2263259 + 14348907 z. -/
def route159 : Chain :=
  ⟨⟨47632978, 301989888⟩, 25, [], 25⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47632978 301989888 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 41669 (mod 262144): B = 48002770 (mod 301989888), clock 25, endpoint 760277 + 4782969 z. -/
def route160 : Chain :=
  ⟨⟨48002770, 301989888⟩, 25, [], 25⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48002770 301989888 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 41728 (mod 262144): B = 48070738 (mod 301989888), clock 25, endpoint 6852176 + 43046721 z. -/
def route161 : Chain :=
  ⟨⟨48070738, 301989888⟩, 25, [], 25⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48070738 301989888 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 41823 (mod 262144): B = 48180178 (mod 301989888), clock 25, endpoint 6867776 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨48180178, 301989888⟩, 25, [], 25⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48180178 301989888 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 43006 (mod 262144): B = 49542994 (mod 301989888), clock 25, endpoint 21186110 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨49542994, 301989888⟩, 25, [], 25⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49542994 301989888 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 43010 (mod 262144): B = 49547602 (mod 301989888), clock 25, endpoint 21188081 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨49547602, 301989888⟩, 25, [], 25⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49547602 301989888 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 43046 (mod 262144): B = 49589074 (mod 301989888), clock 25, endpoint 2356202 + 14348907 z. -/
def route165 : Chain :=
  ⟨⟨49589074, 301989888⟩, 25, [], 25⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49589074 301989888 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 43175 (mod 262144): B = 49737682 (mod 301989888), clock 25, endpoint 63808094 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨49737682, 301989888⟩, 25, [], 25⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49737682 301989888 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 43213 (mod 262144): B = 49781458 (mod 301989888), clock 25, endpoint 2365343 + 14348907 z. -/
def route167 : Chain :=
  ⟨⟨49781458, 301989888⟩, 25, [], 25⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49781458 301989888 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 43230 (mod 262144): B = 49801042 (mod 301989888), clock 25, endpoint 191668133 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨49801042, 301989888⟩, 25, [], 25⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49801042 301989888 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 43590 (mod 262144): B = 50215762 (mod 301989888), clock 25, endpoint 7157936 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨50215762, 301989888⟩, 25, [], 25⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50215762 301989888 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 43635 (mod 262144): B = 50267602 (mod 301989888), clock 25, endpoint 7165325 + 43046721 z. -/
def route170 : Chain :=
  ⟨⟨50267602, 301989888⟩, 25, [], 25⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50267602 301989888 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 44015 (mod 262144): B = 50705362 (mod 301989888), clock 25, endpoint 803081 + 4782969 z. -/
def route171 : Chain :=
  ⟨⟨50705362, 301989888⟩, 25, [], 25⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50705362 301989888 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 44274 (mod 262144): B = 51003730 (mod 301989888), clock 25, endpoint 7270256 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨51003730, 301989888⟩, 25, [], 25⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51003730 301989888 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 44345 (mod 262144): B = 51085522 (mod 301989888), clock 25, endpoint 809102 + 4782969 z. -/
def route173 : Chain :=
  ⟨⟨51085522, 301989888⟩, 25, [], 25⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51085522 301989888 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 44677 (mod 262144): B = 51467986 (mod 301989888), clock 25, endpoint 7336433 + 43046721 z. -/
def route174 : Chain :=
  ⟨⟨51467986, 301989888⟩, 25, [], 25⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51467986 301989888 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 44821 (mod 262144): B = 51633874 (mod 301989888), clock 25, endpoint 817787 + 4782969 z. -/
def route175 : Chain :=
  ⟨⟨51633874, 301989888⟩, 25, [], 25⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51633874 301989888 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 44951 (mod 262144): B = 51783634 (mod 301989888), clock 25, endpoint 2460476 + 14348907 z. -/
def route176 : Chain :=
  ⟨⟨51783634, 301989888⟩, 25, [], 25⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51783634 301989888 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 45614 (mod 262144): B = 52547410 (mod 301989888), clock 25, endpoint 7490297 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨52547410, 301989888⟩, 25, [], 25⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52547410 301989888 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 46062 (mod 262144): B = 53063506 (mod 301989888), clock 25, endpoint 7563863 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨53063506, 301989888⟩, 25, [], 25⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53063506 301989888 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 46127 (mod 262144): B = 53138386 (mod 301989888), clock 25, endpoint 7574537 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨53138386, 301989888⟩, 25, [], 25⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53138386 301989888 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 46307 (mod 262144): B = 53345746 (mod 301989888), clock 25, endpoint 2534699 + 14348907 z. -/
def route180 : Chain :=
  ⟨⟨53345746, 301989888⟩, 25, [], 25⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53345746 301989888 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 46590 (mod 262144): B = 53671762 (mod 301989888), clock 25, endpoint 7650566 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨53671762, 301989888⟩, 25, [], 25⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53671762 301989888 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 46856 (mod 262144): B = 53978194 (mod 301989888), clock 25, endpoint 7694246 + 43046721 z. -/
def route182 : Chain :=
  ⟨⟨53978194, 301989888⟩, 25, [], 25⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53978194 301989888 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 47699 (mod 262144): B = 54949330 (mod 301989888), clock 25, endpoint 2610893 + 14348907 z. -/
def route183 : Chain :=
  ⟨⟨54949330, 301989888⟩, 25, [], 25⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54949330 301989888 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 48170 (mod 262144): B = 55491922 (mod 301989888), clock 25, endpoint 7910018 + 43046721 z. -/
def route184 : Chain :=
  ⟨⟨55491922, 301989888⟩, 25, [], 25⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55491922 301989888 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 48330 (mod 262144): B = 55676242 (mod 301989888), clock 25, endpoint 7936292 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨55676242, 301989888⟩, 25, [], 25⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55676242 301989888 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 48360 (mod 262144): B = 55710802 (mod 301989888), clock 25, endpoint 2647073 + 14348907 z. -/
def route186 : Chain :=
  ⟨⟨55710802, 301989888⟩, 25, [], 25⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55710802 301989888 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 48391 (mod 262144): B = 55746514 (mod 301989888), clock 25, endpoint 7946309 + 43046721 z. -/
def route187 : Chain :=
  ⟨⟨55746514, 301989888⟩, 25, [], 25⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55746514 301989888 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 48615 (mod 262144): B = 56004562 (mod 301989888), clock 25, endpoint 2661032 + 14348907 z. -/
def route188 : Chain :=
  ⟨⟨56004562, 301989888⟩, 25, [], 25⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56004562 301989888 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 48889 (mod 262144): B = 56320210 (mod 301989888), clock 25, endpoint 892010 + 4782969 z. -/
def route189 : Chain :=
  ⟨⟨56320210, 301989888⟩, 25, [], 25⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56320210 301989888 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 49454 (mod 262144): B = 56971090 (mod 301989888), clock 25, endpoint 8120864 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨56971090, 301989888⟩, 25, [], 25⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56971090 301989888 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 49478 (mod 262144): B = 56998738 (mod 301989888), clock 25, endpoint 8124806 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨56998738, 301989888⟩, 25, [], 25⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56998738 301989888 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 49861 (mod 262144): B = 57439954 (mod 301989888), clock 25, endpoint 2729234 + 14348907 z. -/
def route192 : Chain :=
  ⟨⟨57439954, 301989888⟩, 25, [], 25⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57439954 301989888 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 49972 (mod 262144): B = 57567826 (mod 301989888), clock 25, endpoint 2735309 + 14348907 z. -/
def route193 : Chain :=
  ⟨⟨57567826, 301989888⟩, 25, [], 25⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57567826 301989888 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 51023 (mod 262144): B = 58778578 (mod 301989888), clock 25, endpoint 2792837 + 14348907 z. -/
def route194 : Chain :=
  ⟨⟨58778578, 301989888⟩, 25, [], 25⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58778578 301989888 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 51046 (mod 262144): B = 58805074 (mod 301989888), clock 25, endpoint 8382287 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨58805074, 301989888⟩, 25, [], 25⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58805074 301989888 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 51347 (mod 262144): B = 59151826 (mod 301989888), clock 25, endpoint 8431715 + 43046721 z. -/
def route196 : Chain :=
  ⟨⟨59151826, 301989888⟩, 25, [], 25⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59151826 301989888 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 51551 (mod 262144): B = 59386834 (mod 301989888), clock 25, endpoint 8465213 + 43046721 z. -/
def route197 : Chain :=
  ⟨⟨59386834, 301989888⟩, 25, [], 25⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59386834 301989888 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 52062 (mod 262144): B = 59975506 (mod 301989888), clock 25, endpoint 25647374 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨59975506, 301989888⟩, 25, [], 25⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59975506 301989888 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 52288 (mod 262144): B = 60235858 (mod 301989888), clock 25, endpoint 8586236 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨60235858, 301989888⟩, 25, [], 25⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60235858 301989888 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 52622 (mod 262144): B = 60620626 (mod 301989888), clock 25, endpoint 8641082 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨60620626, 301989888⟩, 25, [], 25⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60620626 301989888 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 52691 (mod 262144): B = 60700114 (mod 301989888), clock 25, endpoint 8652413 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨60700114, 301989888⟩, 25, [], 25⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60700114 301989888 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 52862 (mod 262144): B = 60897106 (mod 301989888), clock 25, endpoint 8680493 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨60897106, 301989888⟩, 25, [], 25⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60897106 301989888 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 52954 (mod 262144): B = 61003090 (mod 301989888), clock 25, endpoint 26086799 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨61003090, 301989888⟩, 25, [], 25⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61003090 301989888 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 53013 (mod 262144): B = 61071058 (mod 301989888), clock 25, endpoint 2901764 + 14348907 z. -/
def route204 : Chain :=
  ⟨⟨61071058, 301989888⟩, 25, [], 25⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61071058 301989888 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 53115 (mod 262144): B = 61188562 (mod 301989888), clock 25, endpoint 323039 + 1594323 z. -/
def route205 : Chain :=
  ⟨⟨61188562, 301989888⟩, 25, [], 25⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61188562 301989888 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 53839 (mod 262144): B = 62022610 (mod 301989888), clock 25, endpoint 8840927 + 43046721 z. -/
def route206 : Chain :=
  ⟨⟨62022610, 301989888⟩, 25, [], 25⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62022610 301989888 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 55469 (mod 262144): B = 63900370 (mod 301989888), clock 25, endpoint 3036197 + 14348907 z. -/
def route207 : Chain :=
  ⟨⟨63900370, 301989888⟩, 25, [], 25⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63900370 301989888 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 55604 (mod 262144): B = 64055890 (mod 301989888), clock 25, endpoint 3043586 + 14348907 z. -/
def route208 : Chain :=
  ⟨⟨64055890, 301989888⟩, 25, [], 25⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64055890 301989888 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 55779 (mod 262144): B = 64257490 (mod 301989888), clock 25, endpoint 1017722 + 4782969 z. -/
def route209 : Chain :=
  ⟨⟨64257490, 301989888⟩, 25, [], 25⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64257490 301989888 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 55909 (mod 262144): B = 64407250 (mod 301989888), clock 25, endpoint 3060281 + 14348907 z. -/
def route210 : Chain :=
  ⟨⟨64407250, 301989888⟩, 25, [], 25⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64407250 301989888 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 56105 (mod 262144): B = 64633042 (mod 301989888), clock 25, endpoint 3071009 + 14348907 z. -/
def route211 : Chain :=
  ⟨⟨64633042, 301989888⟩, 25, [], 25⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64633042 301989888 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 56276 (mod 262144): B = 64830034 (mod 301989888), clock 25, endpoint 3080369 + 14348907 z. -/
def route212 : Chain :=
  ⟨⟨64830034, 301989888⟩, 25, [], 25⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64830034 301989888 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 56755 (mod 262144): B = 65381842 (mod 301989888), clock 25, endpoint 9319763 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨65381842, 301989888⟩, 25, [], 25⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65381842 301989888 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 57382 (mod 262144): B = 66104146 (mod 301989888), clock 25, endpoint 9422723 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨66104146, 301989888⟩, 25, [], 25⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66104146 301989888 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 57486 (mod 262144): B = 66223954 (mod 301989888), clock 25, endpoint 28319402 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨66223954, 301989888⟩, 25, [], 25⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66223954 301989888 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 57583 (mod 262144): B = 66335698 (mod 301989888), clock 25, endpoint 3151910 + 14348907 z. -/
def route216 : Chain :=
  ⟨⟨66335698, 301989888⟩, 25, [], 25⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66335698 301989888 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 57663 (mod 262144): B = 66427858 (mod 301989888), clock 25, endpoint 9468866 + 43046721 z. -/
def route217 : Chain :=
  ⟨⟨66427858, 301989888⟩, 25, [], 25⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66427858 301989888 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 57687 (mod 262144): B = 66455506 (mod 301989888), clock 25, endpoint 9472808 + 43046721 z. -/
def route218 : Chain :=
  ⟨⟨66455506, 301989888⟩, 25, [], 25⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66455506 301989888 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 57815 (mod 262144): B = 66602962 (mod 301989888), clock 25, endpoint 3164609 + 14348907 z. -/
def route219 : Chain :=
  ⟨⟨66602962, 301989888⟩, 25, [], 25⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66602962 301989888 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 58071 (mod 262144): B = 66897874 (mod 301989888), clock 25, endpoint 3178622 + 14348907 z. -/
def route220 : Chain :=
  ⟨⟨66897874, 301989888⟩, 25, [], 25⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66897874 301989888 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 58206 (mod 262144): B = 67053394 (mod 301989888), clock 25, endpoint 3186011 + 14348907 z. -/
def route221 : Chain :=
  ⟨⟨67053394, 301989888⟩, 25, [], 25⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67053394 301989888 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 58341 (mod 262144): B = 67208914 (mod 301989888), clock 25, endpoint 28740602 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨67208914, 301989888⟩, 25, [], 25⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67208914 301989888 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 58799 (mod 262144): B = 67736530 (mod 301989888), clock 25, endpoint 9655409 + 43046721 z. -/
def route223 : Chain :=
  ⟨⟨67736530, 301989888⟩, 25, [], 25⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67736530 301989888 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 58806 (mod 262144): B = 67744594 (mod 301989888), clock 25, endpoint 9656558 + 43046721 z. -/
def route224 : Chain :=
  ⟨⟨67744594, 301989888⟩, 25, [], 25⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67744594 301989888 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 59135 (mod 262144): B = 68123602 (mod 301989888), clock 25, endpoint 29131751 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨68123602, 301989888⟩, 25, [], 25⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68123602 301989888 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 59438 (mod 262144): B = 68472658 (mod 301989888), clock 25, endpoint 29281016 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨68472658, 301989888⟩, 25, [], 25⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68472658 301989888 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 60179 (mod 262144): B = 69326290 (mod 301989888), clock 25, endpoint 9882020 + 43046721 z. -/
def route227 : Chain :=
  ⟨⟨69326290, 301989888⟩, 25, [], 25⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69326290 301989888 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 60675 (mod 262144): B = 69897682 (mod 301989888), clock 25, endpoint 9963467 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨69897682, 301989888⟩, 25, [], 25⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69897682 301989888 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 60763 (mod 262144): B = 69999058 (mod 301989888), clock 25, endpoint 1108658 + 4782969 z. -/
def route229 : Chain :=
  ⟨⟨69999058, 301989888⟩, 25, [], 25⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69999058 301989888 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 60785 (mod 262144): B = 70024402 (mod 301989888), clock 25, endpoint 9981530 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨70024402, 301989888⟩, 25, [], 25⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70024402 301989888 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 60869 (mod 262144): B = 70121170 (mod 301989888), clock 25, endpoint 3331775 + 14348907 z. -/
def route231 : Chain :=
  ⟨⟨70121170, 301989888⟩, 25, [], 25⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70121170 301989888 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 60895 (mod 262144): B = 70151122 (mod 301989888), clock 25, endpoint 9999593 + 43046721 z. -/
def route232 : Chain :=
  ⟨⟨70151122, 301989888⟩, 25, [], 25⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70151122 301989888 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 61550 (mod 262144): B = 70905682 (mod 301989888), clock 25, endpoint 30321452 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨70905682, 301989888⟩, 25, [], 25⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70905682 301989888 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 61651 (mod 262144): B = 71022034 (mod 301989888), clock 25, endpoint 3374579 + 14348907 z. -/
def route234 : Chain :=
  ⟨⟨71022034, 301989888⟩, 25, [], 25⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71022034 301989888 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 61761 (mod 262144): B = 71148754 (mod 301989888), clock 25, endpoint 3380600 + 14348907 z. -/
def route235 : Chain :=
  ⟨⟨71148754, 301989888⟩, 25, [], 25⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71148754 301989888 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 62341 (mod 262144): B = 71816914 (mod 301989888), clock 25, endpoint 10237043 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨71816914, 301989888⟩, 25, [], 25⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71816914 301989888 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 62422 (mod 262144): B = 71910226 (mod 301989888), clock 25, endpoint 10250342 + 43046721 z. -/
def route237 : Chain :=
  ⟨⟨71910226, 301989888⟩, 25, [], 25⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71910226 301989888 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 62515 (mod 262144): B = 72017362 (mod 301989888), clock 25, endpoint 30796841 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨72017362, 301989888⟩, 25, [], 25⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72017362 301989888 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 62567 (mod 262144): B = 72077266 (mod 301989888), clock 25, endpoint 3424718 + 14348907 z. -/
def route239 : Chain :=
  ⟨⟨72077266, 301989888⟩, 25, [], 25⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72077266 301989888 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 62677 (mod 262144): B = 72203986 (mod 301989888), clock 25, endpoint 3430739 + 14348907 z. -/
def route240 : Chain :=
  ⟨⟨72203986, 301989888⟩, 25, [], 25⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72203986 301989888 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 62696 (mod 262144): B = 72225874 (mod 301989888), clock 25, endpoint 10295336 + 43046721 z. -/
def route241 : Chain :=
  ⟨⟨72225874, 301989888⟩, 25, [], 25⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72225874 301989888 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 63294 (mod 262144): B = 72914770 (mod 301989888), clock 25, endpoint 10393535 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨72914770, 301989888⟩, 25, [], 25⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72914770 301989888 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 63490 (mod 262144): B = 73140562 (mod 301989888), clock 25, endpoint 10425719 + 43046721 z. -/
def route243 : Chain :=
  ⟨⟨73140562, 301989888⟩, 25, [], 25⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73140562 301989888 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 64152 (mod 262144): B = 73903186 (mod 301989888), clock 25, endpoint 31603277 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨73903186, 301989888⟩, 25, [], 25⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73903186 301989888 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 64158 (mod 262144): B = 73910098 (mod 301989888), clock 25, endpoint 10535411 + 43046721 z. -/
def route245 : Chain :=
  ⟨⟨73910098, 301989888⟩, 25, [], 25⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73910098 301989888 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 64173 (mod 262144): B = 73927378 (mod 301989888), clock 25, endpoint 10537877 + 43046721 z. -/
def route246 : Chain :=
  ⟨⟨73927378, 301989888⟩, 25, [], 25⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73927378 301989888 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 64467 (mod 262144): B = 74266066 (mod 301989888), clock 25, endpoint 10586153 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨74266066, 301989888⟩, 25, [], 25⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74266066 301989888 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 64559 (mod 262144): B = 74372050 (mod 301989888), clock 25, endpoint 31803779 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨74372050, 301989888⟩, 25, [], 25⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74372050 301989888 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 64766 (mod 262144): B = 74610514 (mod 301989888), clock 25, endpoint 3545084 + 14348907 z. -/
def route249 : Chain :=
  ⟨⟨74610514, 301989888⟩, 25, [], 25⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74610514 301989888 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 65279 (mod 262144): B = 75201490 (mod 301989888), clock 25, endpoint 3573164 + 14348907 z. -/
def route250 : Chain :=
  ⟨⟨75201490, 301989888⟩, 25, [], 25⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75201490 301989888 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 65438 (mod 262144): B = 75384658 (mod 301989888), clock 25, endpoint 3581867 + 14348907 z. -/
def route251 : Chain :=
  ⟨⟨75384658, 301989888⟩, 25, [], 25⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75384658 301989888 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 66312 (mod 262144): B = 76391506 (mod 301989888), clock 25, endpoint 10889120 + 43046721 z. -/
def route252 : Chain :=
  ⟨⟨76391506, 301989888⟩, 25, [], 25⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76391506 301989888 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 66342 (mod 262144): B = 76426066 (mod 301989888), clock 25, endpoint 3631349 + 14348907 z. -/
def route253 : Chain :=
  ⟨⟨76426066, 301989888⟩, 25, [], 25⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76426066 301989888 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 66612 (mod 262144): B = 76737106 (mod 301989888), clock 25, endpoint 10938383 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨76737106, 301989888⟩, 25, [], 25⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76737106 301989888 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 67102 (mod 262144): B = 77301586 (mod 301989888), clock 25, endpoint 11018846 + 43046721 z. -/
def route255 : Chain :=
  ⟨⟨77301586, 301989888⟩, 25, [], 25⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77301586 301989888 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 67736 (mod 262144): B = 78031954 (mod 301989888), clock 25, endpoint 11122955 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨78031954, 301989888⟩, 25, [], 25⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78031954 301989888 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 68150 (mod 262144): B = 78508882 (mod 301989888), clock 25, endpoint 3730313 + 14348907 z. -/
def route257 : Chain :=
  ⟨⟨78508882, 301989888⟩, 25, [], 25⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78508882 301989888 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 68191 (mod 262144): B = 78556114 (mod 301989888), clock 25, endpoint 33593012 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨78556114, 301989888⟩, 25, [], 25⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78556114 301989888 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 68479 (mod 262144): B = 78887890 (mod 301989888), clock 25, endpoint 3748322 + 14348907 z. -/
def route259 : Chain :=
  ⟨⟨78887890, 301989888⟩, 25, [], 25⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78887890 301989888 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 68566 (mod 262144): B = 78988114 (mod 301989888), clock 25, endpoint 33777749 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨78988114, 301989888⟩, 25, [], 25⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78988114 301989888 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 68568 (mod 262144): B = 78990418 (mod 301989888), clock 25, endpoint 11259578 + 43046721 z. -/
def route261 : Chain :=
  ⟨⟨78990418, 301989888⟩, 25, [], 25⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78990418 301989888 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 68906 (mod 262144): B = 79379794 (mod 301989888), clock 25, endpoint 11315081 + 43046721 z. -/
def route262 : Chain :=
  ⟨⟨79379794, 301989888⟩, 25, [], 25⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79379794 301989888 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 68955 (mod 262144): B = 79436242 (mod 301989888), clock 25, endpoint 3774377 + 14348907 z. -/
def route263 : Chain :=
  ⟨⟨79436242, 301989888⟩, 25, [], 25⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79436242 301989888 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 69029 (mod 262144): B = 79521490 (mod 301989888), clock 25, endpoint 3778427 + 14348907 z. -/
def route264 : Chain :=
  ⟨⟨79521490, 301989888⟩, 25, [], 25⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79521490 301989888 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 69103 (mod 262144): B = 79606738 (mod 301989888), clock 25, endpoint 34042295 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨79606738, 301989888⟩, 25, [], 25⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79606738 301989888 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 69158 (mod 262144): B = 79670098 (mod 301989888), clock 25, endpoint 11356463 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨79670098, 301989888⟩, 25, [], 25⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79670098 301989888 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 69362 (mod 262144): B = 79905106 (mod 301989888), clock 25, endpoint 11389961 + 43046721 z. -/
def route267 : Chain :=
  ⟨⟨79905106, 301989888⟩, 25, [], 25⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79905106 301989888 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 69983 (mod 262144): B = 80620498 (mod 301989888), clock 25, endpoint 34475807 + 129140163 z. -/
def route268 : Chain :=
  ⟨⟨80620498, 301989888⟩, 25, [], 25⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80620498 301989888 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 70612 (mod 262144): B = 81345106 (mod 301989888), clock 25, endpoint 11595224 + 43046721 z. -/
def route269 : Chain :=
  ⟨⟨81345106, 301989888⟩, 25, [], 25⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81345106 301989888 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 70712 (mod 262144): B = 81460306 (mod 301989888), clock 25, endpoint 34834934 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨81460306, 301989888⟩, 25, [], 25⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81460306 301989888 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 71278 (mod 262144): B = 82112338 (mod 301989888), clock 25, endpoint 35113763 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨82112338, 301989888⟩, 25, [], 25⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82112338 301989888 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 71335 (mod 262144): B = 82178002 (mod 301989888), clock 25, endpoint 35141843 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨82178002, 301989888⟩, 25, [], 25⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82178002 301989888 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 71631 (mod 262144): B = 82518994 (mod 301989888), clock 25, endpoint 3920852 + 14348907 z. -/
def route273 : Chain :=
  ⟨⟨82518994, 301989888⟩, 25, [], 25⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82518994 301989888 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 72074 (mod 262144): B = 83029330 (mod 301989888), clock 25, endpoint 11835299 + 43046721 z. -/
def route274 : Chain :=
  ⟨⟨83029330, 301989888⟩, 25, [], 25⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83029330 301989888 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 72542 (mod 262144): B = 83568466 (mod 301989888), clock 25, endpoint 11912150 + 43046721 z. -/
def route275 : Chain :=
  ⟨⟨83568466, 301989888⟩, 25, [], 25⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83568466 301989888 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 73320 (mod 262144): B = 84464722 (mod 301989888), clock 25, endpoint 12039905 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨84464722, 301989888⟩, 25, [], 25⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84464722 301989888 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 73354 (mod 262144): B = 84503890 (mod 301989888), clock 25, endpoint 4015163 + 14348907 z. -/
def route277 : Chain :=
  ⟨⟨84503890, 301989888⟩, 25, [], 25⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84503890 301989888 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 73519 (mod 262144): B = 84693970 (mod 301989888), clock 25, endpoint 12072584 + 43046721 z. -/
def route278 : Chain :=
  ⟨⟨84693970, 301989888⟩, 25, [], 25⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84693970 301989888 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 74296 (mod 262144): B = 85589074 (mod 301989888), clock 25, endpoint 12200174 + 43046721 z. -/
def route279 : Chain :=
  ⟨⟨85589074, 301989888⟩, 25, [], 25⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85589074 301989888 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 74323 (mod 262144): B = 85620178 (mod 301989888), clock 25, endpoint 1356068 + 4782969 z. -/
def route280 : Chain :=
  ⟨⟨85620178, 301989888⟩, 25, [], 25⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85620178 301989888 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 74616 (mod 262144): B = 85957714 (mod 301989888), clock 25, endpoint 1361414 + 4782969 z. -/
def route281 : Chain :=
  ⟨⟨85957714, 301989888⟩, 25, [], 25⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85957714 301989888 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 75187 (mod 262144): B = 86615506 (mod 301989888), clock 25, endpoint 37039457 + 129140163 z. -/
def route282 : Chain :=
  ⟨⟨86615506, 301989888⟩, 25, [], 25⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86615506 301989888 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 75718 (mod 262144): B = 87227218 (mod 301989888), clock 25, endpoint 12433682 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨87227218, 301989888⟩, 25, [], 25⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87227218 301989888 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 75922 (mod 262144): B = 87462226 (mod 301989888), clock 25, endpoint 12467180 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨87462226, 301989888⟩, 25, [], 25⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87462226 301989888 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 76370 (mod 262144): B = 87978322 (mod 301989888), clock 25, endpoint 12540746 + 43046721 z. -/
def route285 : Chain :=
  ⟨⟨87978322, 301989888⟩, 25, [], 25⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87978322 301989888 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 76435 (mod 262144): B = 88053202 (mod 301989888), clock 25, endpoint 12551420 + 43046721 z. -/
def route286 : Chain :=
  ⟨⟨88053202, 301989888⟩, 25, [], 25⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88053202 301989888 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 76518 (mod 262144): B = 88148818 (mod 301989888), clock 25, endpoint 4188350 + 14348907 z. -/
def route287 : Chain :=
  ⟨⟨88148818, 301989888⟩, 25, [], 25⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88148818 301989888 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 76615 (mod 262144): B = 88260562 (mod 301989888), clock 25, endpoint 4193660 + 14348907 z. -/
def route288 : Chain :=
  ⟨⟨88260562, 301989888⟩, 25, [], 25⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88260562 301989888 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 77263 (mod 262144): B = 89007058 (mod 301989888), clock 25, endpoint 4229129 + 14348907 z. -/
def route289 : Chain :=
  ⟨⟨89007058, 301989888⟩, 25, [], 25⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89007058 301989888 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 77691 (mod 262144): B = 89500114 (mod 301989888), clock 25, endpoint 1417520 + 4782969 z. -/
def route290 : Chain :=
  ⟨⟨89500114, 301989888⟩, 25, [], 25⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89500114 301989888 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 77966 (mod 262144): B = 89816914 (mod 301989888), clock 25, endpoint 12802826 + 43046721 z. -/
def route291 : Chain :=
  ⟨⟨89816914, 301989888⟩, 25, [], 25⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89816914 301989888 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 78243 (mod 262144): B = 90136018 (mod 301989888), clock 25, endpoint 1427591 + 4782969 z. -/
def route292 : Chain :=
  ⟨⟨90136018, 301989888⟩, 25, [], 25⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90136018 301989888 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 79637 (mod 262144): B = 91741906 (mod 301989888), clock 25, endpoint 1453025 + 4782969 z. -/
def route293 : Chain :=
  ⟨⟨91741906, 301989888⟩, 25, [], 25⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91741906 301989888 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 79762 (mod 262144): B = 91885906 (mod 301989888), clock 25, endpoint 13097747 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨91885906, 301989888⟩, 25, [], 25⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91885906 301989888 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 80222 (mod 262144): B = 92415826 (mod 301989888), clock 25, endpoint 13173284 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨92415826, 301989888⟩, 25, [], 25⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92415826 301989888 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 80773 (mod 262144): B = 93050578 (mod 301989888), clock 25, endpoint 1473752 + 4782969 z. -/
def route296 : Chain :=
  ⟨⟨93050578, 301989888⟩, 25, [], 25⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93050578 301989888 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 81063 (mod 262144): B = 93384658 (mod 301989888), clock 25, endpoint 39934154 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨93384658, 301989888⟩, 25, [], 25⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93384658 301989888 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 81080 (mod 262144): B = 93404242 (mod 301989888), clock 25, endpoint 13314176 + 43046721 z. -/
def route298 : Chain :=
  ⟨⟨93404242, 301989888⟩, 25, [], 25⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93404242 301989888 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 81726 (mod 262144): B = 94148434 (mod 301989888), clock 25, endpoint 1491140 + 4782969 z. -/
def route299 : Chain :=
  ⟨⟨94148434, 301989888⟩, 25, [], 25⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94148434 301989888 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 81799 (mod 262144): B = 94232530 (mod 301989888), clock 25, endpoint 1492472 + 4782969 z. -/
def route300 : Chain :=
  ⟨⟨94232530, 301989888⟩, 25, [], 25⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94232530 301989888 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 82349 (mod 262144): B = 94866130 (mod 301989888), clock 25, endpoint 1502507 + 4782969 z. -/
def route301 : Chain :=
  ⟨⟨94866130, 301989888⟩, 25, [], 25⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94866130 301989888 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 82605 (mod 262144): B = 95161042 (mod 301989888), clock 25, endpoint 1507178 + 4782969 z. -/
def route302 : Chain :=
  ⟨⟨95161042, 301989888⟩, 25, [], 25⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95161042 301989888 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 82687 (mod 262144): B = 95255506 (mod 301989888), clock 25, endpoint 4526021 + 14348907 z. -/
def route303 : Chain :=
  ⟨⟨95255506, 301989888⟩, 25, [], 25⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95255506 301989888 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 82734 (mod 262144): B = 95309650 (mod 301989888), clock 25, endpoint 40757339 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨95309650, 301989888⟩, 25, [], 25⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95309650 301989888 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 82930 (mod 262144): B = 95535442 (mod 301989888), clock 25, endpoint 13617965 + 43046721 z. -/
def route305 : Chain :=
  ⟨⟨95535442, 301989888⟩, 25, [], 25⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95535442 301989888 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 83572 (mod 262144): B = 96275026 (mod 301989888), clock 25, endpoint 13723388 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨96275026, 301989888⟩, 25, [], 25⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96275026 301989888 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 84081 (mod 262144): B = 96861394 (mod 301989888), clock 25, endpoint 13806971 + 43046721 z. -/
def route307 : Chain :=
  ⟨⟨96861394, 301989888⟩, 25, [], 25⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96861394 301989888 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 84421 (mod 262144): B = 97253074 (mod 301989888), clock 25, endpoint 4620935 + 14348907 z. -/
def route308 : Chain :=
  ⟨⟨97253074, 301989888⟩, 25, [], 25⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97253074 301989888 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 84423 (mod 262144): B = 97255378 (mod 301989888), clock 25, endpoint 13863131 + 43046721 z. -/
def route309 : Chain :=
  ⟨⟨97255378, 301989888⟩, 25, [], 25⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97255378 301989888 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 85039 (mod 262144): B = 97965010 (mod 301989888), clock 25, endpoint 13964285 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨97965010, 301989888⟩, 25, [], 25⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97965010 301989888 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 85118 (mod 262144): B = 98056018 (mod 301989888), clock 25, endpoint 4659086 + 14348907 z. -/
def route311 : Chain :=
  ⟨⟨98056018, 301989888⟩, 25, [], 25⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98056018 301989888 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 85198 (mod 262144): B = 98148178 (mod 301989888), clock 25, endpoint 13990394 + 43046721 z. -/
def route312 : Chain :=
  ⟨⟨98148178, 301989888⟩, 25, [], 25⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98148178 301989888 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 85374 (mod 262144): B = 98350930 (mod 301989888), clock 25, endpoint 4673099 + 14348907 z. -/
def route313 : Chain :=
  ⟨⟨98350930, 301989888⟩, 25, [], 25⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98350930 301989888 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 85811 (mod 262144): B = 98854354 (mod 301989888), clock 25, endpoint 42273164 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨98854354, 301989888⟩, 25, [], 25⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98854354 301989888 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 86132 (mod 262144): B = 99224146 (mod 301989888), clock 25, endpoint 4714589 + 14348907 z. -/
def route315 : Chain :=
  ⟨⟨99224146, 301989888⟩, 25, [], 25⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99224146 301989888 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 86326 (mod 262144): B = 99447634 (mod 301989888), clock 25, endpoint 14175623 + 43046721 z. -/
def route316 : Chain :=
  ⟨⟨99447634, 301989888⟩, 25, [], 25⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99447634 301989888 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 87063 (mod 262144): B = 100296658 (mod 301989888), clock 25, endpoint 14296646 + 43046721 z. -/
def route317 : Chain :=
  ⟨⟨100296658, 301989888⟩, 25, [], 25⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100296658 301989888 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 87781 (mod 262144): B = 101123794 (mod 301989888), clock 25, endpoint 4804850 + 14348907 z. -/
def route318 : Chain :=
  ⟨⟨101123794, 301989888⟩, 25, [], 25⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101123794 301989888 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 87794 (mod 262144): B = 101138770 (mod 301989888), clock 25, endpoint 43250051 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨101138770, 301989888⟩, 25, [], 25⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101138770 301989888 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 87891 (mod 262144): B = 101250514 (mod 301989888), clock 25, endpoint 4810871 + 14348907 z. -/
def route320 : Chain :=
  ⟨⟨101250514, 301989888⟩, 25, [], 25⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101250514 301989888 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 88195 (mod 262144): B = 101600722 (mod 301989888), clock 25, endpoint 14482532 + 43046721 z. -/
def route321 : Chain :=
  ⟨⟨101600722, 301989888⟩, 25, [], 25⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101600722 301989888 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 88343 (mod 262144): B = 101771218 (mod 301989888), clock 25, endpoint 4835612 + 14348907 z. -/
def route322 : Chain :=
  ⟨⟨101771218, 301989888⟩, 25, [], 25⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101771218 301989888 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 88542 (mod 262144): B = 102000466 (mod 301989888), clock 25, endpoint 1615502 + 4782969 z. -/
def route323 : Chain :=
  ⟨⟨102000466, 301989888⟩, 25, [], 25⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102000466 301989888 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 88709 (mod 262144): B = 102192850 (mod 301989888), clock 25, endpoint 4855646 + 14348907 z. -/
def route324 : Chain :=
  ⟨⟨102192850, 301989888⟩, 25, [], 25⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102192850 301989888 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 88807 (mod 262144): B = 102305746 (mod 301989888), clock 25, endpoint 4861010 + 14348907 z. -/
def route325 : Chain :=
  ⟨⟨102305746, 301989888⟩, 25, [], 25⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102305746 301989888 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 88911 (mod 262144): B = 102425554 (mod 301989888), clock 25, endpoint 14600108 + 43046721 z. -/
def route326 : Chain :=
  ⟨⟨102425554, 301989888⟩, 25, [], 25⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102425554 301989888 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 89027 (mod 262144): B = 102559186 (mod 301989888), clock 25, endpoint 4873052 + 14348907 z. -/
def route327 : Chain :=
  ⟨⟨102559186, 301989888⟩, 25, [], 25⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102559186 301989888 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 89107 (mod 262144): B = 102651346 (mod 301989888), clock 25, endpoint 14632292 + 43046721 z. -/
def route328 : Chain :=
  ⟨⟨102651346, 301989888⟩, 25, [], 25⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102651346 301989888 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 89395 (mod 262144): B = 102983122 (mod 301989888), clock 25, endpoint 14679584 + 43046721 z. -/
def route329 : Chain :=
  ⟨⟨102983122, 301989888⟩, 25, [], 25⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102983122 301989888 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 89746 (mod 262144): B = 103387474 (mod 301989888), clock 25, endpoint 44211665 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨103387474, 301989888⟩, 25, [], 25⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103387474 301989888 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 90359 (mod 262144): B = 104093650 (mod 301989888), clock 25, endpoint 44513651 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨104093650, 301989888⟩, 25, [], 25⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104093650 301989888 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 90463 (mod 262144): B = 104213458 (mod 301989888), clock 25, endpoint 14854961 + 43046721 z. -/
def route332 : Chain :=
  ⟨⟨104213458, 301989888⟩, 25, [], 25⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104213458 301989888 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 90797 (mod 262144): B = 104598226 (mod 301989888), clock 25, endpoint 4969937 + 14348907 z. -/
def route333 : Chain :=
  ⟨⟨104598226, 301989888⟩, 25, [], 25⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104598226 301989888 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 91294 (mod 262144): B = 105170770 (mod 301989888), clock 25, endpoint 134922773 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨105170770, 301989888⟩, 25, [], 25⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105170770 301989888 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 91619 (mod 262144): B = 105545170 (mod 301989888), clock 25, endpoint 1671644 + 4782969 z. -/
def route335 : Chain :=
  ⟨⟨105545170, 301989888⟩, 25, [], 25⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105545170 301989888 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 91858 (mod 262144): B = 105820498 (mod 301989888), clock 25, endpoint 45252101 + 129140163 z. -/
def route336 : Chain :=
  ⟨⟨105820498, 301989888⟩, 25, [], 25⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105820498 301989888 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 92202 (mod 262144): B = 106216786 (mod 301989888), clock 25, endpoint 15140522 + 43046721 z. -/
def route337 : Chain :=
  ⟨⟨106216786, 301989888⟩, 25, [], 25⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106216786 301989888 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 92472 (mod 262144): B = 106527826 (mod 301989888), clock 25, endpoint 5061620 + 14348907 z. -/
def route338 : Chain :=
  ⟨⟨106527826, 301989888⟩, 25, [], 25⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106527826 301989888 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 92599 (mod 262144): B = 106674130 (mod 301989888), clock 25, endpoint 45617141 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨106674130, 301989888⟩, 25, [], 25⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106674130 301989888 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 93016 (mod 262144): B = 107154514 (mod 301989888), clock 25, endpoint 15274190 + 43046721 z. -/
def route340 : Chain :=
  ⟨⟨107154514, 301989888⟩, 25, [], 25⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107154514 301989888 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 93563 (mod 262144): B = 107784658 (mod 301989888), clock 25, endpoint 1707113 + 4782969 z. -/
def route341 : Chain :=
  ⟨⟨107784658, 301989888⟩, 25, [], 25⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107784658 301989888 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 94023 (mod 262144): B = 108314578 (mod 301989888), clock 25, endpoint 5146517 + 14348907 z. -/
def route342 : Chain :=
  ⟨⟨108314578, 301989888⟩, 25, [], 25⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108314578 301989888 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 94223 (mod 262144): B = 108544978 (mod 301989888), clock 25, endpoint 1719155 + 4782969 z. -/
def route343 : Chain :=
  ⟨⟨108544978, 301989888⟩, 25, [], 25⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108544978 301989888 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 94466 (mod 262144): B = 108824914 (mod 301989888), clock 25, endpoint 15512294 + 43046721 z. -/
def route344 : Chain :=
  ⟨⟨108824914, 301989888⟩, 25, [], 25⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108824914 301989888 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 94538 (mod 262144): B = 108907858 (mod 301989888), clock 25, endpoint 15524117 + 43046721 z. -/
def route345 : Chain :=
  ⟨⟨108907858, 301989888⟩, 25, [], 25⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108907858 301989888 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 94867 (mod 262144): B = 109286866 (mod 301989888), clock 25, endpoint 46734428 + 129140163 z. -/
def route346 : Chain :=
  ⟨⟨109286866, 301989888⟩, 25, [], 25⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109286866 301989888 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 95471 (mod 262144): B = 109982674 (mod 301989888), clock 25, endpoint 15677327 + 43046721 z. -/
def route347 : Chain :=
  ⟨⟨109982674, 301989888⟩, 25, [], 25⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109982674 301989888 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 95579 (mod 262144): B = 110107090 (mod 301989888), clock 25, endpoint 1743896 + 4782969 z. -/
def route348 : Chain :=
  ⟨⟨110107090, 301989888⟩, 25, [], 25⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110107090 301989888 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 95667 (mod 262144): B = 110208466 (mod 301989888), clock 25, endpoint 15709511 + 43046721 z. -/
def route349 : Chain :=
  ⟨⟨110208466, 301989888⟩, 25, [], 25⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110208466 301989888 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 95746 (mod 262144): B = 110299474 (mod 301989888), clock 25, endpoint 5240828 + 14348907 z. -/
def route350 : Chain :=
  ⟨⟨110299474, 301989888⟩, 25, [], 25⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110299474 301989888 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 96215 (mod 262144): B = 110839762 (mod 301989888), clock 25, endpoint 47398493 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨110839762, 301989888⟩, 25, [], 25⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110839762 301989888 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 96503 (mod 262144): B = 111171538 (mod 301989888), clock 25, endpoint 5282264 + 14348907 z. -/
def route352 : Chain :=
  ⟨⟨111171538, 301989888⟩, 25, [], 25⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111171538 301989888 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 96510 (mod 262144): B = 111179602 (mod 301989888), clock 25, endpoint 15847940 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨111179602, 301989888⟩, 25, [], 25⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111179602 301989888 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 96734 (mod 262144): B = 111437650 (mod 301989888), clock 25, endpoint 5294909 + 14348907 z. -/
def route354 : Chain :=
  ⟨⟨111437650, 301989888⟩, 25, [], 25⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111437650 301989888 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 97008 (mod 262144): B = 111753298 (mod 301989888), clock 25, endpoint 1769969 + 4782969 z. -/
def route355 : Chain :=
  ⟨⟨111753298, 301989888⟩, 25, [], 25⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111753298 301989888 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 97023 (mod 262144): B = 111770578 (mod 301989888), clock 25, endpoint 15932180 + 43046721 z. -/
def route356 : Chain :=
  ⟨⟨111770578, 301989888⟩, 25, [], 25⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111770578 301989888 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 97695 (mod 262144): B = 112544722 (mod 301989888), clock 25, endpoint 16042529 + 43046721 z. -/
def route357 : Chain :=
  ⟨⟨112544722, 301989888⟩, 25, [], 25⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112544722 301989888 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 98143 (mod 262144): B = 113060818 (mod 301989888), clock 25, endpoint 16116095 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨113060818, 301989888⟩, 25, [], 25⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113060818 301989888 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 98409 (mod 262144): B = 113367250 (mod 301989888), clock 25, endpoint 5386592 + 14348907 z. -/
def route359 : Chain :=
  ⟨⟨113367250, 301989888⟩, 25, [], 25⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113367250 301989888 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 98762 (mod 262144): B = 113773906 (mod 301989888), clock 25, endpoint 16217741 + 43046721 z. -/
def route360 : Chain :=
  ⟨⟨113773906, 301989888⟩, 25, [], 25⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113773906 301989888 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 98931 (mod 262144): B = 113968594 (mod 301989888), clock 25, endpoint 48736478 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨113968594, 301989888⟩, 25, [], 25⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113968594 301989888 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 99142 (mod 262144): B = 114211666 (mod 301989888), clock 25, endpoint 5426714 + 14348907 z. -/
def route362 : Chain :=
  ⟨⟨114211666, 301989888⟩, 25, [], 25⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114211666 301989888 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 99159 (mod 262144): B = 114231250 (mod 301989888), clock 25, endpoint 48848798 + 129140163 z. -/
def route363 : Chain :=
  ⟨⟨114231250, 301989888⟩, 25, [], 25⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114231250 301989888 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 99411 (mod 262144): B = 114521554 (mod 301989888), clock 25, endpoint 48972944 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨114521554, 301989888⟩, 25, [], 25⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114521554 301989888 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 99576 (mod 262144): B = 114711634 (mod 301989888), clock 25, endpoint 16351409 + 43046721 z. -/
def route365 : Chain :=
  ⟨⟨114711634, 301989888⟩, 25, [], 25⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114711634 301989888 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 99655 (mod 262144): B = 114802642 (mod 301989888), clock 25, endpoint 5454794 + 14348907 z. -/
def route366 : Chain :=
  ⟨⟨114802642, 301989888⟩, 25, [], 25⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114802642 301989888 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 99735 (mod 262144): B = 114894802 (mod 301989888), clock 25, endpoint 16377518 + 43046721 z. -/
def route367 : Chain :=
  ⟨⟨114894802, 301989888⟩, 25, [], 25⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114894802 301989888 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 100468 (mod 262144): B = 115739218 (mod 301989888), clock 25, endpoint 16497884 + 43046721 z. -/
def route368 : Chain :=
  ⟨⟨115739218, 301989888⟩, 25, [], 25⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115739218 301989888 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 101039 (mod 262144): B = 116397010 (mod 301989888), clock 25, endpoint 1843517 + 4782969 z. -/
def route369 : Chain :=
  ⟨⟨116397010, 301989888⟩, 25, [], 25⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116397010 301989888 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 101586 (mod 262144): B = 117027154 (mod 301989888), clock 25, endpoint 50044412 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨117027154, 301989888⟩, 25, [], 25⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117027154 301989888 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 101816 (mod 262144): B = 117292114 (mod 301989888), clock 25, endpoint 16719239 + 43046721 z. -/
def route371 : Chain :=
  ⟨⟨117292114, 301989888⟩, 25, [], 25⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117292114 301989888 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 101957 (mod 262144): B = 117454546 (mod 301989888), clock 25, endpoint 16742396 + 43046721 z. -/
def route372 : Chain :=
  ⟨⟨117454546, 301989888⟩, 25, [], 25⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117454546 301989888 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 101958 (mod 262144): B = 117455698 (mod 301989888), clock 25, endpoint 16742558 + 43046721 z. -/
def route373 : Chain :=
  ⟨⟨117455698, 301989888⟩, 25, [], 25⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117455698 301989888 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 102288 (mod 262144): B = 117835858 (mod 301989888), clock 25, endpoint 16796747 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨117835858, 301989888⟩, 25, [], 25⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117835858 301989888 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 102515 (mod 262144): B = 118097362 (mod 301989888), clock 25, endpoint 16834022 + 43046721 z. -/
def route375 : Chain :=
  ⟨⟨118097362, 301989888⟩, 25, [], 25⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118097362 301989888 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 102551 (mod 262144): B = 118138834 (mod 301989888), clock 25, endpoint 50519801 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨118138834, 301989888⟩, 25, [], 25⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118138834 301989888 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 103590 (mod 262144): B = 119335762 (mod 301989888), clock 25, endpoint 17010548 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨119335762, 301989888⟩, 25, [], 25⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119335762 301989888 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 103662 (mod 262144): B = 119418706 (mod 301989888), clock 25, endpoint 5674124 + 14348907 z. -/
def route378 : Chain :=
  ⟨⟨119418706, 301989888⟩, 25, [], 25⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119418706 301989888 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 103827 (mod 262144): B = 119608786 (mod 301989888), clock 25, endpoint 17049467 + 43046721 z. -/
def route379 : Chain :=
  ⟨⟨119608786, 301989888⟩, 25, [], 25⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119608786 301989888 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 104566 (mod 262144): B = 120460114 (mod 301989888), clock 25, endpoint 5723606 + 14348907 z. -/
def route380 : Chain :=
  ⟨⟨120460114, 301989888⟩, 25, [], 25⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120460114 301989888 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 105200 (mod 262144): B = 121190482 (mod 301989888), clock 25, endpoint 5758310 + 14348907 z. -/
def route381 : Chain :=
  ⟨⟨121190482, 301989888⟩, 25, [], 25⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121190482 301989888 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 105384 (mod 262144): B = 121402450 (mod 301989888), clock 25, endpoint 5768381 + 14348907 z. -/
def route382 : Chain :=
  ⟨⟨121402450, 301989888⟩, 25, [], 25⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121402450 301989888 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 105495 (mod 262144): B = 121530322 (mod 301989888), clock 25, endpoint 51970106 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨121530322, 301989888⟩, 25, [], 25⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121530322 301989888 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 105592 (mod 262144): B = 121642066 (mod 301989888), clock 25, endpoint 5779766 + 14348907 z. -/
def route384 : Chain :=
  ⟨⟨121642066, 301989888⟩, 25, [], 25⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121642066 301989888 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 105782 (mod 262144): B = 121860946 (mod 301989888), clock 25, endpoint 17370497 + 43046721 z. -/
def route385 : Chain :=
  ⟨⟨121860946, 301989888⟩, 25, [], 25⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121860946 301989888 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 106435 (mod 262144): B = 122613202 (mod 301989888), clock 25, endpoint 5825909 + 14348907 z. -/
def route386 : Chain :=
  ⟨⟨122613202, 301989888⟩, 25, [], 25⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122613202 301989888 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 106759 (mod 262144): B = 122986450 (mod 301989888), clock 25, endpoint 17530931 + 43046721 z. -/
def route387 : Chain :=
  ⟨⟨122986450, 301989888⟩, 25, [], 25⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122986450 301989888 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 107343 (mod 262144): B = 123659218 (mod 301989888), clock 25, endpoint 1958537 + 4782969 z. -/
def route388 : Chain :=
  ⟨⟨123659218, 301989888⟩, 25, [], 25⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123659218 301989888 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 108274 (mod 262144): B = 124731730 (mod 301989888), clock 25, endpoint 17779709 + 43046721 z. -/
def route389 : Chain :=
  ⟨⟨124731730, 301989888⟩, 25, [], 25⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124731730 301989888 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 108659 (mod 262144): B = 125175250 (mod 301989888), clock 25, endpoint 53528789 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨125175250, 301989888⟩, 25, [], 25⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125175250 301989888 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 108942 (mod 262144): B = 125501266 (mod 301989888), clock 25, endpoint 17889401 + 43046721 z. -/
def route391 : Chain :=
  ⟨⟨125501266, 301989888⟩, 25, [], 25⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125501266 301989888 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 109014 (mod 262144): B = 125584210 (mod 301989888), clock 25, endpoint 17901224 + 43046721 z. -/
def route392 : Chain :=
  ⟨⟨125584210, 301989888⟩, 25, [], 25⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125584210 301989888 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 109159 (mod 262144): B = 125751250 (mod 301989888), clock 25, endpoint 5975012 + 14348907 z. -/
def route393 : Chain :=
  ⟨⟨125751250, 301989888⟩, 25, [], 25⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125751250 301989888 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 109231 (mod 262144): B = 125834194 (mod 301989888), clock 25, endpoint 5978954 + 14348907 z. -/
def route394 : Chain :=
  ⟨⟨125834194, 301989888⟩, 25, [], 25⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125834194 301989888 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 109417 (mod 262144): B = 126048466 (mod 301989888), clock 25, endpoint 17967401 + 43046721 z. -/
def route395 : Chain :=
  ⟨⟨126048466, 301989888⟩, 25, [], 25⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126048466 301989888 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 109783 (mod 262144): B = 126470098 (mod 301989888), clock 25, endpoint 486742547 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨126470098, 301989888⟩, 25, [], 25⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126470098 301989888 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 110222 (mod 262144): B = 126975826 (mod 301989888), clock 25, endpoint 6033197 + 14348907 z. -/
def route397 : Chain :=
  ⟨⟨126975826, 301989888⟩, 25, [], 25⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126975826 301989888 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 110686 (mod 262144): B = 127510354 (mod 301989888), clock 25, endpoint 6058595 + 14348907 z. -/
def route398 : Chain :=
  ⟨⟨127510354, 301989888⟩, 25, [], 25⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127510354 301989888 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 110996 (mod 262144): B = 127867474 (mod 301989888), clock 25, endpoint 54680066 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨127867474, 301989888⟩, 25, [], 25⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127867474 301989888 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 112055 (mod 262144): B = 129087442 (mod 301989888), clock 25, endpoint 55201763 + 129140163 z. -/
def route400 : Chain :=
  ⟨⟨129087442, 301989888⟩, 25, [], 25⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129087442 301989888 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 112167 (mod 262144): B = 129216466 (mod 301989888), clock 25, endpoint 18418979 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨129216466, 301989888⟩, 25, [], 25⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129216466 301989888 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 112775 (mod 262144): B = 129916882 (mod 301989888), clock 25, endpoint 6172940 + 14348907 z. -/
def route402 : Chain :=
  ⟨⟨129916882, 301989888⟩, 25, [], 25⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129916882 301989888 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 113042 (mod 262144): B = 130224466 (mod 301989888), clock 25, endpoint 55687988 + 129140163 z. -/
def route403 : Chain :=
  ⟨⟨130224466, 301989888⟩, 25, [], 25⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130224466 301989888 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 113903 (mod 262144): B = 131216338 (mod 301989888), clock 25, endpoint 2078228 + 4782969 z. -/
def route404 : Chain :=
  ⟨⟨131216338, 301989888⟩, 25, [], 25⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131216338 301989888 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 114021 (mod 262144): B = 131352274 (mod 301989888), clock 25, endpoint 6241142 + 14348907 z. -/
def route405 : Chain :=
  ⟨⟨131352274, 301989888⟩, 25, [], 25⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131352274 301989888 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 114455 (mod 262144): B = 131852242 (mod 301989888), clock 25, endpoint 18794693 + 43046721 z. -/
def route406 : Chain :=
  ⟨⟨131852242, 301989888⟩, 25, [], 25⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131852242 301989888 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 114655 (mod 262144): B = 132082642 (mod 301989888), clock 25, endpoint 18827534 + 43046721 z. -/
def route407 : Chain :=
  ⟨⟨132082642, 301989888⟩, 25, [], 25⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132082642 301989888 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 115347 (mod 262144): B = 132879826 (mod 301989888), clock 25, endpoint 18941168 + 43046721 z. -/
def route408 : Chain :=
  ⟨⟨132879826, 301989888⟩, 25, [], 25⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132879826 301989888 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 115506 (mod 262144): B = 133062994 (mod 301989888), clock 25, endpoint 18967277 + 43046721 z. -/
def route409 : Chain :=
  ⟨⟨133062994, 301989888⟩, 25, [], 25⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133062994 301989888 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 115630 (mod 262144): B = 133205842 (mod 301989888), clock 25, endpoint 56962916 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨133205842, 301989888⟩, 25, [], 25⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133205842 301989888 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 115671 (mod 262144): B = 133253074 (mod 301989888), clock 25, endpoint 56983115 + 129140163 z. -/
def route411 : Chain :=
  ⟨⟨133253074, 301989888⟩, 25, [], 25⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133253074 301989888 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 116159 (mod 262144): B = 133815250 (mod 301989888), clock 25, endpoint 6358169 + 14348907 z. -/
def route412 : Chain :=
  ⟨⟨133815250, 301989888⟩, 25, [], 25⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133815250 301989888 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 116930 (mod 262144): B = 134703442 (mod 301989888), clock 25, endpoint 19201112 + 43046721 z. -/
def route413 : Chain :=
  ⟨⟨134703442, 301989888⟩, 25, [], 25⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134703442 301989888 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 117295 (mod 262144): B = 135123922 (mod 301989888), clock 25, endpoint 6420350 + 14348907 z. -/
def route414 : Chain :=
  ⟨⟨135123922, 301989888⟩, 25, [], 25⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135123922 301989888 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 117551 (mod 262144): B = 135418834 (mod 301989888), clock 25, endpoint 6434363 + 14348907 z. -/
def route415 : Chain :=
  ⟨⟨135418834, 301989888⟩, 25, [], 25⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135418834 301989888 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 117973 (mod 262144): B = 135904978 (mod 301989888), clock 25, endpoint 19372385 + 43046721 z. -/
def route416 : Chain :=
  ⟨⟨135904978, 301989888⟩, 25, [], 25⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135904978 301989888 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 118055 (mod 262144): B = 135999442 (mod 301989888), clock 25, endpoint 19385849 + 43046721 z. -/
def route417 : Chain :=
  ⟨⟨135999442, 301989888⟩, 25, [], 25⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135999442 301989888 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 118104 (mod 262144): B = 136055890 (mod 301989888), clock 25, endpoint 19393895 + 43046721 z. -/
def route418 : Chain :=
  ⟨⟨136055890, 301989888⟩, 25, [], 25⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136055890 301989888 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 118570 (mod 262144): B = 136592722 (mod 301989888), clock 25, endpoint 58411250 + 129140163 z. -/
def route419 : Chain :=
  ⟨⟨136592722, 301989888⟩, 25, [], 25⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136592722 301989888 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 118615 (mod 262144): B = 136644562 (mod 301989888), clock 25, endpoint 58433420 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨136644562, 301989888⟩, 25, [], 25⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136644562 301989888 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 119323 (mod 262144): B = 137460178 (mod 301989888), clock 25, endpoint 6531356 + 14348907 z. -/
def route421 : Chain :=
  ⟨⟨137460178, 301989888⟩, 25, [], 25⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137460178 301989888 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 119454 (mod 262144): B = 137611090 (mod 301989888), clock 25, endpoint 58846736 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨137611090, 301989888⟩, 25, [], 25⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137611090 301989888 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 119750 (mod 262144): B = 137952082 (mod 301989888), clock 25, endpoint 6554729 + 14348907 z. -/
def route423 : Chain :=
  ⟨⟨137952082, 301989888⟩, 25, [], 25⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137952082 301989888 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 119779 (mod 262144): B = 137985490 (mod 301989888), clock 25, endpoint 728480 + 1594323 z. -/
def route424 : Chain :=
  ⟨⟨137985490, 301989888⟩, 25, [], 25⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137985490 301989888 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 120133 (mod 262144): B = 138393298 (mod 301989888), clock 25, endpoint 2191898 + 4782969 z. -/
def route425 : Chain :=
  ⟨⟨138393298, 301989888⟩, 25, [], 25⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138393298 301989888 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 120389 (mod 262144): B = 138688210 (mod 301989888), clock 25, endpoint 2196569 + 4782969 z. -/
def route426 : Chain :=
  ⟨⟨138688210, 301989888⟩, 25, [], 25⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138688210 301989888 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 120793 (mod 262144): B = 139153618 (mod 301989888), clock 25, endpoint 2203940 + 4782969 z. -/
def route427 : Chain :=
  ⟨⟨139153618, 301989888⟩, 25, [], 25⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139153618 301989888 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 121262 (mod 262144): B = 139693906 (mod 301989888), clock 25, endpoint 59737412 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨139693906, 301989888⟩, 25, [], 25⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139693906 301989888 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 123781 (mod 262144): B = 142595794 (mod 301989888), clock 25, endpoint 6775373 + 14348907 z. -/
def route429 : Chain :=
  ⟨⟨142595794, 301989888⟩, 25, [], 25⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142595794 301989888 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 123864 (mod 262144): B = 142691410 (mod 301989888), clock 25, endpoint 61019237 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨142691410, 301989888⟩, 25, [], 25⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142691410 301989888 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 123999 (mod 262144): B = 142846930 (mod 301989888), clock 25, endpoint 20361914 + 43046721 z. -/
def route431 : Chain :=
  ⟨⟨142846930, 301989888⟩, 25, [], 25⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142846930 301989888 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 124216 (mod 262144): B = 143096914 (mod 301989888), clock 25, endpoint 20397548 + 43046721 z. -/
def route432 : Chain :=
  ⟨⟨143096914, 301989888⟩, 25, [], 25⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143096914 301989888 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 124664 (mod 262144): B = 143613010 (mod 301989888), clock 25, endpoint 20471114 + 43046721 z. -/
def route433 : Chain :=
  ⟨⟨143613010, 301989888⟩, 25, [], 25⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143613010 301989888 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 124734 (mod 262144): B = 143693650 (mod 301989888), clock 25, endpoint 6827537 + 14348907 z. -/
def route434 : Chain :=
  ⟨⟨143693650, 301989888⟩, 25, [], 25⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143693650 301989888 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 125287 (mod 262144): B = 144330706 (mod 301989888), clock 25, endpoint 20573417 + 43046721 z. -/
def route435 : Chain :=
  ⟨⟨144330706, 301989888⟩, 25, [], 25⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144330706 301989888 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 125382 (mod 262144): B = 144440146 (mod 301989888), clock 25, endpoint 6863006 + 14348907 z. -/
def route436 : Chain :=
  ⟨⟨144440146, 301989888⟩, 25, [], 25⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144440146 301989888 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 125779 (mod 262144): B = 144897490 (mod 301989888), clock 25, endpoint 20654210 + 43046721 z. -/
def route437 : Chain :=
  ⟨⟨144897490, 301989888⟩, 25, [], 25⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144897490 301989888 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 125975 (mod 262144): B = 145123282 (mod 301989888), clock 25, endpoint 20686394 + 43046721 z. -/
def route438 : Chain :=
  ⟨⟨145123282, 301989888⟩, 25, [], 25⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145123282 301989888 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 126202 (mod 262144): B = 145384786 (mod 301989888), clock 25, endpoint 20723669 + 43046721 z. -/
def route439 : Chain :=
  ⟨⟨145384786, 301989888⟩, 25, [], 25⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145384786 301989888 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 126730 (mod 262144): B = 145993042 (mod 301989888), clock 25, endpoint 2312264 + 4782969 z. -/
def route440 : Chain :=
  ⟨⟨145993042, 301989888⟩, 25, [], 25⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145993042 301989888 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 126886 (mod 262144): B = 146172754 (mod 301989888), clock 25, endpoint 20835989 + 43046721 z. -/
def route441 : Chain :=
  ⟨⟨146172754, 301989888⟩, 25, [], 25⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146172754 301989888 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 127370 (mod 262144): B = 146730322 (mod 301989888), clock 25, endpoint 62746400 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨146730322, 301989888⟩, 25, [], 25⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146730322 301989888 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 127448 (mod 262144): B = 146820178 (mod 301989888), clock 25, endpoint 20928275 + 43046721 z. -/
def route443 : Chain :=
  ⟨⟨146820178, 301989888⟩, 25, [], 25⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146820178 301989888 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 127923 (mod 262144): B = 147367378 (mod 301989888), clock 25, endpoint 7002092 + 14348907 z. -/
def route444 : Chain :=
  ⟨⟨147367378, 301989888⟩, 25, [], 25⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147367378 301989888 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 128277 (mod 262144): B = 147775186 (mod 301989888), clock 25, endpoint 7021469 + 14348907 z. -/
def route445 : Chain :=
  ⟨⟨147775186, 301989888⟩, 25, [], 25⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147775186 301989888 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 128581 (mod 262144): B = 148125394 (mod 301989888), clock 25, endpoint 7038110 + 14348907 z. -/
def route446 : Chain :=
  ⟨⟨148125394, 301989888⟩, 25, [], 25⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148125394 301989888 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 128616 (mod 262144): B = 148165714 (mod 301989888), clock 25, endpoint 63360218 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨148165714, 301989888⟩, 25, [], 25⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148165714 301989888 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 128622 (mod 262144): B = 148172626 (mod 301989888), clock 25, endpoint 21121058 + 43046721 z. -/
def route448 : Chain :=
  ⟨⟨148172626, 301989888⟩, 25, [], 25⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148172626 301989888 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 129151 (mod 262144): B = 148782034 (mod 301989888), clock 25, endpoint 21207926 + 43046721 z. -/
def route449 : Chain :=
  ⟨⟨148782034, 301989888⟩, 25, [], 25⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148782034 301989888 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 129182 (mod 262144): B = 148817746 (mod 301989888), clock 25, endpoint 63639047 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨148817746, 301989888⟩, 25, [], 25⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148817746 301989888 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 129253 (mod 262144): B = 148899538 (mod 301989888), clock 25, endpoint 21224675 + 43046721 z. -/
def route451 : Chain :=
  ⟨⟨148899538, 301989888⟩, 25, [], 25⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148899538 301989888 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 129279 (mod 262144): B = 148929490 (mod 301989888), clock 25, endpoint 7076315 + 14348907 z. -/
def route452 : Chain :=
  ⟨⟨148929490, 301989888⟩, 25, [], 25⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148929490 301989888 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 129918 (mod 262144): B = 149665618 (mod 301989888), clock 25, endpoint 2370431 + 4782969 z. -/
def route453 : Chain :=
  ⟨⟨149665618, 301989888⟩, 25, [], 25⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149665618 301989888 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 129955 (mod 262144): B = 149708242 (mod 301989888), clock 25, endpoint 2371106 + 4782969 z. -/
def route454 : Chain :=
  ⟨⟨149708242, 301989888⟩, 25, [], 25⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149708242 301989888 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 130431 (mod 262144): B = 150256594 (mod 301989888), clock 25, endpoint 2379791 + 4782969 z. -/
def route455 : Chain :=
  ⟨⟨150256594, 301989888⟩, 25, [], 25⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150256594 301989888 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 130495 (mod 262144): B = 150330322 (mod 301989888), clock 25, endpoint 21428624 + 43046721 z. -/
def route456 : Chain :=
  ⟨⟨150330322, 301989888⟩, 25, [], 25⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150330322 301989888 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 130954 (mod 262144): B = 150859090 (mod 301989888), clock 25, endpoint 21503996 + 43046721 z. -/
def route457 : Chain :=
  ⟨⟨150859090, 301989888⟩, 25, [], 25⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150859090 301989888 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 131175 (mod 262144): B = 151113682 (mod 301989888), clock 25, endpoint 21540287 + 43046721 z. -/
def route458 : Chain :=
  ⟨⟨151113682, 301989888⟩, 25, [], 25⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151113682 301989888 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 131347 (mod 262144): B = 151311826 (mod 301989888), clock 25, endpoint 2396504 + 4782969 z. -/
def route459 : Chain :=
  ⟨⟨151311826, 301989888⟩, 25, [], 25⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151311826 301989888 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 131406 (mod 262144): B = 151379794 (mod 301989888), clock 25, endpoint 21578219 + 43046721 z. -/
def route460 : Chain :=
  ⟨⟨151379794, 301989888⟩, 25, [], 25⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151379794 301989888 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 131429 (mod 262144): B = 151406290 (mod 301989888), clock 25, endpoint 7193999 + 14348907 z. -/
def route461 : Chain :=
  ⟨⟨151406290, 301989888⟩, 25, [], 25⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151406290 301989888 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 131672 (mod 262144): B = 151686226 (mod 301989888), clock 25, endpoint 21621899 + 43046721 z. -/
def route462 : Chain :=
  ⟨⟨151686226, 301989888⟩, 25, [], 25⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151686226 301989888 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 131735 (mod 262144): B = 151758802 (mod 301989888), clock 25, endpoint 64896734 + 129140163 z. -/
def route463 : Chain :=
  ⟨⟨151758802, 301989888⟩, 25, [], 25⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151758802 301989888 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 131824 (mod 262144): B = 151861330 (mod 301989888), clock 25, endpoint 2405207 + 4782969 z. -/
def route464 : Chain :=
  ⟨⟨151861330, 301989888⟩, 25, [], 25⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151861330 301989888 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 131847 (mod 262144): B = 151887826 (mod 301989888), clock 25, endpoint 21650636 + 43046721 z. -/
def route465 : Chain :=
  ⟨⟨151887826, 301989888⟩, 25, [], 25⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151887826 301989888 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 132165 (mod 262144): B = 152254162 (mod 301989888), clock 25, endpoint 803810 + 1594323 z. -/
def route466 : Chain :=
  ⟨⟨152254162, 301989888⟩, 25, [], 25⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152254162 301989888 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 132200 (mod 262144): B = 152294482 (mod 301989888), clock 25, endpoint 21708602 + 43046721 z. -/
def route467 : Chain :=
  ⟨⟨152294482, 301989888⟩, 25, [], 25⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152294482 301989888 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 132542 (mod 262144): B = 152688466 (mod 301989888), clock 25, endpoint 21764762 + 43046721 z. -/
def route468 : Chain :=
  ⟨⟨152688466, 301989888⟩, 25, [], 25⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152688466 301989888 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 132675 (mod 262144): B = 152841682 (mod 301989888), clock 25, endpoint 7262201 + 14348907 z. -/
def route469 : Chain :=
  ⟨⟨152841682, 301989888⟩, 25, [], 25⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152841682 301989888 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 133970 (mod 262144): B = 154333522 (mod 301989888), clock 25, endpoint 7333085 + 14348907 z. -/
def route470 : Chain :=
  ⟨⟨154333522, 301989888⟩, 25, [], 25⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154333522 301989888 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 134111 (mod 262144): B = 154495954 (mod 301989888), clock 25, endpoint 22022408 + 43046721 z. -/
def route471 : Chain :=
  ⟨⟨154495954, 301989888⟩, 25, [], 25⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154495954 301989888 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 134499 (mod 262144): B = 154942930 (mod 301989888), clock 25, endpoint 2454014 + 4782969 z. -/
def route472 : Chain :=
  ⟨⟨154942930, 301989888⟩, 25, [], 25⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154942930 301989888 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 134829 (mod 262144): B = 155323090 (mod 301989888), clock 25, endpoint 2460035 + 4782969 z. -/
def route473 : Chain :=
  ⟨⟨155323090, 301989888⟩, 25, [], 25⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155323090 301989888 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 135399 (mod 262144): B = 155979730 (mod 301989888), clock 25, endpoint 7411304 + 14348907 z. -/
def route474 : Chain :=
  ⟨⟨155979730, 301989888⟩, 25, [], 25⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155979730 301989888 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 135630 (mod 262144): B = 156245842 (mod 301989888), clock 25, endpoint 22271843 + 43046721 z. -/
def route475 : Chain :=
  ⟨⟨156245842, 301989888⟩, 25, [], 25⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156245842 301989888 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 135655 (mod 262144): B = 156274642 (mod 301989888), clock 25, endpoint 7425317 + 14348907 z. -/
def route476 : Chain :=
  ⟨⟨156274642, 301989888⟩, 25, [], 25⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156274642 301989888 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 135816 (mod 262144): B = 156460114 (mod 301989888), clock 25, endpoint 22302386 + 43046721 z. -/
def route477 : Chain :=
  ⟨⟨156460114, 301989888⟩, 25, [], 25⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156460114 301989888 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 136536 (mod 262144): B = 157289554 (mod 301989888), clock 25, endpoint 67261853 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨157289554, 301989888⟩, 25, [], 25⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157289554 301989888 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 136926 (mod 262144): B = 157738834 (mod 301989888), clock 25, endpoint 7494887 + 14348907 z. -/
def route479 : Chain :=
  ⟨⟨157738834, 301989888⟩, 25, [], 25⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157738834 301989888 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 137030 (mod 262144): B = 157858642 (mod 301989888), clock 25, endpoint 22501739 + 43046721 z. -/
def route480 : Chain :=
  ⟨⟨157858642, 301989888⟩, 25, [], 25⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157858642 301989888 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 137231 (mod 262144): B = 158090194 (mod 301989888), clock 25, endpoint 7511582 + 14348907 z. -/
def route481 : Chain :=
  ⟨⟨158090194, 301989888⟩, 25, [], 25⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158090194 301989888 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 137336 (mod 262144): B = 158211154 (mod 301989888), clock 25, endpoint 22551986 + 43046721 z. -/
def route482 : Chain :=
  ⟨⟨158211154, 301989888⟩, 25, [], 25⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158211154 301989888 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 137879 (mod 262144): B = 158836690 (mod 301989888), clock 25, endpoint 7547051 + 14348907 z. -/
def route483 : Chain :=
  ⟨⟨158836690, 301989888⟩, 25, [], 25⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158836690 301989888 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 137966 (mod 262144): B = 158936914 (mod 301989888), clock 25, endpoint 22655438 + 43046721 z. -/
def route484 : Chain :=
  ⟨⟨158936914, 301989888⟩, 25, [], 25⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158936914 301989888 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 138099 (mod 262144): B = 159090130 (mod 301989888), clock 25, endpoint 7559093 + 14348907 z. -/
def route485 : Chain :=
  ⟨⟨159090130, 301989888⟩, 25, [], 25⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159090130 301989888 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 138232 (mod 262144): B = 159243346 (mod 301989888), clock 25, endpoint 22699118 + 43046721 z. -/
def route486 : Chain :=
  ⟨⟨159243346, 301989888⟩, 25, [], 25⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159243346 301989888 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 138344 (mod 262144): B = 159372370 (mod 301989888), clock 25, endpoint 68152529 + 129140163 z. -/
def route487 : Chain :=
  ⟨⟨159372370, 301989888⟩, 25, [], 25⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159372370 301989888 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 138407 (mod 262144): B = 159444946 (mod 301989888), clock 25, endpoint 22727855 + 43046721 z. -/
def route488 : Chain :=
  ⟨⟨159444946, 301989888⟩, 25, [], 25⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159444946 301989888 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 138623 (mod 262144): B = 159693778 (mod 301989888), clock 25, endpoint 7587776 + 14348907 z. -/
def route489 : Chain :=
  ⟨⟨159693778, 301989888⟩, 25, [], 25⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159693778 301989888 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 138859 (mod 262144): B = 159965650 (mod 301989888), clock 25, endpoint 2533565 + 4782969 z. -/
def route490 : Chain :=
  ⟨⟨159965650, 301989888⟩, 25, [], 25⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159965650 301989888 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 139129 (mod 262144): B = 160276690 (mod 301989888), clock 25, endpoint 846164 + 1594323 z. -/
def route491 : Chain :=
  ⟨⟨160276690, 301989888⟩, 25, [], 25⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160276690 301989888 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 139227 (mod 262144): B = 160389586 (mod 301989888), clock 25, endpoint 2540279 + 4782969 z. -/
def route492 : Chain :=
  ⟨⟨160389586, 301989888⟩, 25, [], 25⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160389586 301989888 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 139250 (mod 262144): B = 160416082 (mod 301989888), clock 25, endpoint 22866284 + 43046721 z. -/
def route493 : Chain :=
  ⟨⟨160416082, 301989888⟩, 25, [], 25⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160416082 301989888 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 139539 (mod 262144): B = 160749010 (mod 301989888), clock 25, endpoint 7637915 + 14348907 z. -/
def route494 : Chain :=
  ⟨⟨160749010, 301989888⟩, 25, [], 25⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160749010 301989888 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 139694 (mod 262144): B = 160927570 (mod 301989888), clock 25, endpoint 206452739 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨160927570, 301989888⟩, 25, [], 25⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160927570 301989888 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 139881 (mod 262144): B = 161142994 (mod 301989888), clock 25, endpoint 22969901 + 43046721 z. -/
def route496 : Chain :=
  ⟨⟨161142994, 301989888⟩, 25, [], 25⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161142994 301989888 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 140053 (mod 262144): B = 161341138 (mod 301989888), clock 25, endpoint 7666049 + 14348907 z. -/
def route497 : Chain :=
  ⟨⟨161341138, 301989888⟩, 25, [], 25⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161341138 301989888 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 140530 (mod 262144): B = 161890642 (mod 301989888), clock 25, endpoint 7692158 + 14348907 z. -/
def route498 : Chain :=
  ⟨⟨161890642, 301989888⟩, 25, [], 25⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161890642 301989888 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 141119 (mod 262144): B = 162569170 (mod 301989888), clock 25, endpoint 23173193 + 43046721 z. -/
def route499 : Chain :=
  ⟨⟨162569170, 301989888⟩, 25, [], 25⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162569170 301989888 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 141177 (mod 262144): B = 162635986 (mod 301989888), clock 25, endpoint 858620 + 1594323 z. -/
def route500 : Chain :=
  ⟨⟨162635986, 301989888⟩, 25, [], 25⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162635986 301989888 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 142142 (mod 262144): B = 163747666 (mod 301989888), clock 25, endpoint 7780394 + 14348907 z. -/
def route501 : Chain :=
  ⟨⟨163747666, 301989888⟩, 25, [], 25⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163747666 301989888 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 142190 (mod 262144): B = 163802962 (mod 301989888), clock 25, endpoint 23349062 + 43046721 z. -/
def route502 : Chain :=
  ⟨⟨163802962, 301989888⟩, 25, [], 25⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163802962 301989888 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 142342 (mod 262144): B = 163978066 (mod 301989888), clock 25, endpoint 2597114 + 4782969 z. -/
def route503 : Chain :=
  ⟨⟨163978066, 301989888⟩, 25, [], 25⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163978066 301989888 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 142415 (mod 262144): B = 164062162 (mod 301989888), clock 25, endpoint 2598446 + 4782969 z. -/
def route504 : Chain :=
  ⟨⟨164062162, 301989888⟩, 25, [], 25⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164062162 301989888 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 142446 (mod 262144): B = 164097874 (mod 301989888), clock 25, endpoint 70173299 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨164097874, 301989888⟩, 25, [], 25⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164097874 301989888 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 142691 (mod 262144): B = 164380114 (mod 301989888), clock 25, endpoint 7810445 + 14348907 z. -/
def route506 : Chain :=
  ⟨⟨164380114, 301989888⟩, 25, [], 25⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164380114 301989888 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 143096 (mod 262144): B = 164846674 (mod 301989888), clock 25, endpoint 70493510 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨164846674, 301989888⟩, 25, [], 25⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164846674 301989888 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 143189 (mod 262144): B = 164953810 (mod 301989888), clock 25, endpoint 7837703 + 14348907 z. -/
def route508 : Chain :=
  ⟨⟨164953810, 301989888⟩, 25, [], 25⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164953810 301989888 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 143193 (mod 262144): B = 164958418 (mod 301989888), clock 25, endpoint 7837922 + 14348907 z. -/
def route509 : Chain :=
  ⟨⟨164958418, 301989888⟩, 25, [], 25⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164958418 301989888 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 143615 (mod 262144): B = 165444562 (mod 301989888), clock 25, endpoint 23583062 + 43046721 z. -/
def route510 : Chain :=
  ⟨⟨165444562, 301989888⟩, 25, [], 25⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165444562 301989888 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 143843 (mod 262144): B = 165707218 (mod 301989888), clock 25, endpoint 2624501 + 4782969 z. -/
def route511 : Chain :=
  ⟨⟨165707218, 301989888⟩, 25, [], 25⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165707218 301989888 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 144211 (mod 262144): B = 166131154 (mod 301989888), clock 25, endpoint 2631215 + 4782969 z. -/
def route512 : Chain :=
  ⟨⟨166131154, 301989888⟩, 25, [], 25⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166131154 301989888 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 144519 (mod 262144): B = 166485970 (mod 301989888), clock 25, endpoint 23731508 + 43046721 z. -/
def route513 : Chain :=
  ⟨⟨166485970, 301989888⟩, 25, [], 25⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166485970 301989888 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 145415 (mod 262144): B = 167518162 (mod 301989888), clock 25, endpoint 23878640 + 43046721 z. -/
def route514 : Chain :=
  ⟨⟨167518162, 301989888⟩, 25, [], 25⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167518162 301989888 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 145716 (mod 262144): B = 167864914 (mod 301989888), clock 25, endpoint 23928068 + 43046721 z. -/
def route515 : Chain :=
  ⟨⟨167864914, 301989888⟩, 25, [], 25⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167864914 301989888 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 145814 (mod 262144): B = 167977810 (mod 301989888), clock 25, endpoint 23944160 + 43046721 z. -/
def route516 : Chain :=
  ⟨⟨167977810, 301989888⟩, 25, [], 25⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167977810 301989888 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 145938 (mod 262144): B = 168120658 (mod 301989888), clock 25, endpoint 71893565 + 129140163 z. -/
def route517 : Chain :=
  ⟨⟨168120658, 301989888⟩, 25, [], 25⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168120658 301989888 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 146106 (mod 262144): B = 168314194 (mod 301989888), clock 25, endpoint 23992109 + 43046721 z. -/
def route518 : Chain :=
  ⟨⟨168314194, 301989888⟩, 25, [], 25⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168314194 301989888 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 146821 (mod 262144): B = 169137874 (mod 301989888), clock 25, endpoint 8036507 + 14348907 z. -/
def route519 : Chain :=
  ⟨⟨169137874, 301989888⟩, 25, [], 25⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169137874 301989888 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 147284 (mod 262144): B = 169671250 (mod 301989888), clock 25, endpoint 24185549 + 43046721 z. -/
def route520 : Chain :=
  ⟨⟨169671250, 301989888⟩, 25, [], 25⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169671250 301989888 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 147371 (mod 262144): B = 169771474 (mod 301989888), clock 25, endpoint 8066612 + 14348907 z. -/
def route521 : Chain :=
  ⟨⟨169771474, 301989888⟩, 25, [], 25⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169771474 301989888 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 147603 (mod 262144): B = 170038738 (mod 301989888), clock 25, endpoint 8079311 + 14348907 z. -/
def route522 : Chain :=
  ⟨⟨170038738, 301989888⟩, 25, [], 25⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170038738 301989888 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 147774 (mod 262144): B = 170235730 (mod 301989888), clock 25, endpoint 8088671 + 14348907 z. -/
def route523 : Chain :=
  ⟨⟨170235730, 301989888⟩, 25, [], 25⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170235730 301989888 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 147859 (mod 262144): B = 170333650 (mod 301989888), clock 25, endpoint 8093324 + 14348907 z. -/
def route524 : Chain :=
  ⟨⟨170333650, 301989888⟩, 25, [], 25⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170333650 301989888 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 147951 (mod 262144): B = 170439634 (mod 301989888), clock 25, endpoint 24295079 + 43046721 z. -/
def route525 : Chain :=
  ⟨⟨170439634, 301989888⟩, 25, [], 25⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170439634 301989888 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 148079 (mod 262144): B = 170587090 (mod 301989888), clock 25, endpoint 8105366 + 14348907 z. -/
def route526 : Chain :=
  ⟨⟨170587090, 301989888⟩, 25, [], 25⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170587090 301989888 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 148709 (mod 262144): B = 171312850 (mod 301989888), clock 25, endpoint 24419549 + 43046721 z. -/
def route527 : Chain :=
  ⟨⟨171312850, 301989888⟩, 25, [], 25⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171312850 301989888 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 149130 (mod 262144): B = 171797842 (mod 301989888), clock 25, endpoint 8162894 + 14348907 z. -/
def route528 : Chain :=
  ⟨⟨171797842, 301989888⟩, 25, [], 25⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171797842 301989888 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 149423 (mod 262144): B = 172135378 (mod 301989888), clock 25, endpoint 8178932 + 14348907 z. -/
def route529 : Chain :=
  ⟨⟨172135378, 301989888⟩, 25, [], 25⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172135378 301989888 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 149525 (mod 262144): B = 172252882 (mod 301989888), clock 25, endpoint 2728172 + 4782969 z. -/
def route530 : Chain :=
  ⟨⟨172252882, 301989888⟩, 25, [], 25⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172252882 301989888 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 149762 (mod 262144): B = 172525906 (mod 301989888), clock 25, endpoint 73777385 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨172525906, 301989888⟩, 25, [], 25⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172525906 301989888 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 150279 (mod 262144): B = 173121490 (mod 301989888), clock 25, endpoint 74032076 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨173121490, 301989888⟩, 25, [], 25⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173121490 301989888 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 150351 (mod 262144): B = 173204434 (mod 301989888), clock 25, endpoint 8229728 + 14348907 z. -/
def route533 : Chain :=
  ⟨⟨173204434, 301989888⟩, 25, [], 25⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173204434 301989888 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 151079 (mod 262144): B = 174043090 (mod 301989888), clock 25, endpoint 24808727 + 43046721 z. -/
def route534 : Chain :=
  ⟨⟨174043090, 301989888⟩, 25, [], 25⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174043090 301989888 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 151570 (mod 262144): B = 174608722 (mod 301989888), clock 25, endpoint 74668061 + 129140163 z. -/
def route535 : Chain :=
  ⟨⟨174608722, 301989888⟩, 25, [], 25⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174608722 301989888 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 151928 (mod 262144): B = 175021138 (mod 301989888), clock 25, endpoint 74844425 + 129140163 z. -/
def route536 : Chain :=
  ⟨⟨175021138, 301989888⟩, 25, [], 25⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175021138 301989888 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 151975 (mod 262144): B = 175075282 (mod 301989888), clock 25, endpoint 24955859 + 43046721 z. -/
def route537 : Chain :=
  ⟨⟨175075282, 301989888⟩, 25, [], 25⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175075282 301989888 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 152215 (mod 262144): B = 175351762 (mod 301989888), clock 25, endpoint 24995270 + 43046721 z. -/
def route538 : Chain :=
  ⟨⟨175351762, 301989888⟩, 25, [], 25⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175351762 301989888 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 152231 (mod 262144): B = 175370194 (mod 301989888), clock 25, endpoint 74993690 + 129140163 z. -/
def route539 : Chain :=
  ⟨⟨175370194, 301989888⟩, 25, [], 25⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175370194 301989888 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 152423 (mod 262144): B = 175591378 (mod 301989888), clock 25, endpoint 225264827 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨175591378, 301989888⟩, 25, [], 25⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175591378 301989888 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 152435 (mod 262144): B = 175605202 (mod 301989888), clock 25, endpoint 25031396 + 43046721 z. -/
def route541 : Chain :=
  ⟨⟨175605202, 301989888⟩, 25, [], 25⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175605202 301989888 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 152549 (mod 262144): B = 175736530 (mod 301989888), clock 25, endpoint 25050116 + 43046721 z. -/
def route542 : Chain :=
  ⟨⟨175736530, 301989888⟩, 25, [], 25⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175736530 301989888 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 152575 (mod 262144): B = 175766482 (mod 301989888), clock 25, endpoint 8351462 + 14348907 z. -/
def route543 : Chain :=
  ⟨⟨175766482, 301989888⟩, 25, [], 25⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175766482 301989888 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 153346 (mod 262144): B = 176654674 (mod 301989888), clock 25, endpoint 25180991 + 43046721 z. -/
def route544 : Chain :=
  ⟨⟨176654674, 301989888⟩, 25, [], 25⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176654674 301989888 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 153439 (mod 262144): B = 176761810 (mod 301989888), clock 25, endpoint 75588788 + 129140163 z. -/
def route545 : Chain :=
  ⟨⟨176761810, 301989888⟩, 25, [], 25⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176761810 301989888 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 153779 (mod 262144): B = 177153490 (mod 301989888), clock 25, endpoint 227268848 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨177153490, 301989888⟩, 25, [], 25⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177153490 301989888 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 154136 (mod 262144): B = 177564754 (mod 301989888), clock 25, endpoint 25310717 + 43046721 z. -/
def route547 : Chain :=
  ⟨⟨177564754, 301989888⟩, 25, [], 25⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177564754 301989888 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 154878 (mod 262144): B = 178419538 (mod 301989888), clock 25, endpoint 25432562 + 43046721 z. -/
def route548 : Chain :=
  ⟨⟨178419538, 301989888⟩, 25, [], 25⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178419538 301989888 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 155082 (mod 262144): B = 178654546 (mod 301989888), clock 25, endpoint 25466060 + 43046721 z. -/
def route549 : Chain :=
  ⟨⟨178654546, 301989888⟩, 25, [], 25⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178654546 301989888 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 155391 (mod 262144): B = 179010514 (mod 301989888), clock 25, endpoint 25516802 + 43046721 z. -/
def route550 : Chain :=
  ⟨⟨179010514, 301989888⟩, 25, [], 25⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179010514 301989888 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 155462 (mod 262144): B = 179092306 (mod 301989888), clock 25, endpoint 2836496 + 4782969 z. -/
def route551 : Chain :=
  ⟨⟨179092306, 301989888⟩, 25, [], 25⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179092306 301989888 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 155568 (mod 262144): B = 179214418 (mod 301989888), clock 25, endpoint 8515289 + 14348907 z. -/
def route552 : Chain :=
  ⟨⟨179214418, 301989888⟩, 25, [], 25⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179214418 301989888 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 155861 (mod 262144): B = 179551954 (mod 301989888), clock 25, endpoint 8531327 + 14348907 z. -/
def route553 : Chain :=
  ⟨⟨179551954, 301989888⟩, 25, [], 25⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179551954 301989888 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 155973 (mod 262144): B = 179680978 (mod 301989888), clock 25, endpoint 2845820 + 4782969 z. -/
def route554 : Chain :=
  ⟨⟨179680978, 301989888⟩, 25, [], 25⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179680978 301989888 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 155995 (mod 262144): B = 179706322 (mod 301989888), clock 25, endpoint 8538662 + 14348907 z. -/
def route555 : Chain :=
  ⟨⟨179706322, 301989888⟩, 25, [], 25⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179706322 301989888 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 156058 (mod 262144): B = 179778898 (mod 301989888), clock 25, endpoint 25626329 + 43046721 z. -/
def route556 : Chain :=
  ⟨⟨179778898, 301989888⟩, 25, [], 25⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179778898 301989888 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 156911 (mod 262144): B = 180761554 (mod 301989888), clock 25, endpoint 8588801 + 14348907 z. -/
def route557 : Chain :=
  ⟨⟨180761554, 301989888⟩, 25, [], 25⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180761554 301989888 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 156913 (mod 262144): B = 180763858 (mod 301989888), clock 25, endpoint 25766729 + 43046721 z. -/
def route558 : Chain :=
  ⟨⟨180763858, 301989888⟩, 25, [], 25⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180763858 301989888 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 156967 (mod 262144): B = 180826066 (mod 301989888), clock 25, endpoint 25775597 + 43046721 z. -/
def route559 : Chain :=
  ⟨⟨180826066, 301989888⟩, 25, [], 25⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180826066 301989888 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 157016 (mod 262144): B = 180882514 (mod 301989888), clock 25, endpoint 25783643 + 43046721 z. -/
def route560 : Chain :=
  ⟨⟨180882514, 301989888⟩, 25, [], 25⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180882514 301989888 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 157278 (mod 262144): B = 181184338 (mod 301989888), clock 25, endpoint 8608889 + 14348907 z. -/
def route561 : Chain :=
  ⟨⟨181184338, 301989888⟩, 25, [], 25⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181184338 301989888 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 157563 (mod 262144): B = 181512658 (mod 301989888), clock 25, endpoint 958277 + 1594323 z. -/
def route562 : Chain :=
  ⟨⟨181512658, 301989888⟩, 25, [], 25⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181512658 301989888 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 157669 (mod 262144): B = 181634770 (mod 301989888), clock 25, endpoint 8630291 + 14348907 z. -/
def route563 : Chain :=
  ⟨⟨181634770, 301989888⟩, 25, [], 25⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181634770 301989888 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 158072 (mod 262144): B = 182099026 (mod 301989888), clock 25, endpoint 8652350 + 14348907 z. -/
def route564 : Chain :=
  ⟨⟨182099026, 301989888⟩, 25, [], 25⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182099026 301989888 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 158084 (mod 262144): B = 182112850 (mod 301989888), clock 25, endpoint 8653007 + 14348907 z. -/
def route565 : Chain :=
  ⟨⟨182112850, 301989888⟩, 25, [], 25⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182112850 301989888 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 158136 (mod 262144): B = 182172754 (mod 301989888), clock 25, endpoint 25967558 + 43046721 z. -/
def route566 : Chain :=
  ⟨⟨182172754, 301989888⟩, 25, [], 25⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182172754 301989888 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 158231 (mod 262144): B = 182282194 (mod 301989888), clock 25, endpoint 8661053 + 14348907 z. -/
def route567 : Chain :=
  ⟨⟨182282194, 301989888⟩, 25, [], 25⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182282194 301989888 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 158487 (mod 262144): B = 182577106 (mod 301989888), clock 25, endpoint 8675066 + 14348907 z. -/
def route568 : Chain :=
  ⟨⟨182577106, 301989888⟩, 25, [], 25⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182577106 301989888 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 158930 (mod 262144): B = 183087442 (mod 301989888), clock 25, endpoint 26097941 + 43046721 z. -/
def route569 : Chain :=
  ⟨⟨183087442, 301989888⟩, 25, [], 25⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183087442 301989888 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 159111 (mod 262144): B = 183295954 (mod 301989888), clock 25, endpoint 78382991 + 129140163 z. -/
def route570 : Chain :=
  ⟨⟨183295954, 301989888⟩, 25, [], 25⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183295954 301989888 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 159131 (mod 262144): B = 183318994 (mod 301989888), clock 25, endpoint 8710316 + 14348907 z. -/
def route571 : Chain :=
  ⟨⟨183318994, 301989888⟩, 25, [], 25⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183318994 301989888 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 159337 (mod 262144): B = 183556306 (mod 301989888), clock 25, endpoint 26164775 + 43046721 z. -/
def route572 : Chain :=
  ⟨⟨183556306, 301989888⟩, 25, [], 25⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183556306 301989888 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 159493 (mod 262144): B = 183736018 (mod 301989888), clock 25, endpoint 2910044 + 4782969 z. -/
def route573 : Chain :=
  ⟨⟨183736018, 301989888⟩, 25, [], 25⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183736018 301989888 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 159895 (mod 262144): B = 184199122 (mod 301989888), clock 25, endpoint 26256404 + 43046721 z. -/
def route574 : Chain :=
  ⟨⟨184199122, 301989888⟩, 25, [], 25⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184199122 301989888 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 160130 (mod 262144): B = 184469842 (mod 301989888), clock 25, endpoint 26294993 + 43046721 z. -/
def route575 : Chain :=
  ⟨⟨184469842, 301989888⟩, 25, [], 25⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184469842 301989888 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 160286 (mod 262144): B = 184649554 (mod 301989888), clock 25, endpoint 26320610 + 43046721 z. -/
def route576 : Chain :=
  ⟨⟨184649554, 301989888⟩, 25, [], 25⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184649554 301989888 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 160894 (mod 262144): B = 185349970 (mod 301989888), clock 25, endpoint 8806817 + 14348907 z. -/
def route577 : Chain :=
  ⟨⟨185349970, 301989888⟩, 25, [], 25⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185349970 301989888 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 161027 (mod 262144): B = 185503186 (mod 301989888), clock 25, endpoint 26442290 + 43046721 z. -/
def route578 : Chain :=
  ⟨⟨185503186, 301989888⟩, 25, [], 25⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185503186 301989888 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 161242 (mod 262144): B = 185750866 (mod 301989888), clock 25, endpoint 79432784 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨185750866, 301989888⟩, 25, [], 25⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185750866 301989888 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 161714 (mod 262144): B = 186294610 (mod 301989888), clock 25, endpoint 26555102 + 43046721 z. -/
def route580 : Chain :=
  ⟨⟨186294610, 301989888⟩, 25, [], 25⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186294610 301989888 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 162095 (mod 262144): B = 186733522 (mod 301989888), clock 25, endpoint 2957519 + 4782969 z. -/
def route581 : Chain :=
  ⟨⟨186733522, 301989888⟩, 25, [], 25⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186733522 301989888 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 162774 (mod 262144): B = 187515730 (mod 301989888), clock 25, endpoint 26729165 + 43046721 z. -/
def route582 : Chain :=
  ⟨⟨187515730, 301989888⟩, 25, [], 25⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187515730 301989888 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 163576 (mod 262144): B = 188439634 (mod 301989888), clock 25, endpoint 26860862 + 43046721 z. -/
def route583 : Chain :=
  ⟨⟨188439634, 301989888⟩, 25, [], 25⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188439634 301989888 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 163598 (mod 262144): B = 188464978 (mod 301989888), clock 25, endpoint 2984942 + 4782969 z. -/
def route584 : Chain :=
  ⟨⟨188464978, 301989888⟩, 25, [], 25⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188464978 301989888 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 163697 (mod 262144): B = 188579026 (mod 301989888), clock 25, endpoint 26880731 + 43046721 z. -/
def route585 : Chain :=
  ⟨⟨188579026, 301989888⟩, 25, [], 25⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188579026 301989888 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 164119 (mod 262144): B = 189065170 (mod 301989888), clock 25, endpoint 8983343 + 14348907 z. -/
def route586 : Chain :=
  ⟨⟨189065170, 301989888⟩, 25, [], 25⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189065170 301989888 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 164199 (mod 262144): B = 189157330 (mod 301989888), clock 25, endpoint 26963165 + 43046721 z. -/
def route587 : Chain :=
  ⟨⟨189157330, 301989888⟩, 25, [], 25⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189157330 301989888 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 164229 (mod 262144): B = 189191890 (mod 301989888), clock 25, endpoint 8989364 + 14348907 z. -/
def route588 : Chain :=
  ⟨⟨189191890, 301989888⟩, 25, [], 25⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189191890 301989888 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 164238 (mod 262144): B = 189202258 (mod 301989888), clock 25, endpoint 80908706 + 129140163 z. -/
def route589 : Chain :=
  ⟨⟨189202258, 301989888⟩, 25, [], 25⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189202258 301989888 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 164278 (mod 262144): B = 189248338 (mod 301989888), clock 25, endpoint 8992046 + 14348907 z. -/
def route590 : Chain :=
  ⟨⟨189248338, 301989888⟩, 25, [], 25⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189248338 301989888 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 164719 (mod 262144): B = 189756370 (mod 301989888), clock 25, endpoint 27048554 + 43046721 z. -/
def route591 : Chain :=
  ⟨⟨189756370, 301989888⟩, 25, [], 25⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189756370 301989888 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 165247 (mod 262144): B = 190364626 (mod 301989888), clock 25, endpoint 3015029 + 4782969 z. -/
def route592 : Chain :=
  ⟨⟨190364626, 301989888⟩, 25, [], 25⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190364626 301989888 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 165255 (mod 262144): B = 190373842 (mod 301989888), clock 25, endpoint 9045524 + 14348907 z. -/
def route593 : Chain :=
  ⟨⟨190373842, 301989888⟩, 25, [], 25⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190373842 301989888 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 165555 (mod 262144): B = 190719442 (mod 301989888), clock 25, endpoint 27185834 + 43046721 z. -/
def route594 : Chain :=
  ⟨⟨190719442, 301989888⟩, 25, [], 25⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190719442 301989888 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 165938 (mod 262144): B = 191160658 (mod 301989888), clock 25, endpoint 27248726 + 43046721 z. -/
def route595 : Chain :=
  ⟨⟨191160658, 301989888⟩, 25, [], 25⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191160658 301989888 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 166174 (mod 262144): B = 191432530 (mod 301989888), clock 25, endpoint 27287480 + 43046721 z. -/
def route596 : Chain :=
  ⟨⟨191432530, 301989888⟩, 25, [], 25⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191432530 301989888 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 166257 (mod 262144): B = 191528146 (mod 301989888), clock 25, endpoint 9100370 + 14348907 z. -/
def route597 : Chain :=
  ⟨⟨191528146, 301989888⟩, 25, [], 25⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191528146 301989888 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 166383 (mod 262144): B = 191673298 (mod 301989888), clock 25, endpoint 3035756 + 4782969 z. -/
def route598 : Chain :=
  ⟨⟨191673298, 301989888⟩, 25, [], 25⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191673298 301989888 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 166489 (mod 262144): B = 191795410 (mod 301989888), clock 25, endpoint 9113069 + 14348907 z. -/
def route599 : Chain :=
  ⟨⟨191795410, 301989888⟩, 25, [], 25⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191795410 301989888 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 166713 (mod 262144): B = 192053458 (mod 301989888), clock 25, endpoint 3041777 + 4782969 z. -/
def route600 : Chain :=
  ⟨⟨192053458, 301989888⟩, 25, [], 25⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192053458 301989888 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 166964 (mod 262144): B = 192342610 (mod 301989888), clock 25, endpoint 27417206 + 43046721 z. -/
def route601 : Chain :=
  ⟨⟨192342610, 301989888⟩, 25, [], 25⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192342610 301989888 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 167257 (mod 262144): B = 192680146 (mod 301989888), clock 25, endpoint 27465320 + 43046721 z. -/
def route602 : Chain :=
  ⟨⟨192680146, 301989888⟩, 25, [], 25⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192680146 301989888 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 167685 (mod 262144): B = 193173202 (mod 301989888), clock 25, endpoint 9178535 + 14348907 z. -/
def route603 : Chain :=
  ⟨⟨193173202, 301989888⟩, 25, [], 25⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193173202 301989888 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 167759 (mod 262144): B = 193258450 (mod 301989888), clock 25, endpoint 9182585 + 14348907 z. -/
def route604 : Chain :=
  ⟨⟨193258450, 301989888⟩, 25, [], 25⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193258450 301989888 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 167784 (mod 262144): B = 193287250 (mod 301989888), clock 25, endpoint 9183953 + 14348907 z. -/
def route605 : Chain :=
  ⟨⟨193287250, 301989888⟩, 25, [], 25⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193287250 301989888 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 167822 (mod 262144): B = 193331026 (mod 301989888), clock 25, endpoint 27558098 + 43046721 z. -/
def route606 : Chain :=
  ⟨⟨193331026, 301989888⟩, 25, [], 25⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193331026 301989888 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 168274 (mod 262144): B = 193851730 (mod 301989888), clock 25, endpoint 27632321 + 43046721 z. -/
def route607 : Chain :=
  ⟨⟨193851730, 301989888⟩, 25, [], 25⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193851730 301989888 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 169315 (mod 262144): B = 195050962 (mod 301989888), clock 25, endpoint 3089252 + 4782969 z. -/
def route608 : Chain :=
  ⟨⟨195050962, 301989888⟩, 25, [], 25⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195050962 301989888 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 169399 (mod 262144): B = 195147730 (mod 301989888), clock 25, endpoint 27817058 + 43046721 z. -/
def route609 : Chain :=
  ⟨⟨195147730, 301989888⟩, 25, [], 25⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195147730 301989888 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 169443 (mod 262144): B = 195198418 (mod 301989888), clock 25, endpoint 9274763 + 14348907 z. -/
def route610 : Chain :=
  ⟨⟨195198418, 301989888⟩, 25, [], 25⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195198418 301989888 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 169445 (mod 262144): B = 195200722 (mod 301989888), clock 25, endpoint 9274871 + 14348907 z. -/
def route611 : Chain :=
  ⟨⟨195200722, 301989888⟩, 25, [], 25⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195200722 301989888 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 170002 (mod 262144): B = 195842386 (mod 301989888), clock 25, endpoint 251244686 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨195842386, 301989888⟩, 25, [], 25⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195842386 301989888 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 170033 (mod 262144): B = 195878098 (mod 301989888), clock 25, endpoint 27921167 + 43046721 z. -/
def route613 : Chain :=
  ⟨⟨195878098, 301989888⟩, 25, [], 25⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195878098 301989888 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 170087 (mod 262144): B = 195940306 (mod 301989888), clock 25, endpoint 27930035 + 43046721 z. -/
def route614 : Chain :=
  ⟨⟨195940306, 301989888⟩, 25, [], 25⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195940306 301989888 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 170413 (mod 262144): B = 196315858 (mod 301989888), clock 25, endpoint 3109286 + 4782969 z. -/
def route615 : Chain :=
  ⟨⟨196315858, 301989888⟩, 25, [], 25⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196315858 301989888 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 170759 (mod 262144): B = 196714450 (mod 301989888), clock 25, endpoint 28040384 + 43046721 z. -/
def route616 : Chain :=
  ⟨⟨196714450, 301989888⟩, 25, [], 25⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196714450 301989888 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 170967 (mod 262144): B = 196954066 (mod 301989888), clock 25, endpoint 252670853 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨196954066, 301989888⟩, 25, [], 25⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196954066 301989888 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 170986 (mod 262144): B = 196975954 (mod 301989888), clock 25, endpoint 28077659 + 43046721 z. -/
def route618 : Chain :=
  ⟨⟨196975954, 301989888⟩, 25, [], 25⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196975954 301989888 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 171522 (mod 262144): B = 197593426 (mod 301989888), clock 25, endpoint 9388559 + 14348907 z. -/
def route619 : Chain :=
  ⟨⟨197593426, 301989888⟩, 25, [], 25⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197593426 301989888 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 172005 (mod 262144): B = 198149842 (mod 301989888), clock 25, endpoint 28244990 + 43046721 z. -/
def route620 : Chain :=
  ⟨⟨198149842, 301989888⟩, 25, [], 25⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198149842 301989888 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 172498 (mod 262144): B = 198717778 (mod 301989888), clock 25, endpoint 28325945 + 43046721 z. -/
def route621 : Chain :=
  ⟨⟨198717778, 301989888⟩, 25, [], 25⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198717778 301989888 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 172754 (mod 262144): B = 199012690 (mod 301989888), clock 25, endpoint 85103948 + 129140163 z. -/
def route622 : Chain :=
  ⟨⟨199012690, 301989888⟩, 25, [], 25⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199012690 301989888 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 173015 (mod 262144): B = 199313362 (mod 301989888), clock 25, endpoint 28410842 + 43046721 z. -/
def route623 : Chain :=
  ⟨⟨199313362, 301989888⟩, 25, [], 25⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199313362 301989888 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 173391 (mod 262144): B = 199746514 (mod 301989888), clock 25, endpoint 9490862 + 14348907 z. -/
def route624 : Chain :=
  ⟨⟨199746514, 301989888⟩, 25, [], 25⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199746514 301989888 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 173406 (mod 262144): B = 199763794 (mod 301989888), clock 25, endpoint 28475048 + 43046721 z. -/
def route625 : Chain :=
  ⟨⟨199763794, 301989888⟩, 25, [], 25⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199763794 301989888 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 174319 (mod 262144): B = 200815570 (mod 301989888), clock 25, endpoint 9541658 + 14348907 z. -/
def route626 : Chain :=
  ⟨⟨200815570, 301989888⟩, 25, [], 25⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200815570 301989888 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 174775 (mod 262144): B = 201340882 (mod 301989888), clock 25, endpoint 86099555 + 129140163 z. -/
def route627 : Chain :=
  ⟨⟨201340882, 301989888⟩, 25, [], 25⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201340882 301989888 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 174857 (mod 262144): B = 201435346 (mod 301989888), clock 25, endpoint 9571106 + 14348907 z. -/
def route628 : Chain :=
  ⟨⟨201435346, 301989888⟩, 25, [], 25⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201435346 301989888 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 175347 (mod 262144): B = 201999826 (mod 301989888), clock 25, endpoint 28793780 + 43046721 z. -/
def route629 : Chain :=
  ⟨⟨201999826, 301989888⟩, 25, [], 25⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201999826 301989888 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 175959 (mod 262144): B = 202704850 (mod 301989888), clock 25, endpoint 28894277 + 43046721 z. -/
def route630 : Chain :=
  ⟨⟨202704850, 301989888⟩, 25, [], 25⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202704850 301989888 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 176183 (mod 262144): B = 202962898 (mod 301989888), clock 25, endpoint 28931060 + 43046721 z. -/
def route631 : Chain :=
  ⟨⟨202962898, 301989888⟩, 25, [], 25⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202962898 301989888 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 176735 (mod 262144): B = 203598802 (mod 301989888), clock 25, endpoint 87065111 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨203598802, 301989888⟩, 25, [], 25⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203598802 301989888 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 177655 (mod 262144): B = 204658642 (mod 301989888), clock 25, endpoint 87518333 + 129140163 z. -/
def route633 : Chain :=
  ⟨⟨204658642, 301989888⟩, 25, [], 25⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204658642 301989888 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 177837 (mod 262144): B = 204868306 (mod 301989888), clock 25, endpoint 9734222 + 14348907 z. -/
def route634 : Chain :=
  ⟨⟨204868306, 301989888⟩, 25, [], 25⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204868306 301989888 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 177893 (mod 262144): B = 204932818 (mod 301989888), clock 25, endpoint 29211860 + 43046721 z. -/
def route635 : Chain :=
  ⟨⟨204932818, 301989888⟩, 25, [], 25⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204932818 301989888 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 178040 (mod 262144): B = 205102162 (mod 301989888), clock 25, endpoint 263123984 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨205102162, 301989888⟩, 25, [], 25⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205102162 301989888 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 178259 (mod 262144): B = 205354450 (mod 301989888), clock 25, endpoint 29271962 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨205354450, 301989888⟩, 25, [], 25⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205354450 301989888 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 178387 (mod 262144): B = 205501906 (mod 301989888), clock 25, endpoint 9764327 + 14348907 z. -/
def route638 : Chain :=
  ⟨⟨205501906, 301989888⟩, 25, [], 25⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205501906 301989888 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 178497 (mod 262144): B = 205628626 (mod 301989888), clock 25, endpoint 9770348 + 14348907 z. -/
def route639 : Chain :=
  ⟨⟨205628626, 301989888⟩, 25, [], 25⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205628626 301989888 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 178614 (mod 262144): B = 205763410 (mod 301989888), clock 25, endpoint 29330255 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨205763410, 301989888⟩, 25, [], 25⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205763410 301989888 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 178815 (mod 262144): B = 205994962 (mod 301989888), clock 25, endpoint 9787754 + 14348907 z. -/
def route641 : Chain :=
  ⟨⟨205994962, 301989888⟩, 25, [], 25⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205994962 301989888 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 179139 (mod 262144): B = 206368210 (mod 301989888), clock 25, endpoint 29416466 + 43046721 z. -/
def route642 : Chain :=
  ⟨⟨206368210, 301989888⟩, 25, [], 25⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206368210 301989888 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 179294 (mod 262144): B = 206546770 (mod 301989888), clock 25, endpoint 29441918 + 43046721 z. -/
def route643 : Chain :=
  ⟨⟨206546770, 301989888⟩, 25, [], 25⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206546770 301989888 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 179303 (mod 262144): B = 206557138 (mod 301989888), clock 25, endpoint 9814466 + 14348907 z. -/
def route644 : Chain :=
  ⟨⟨206557138, 301989888⟩, 25, [], 25⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206557138 301989888 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 179413 (mod 262144): B = 206683858 (mod 301989888), clock 25, endpoint 9820487 + 14348907 z. -/
def route645 : Chain :=
  ⟨⟨206683858, 301989888⟩, 25, [], 25⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206683858 301989888 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 179438 (mod 262144): B = 206712658 (mod 301989888), clock 25, endpoint 9821855 + 14348907 z. -/
def route646 : Chain :=
  ⟨⟨206712658, 301989888⟩, 25, [], 25⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206712658 301989888 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 179731 (mod 262144): B = 207050194 (mod 301989888), clock 25, endpoint 9837893 + 14348907 z. -/
def route647 : Chain :=
  ⟨⟨207050194, 301989888⟩, 25, [], 25⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207050194 301989888 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 179951 (mod 262144): B = 207303634 (mod 301989888), clock 25, endpoint 9849935 + 14348907 z. -/
def route648 : Chain :=
  ⟨⟨207303634, 301989888⟩, 25, [], 25⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207303634 301989888 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 179966 (mod 262144): B = 207320914 (mod 301989888), clock 25, endpoint 29552267 + 43046721 z. -/
def route649 : Chain :=
  ⟨⟨207320914, 301989888⟩, 25, [], 25⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207320914 301989888 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 180209 (mod 262144): B = 207600850 (mod 301989888), clock 25, endpoint 29592170 + 43046721 z. -/
def route650 : Chain :=
  ⟨⟨207600850, 301989888⟩, 25, [], 25⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207600850 301989888 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 180293 (mod 262144): B = 207697618 (mod 301989888), clock 25, endpoint 88817897 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨207697618, 301989888⟩, 25, [], 25⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207697618 301989888 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 180319 (mod 262144): B = 207727570 (mod 301989888), clock 25, endpoint 29610233 + 43046721 z. -/
def route652 : Chain :=
  ⟨⟨207727570, 301989888⟩, 25, [], 25⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207727570 301989888 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 180593 (mod 262144): B = 208043218 (mod 301989888), clock 25, endpoint 29655227 + 43046721 z. -/
def route653 : Chain :=
  ⟨⟨208043218, 301989888⟩, 25, [], 25⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208043218 301989888 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 180866 (mod 262144): B = 208357714 (mod 301989888), clock 25, endpoint 29700056 + 43046721 z. -/
def route654 : Chain :=
  ⟨⟨208357714, 301989888⟩, 25, [], 25⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208357714 301989888 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 180874 (mod 262144): B = 208366930 (mod 301989888), clock 25, endpoint 29701370 + 43046721 z. -/
def route655 : Chain :=
  ⟨⟨208366930, 301989888⟩, 25, [], 25⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208366930 301989888 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 181189 (mod 262144): B = 208729810 (mod 301989888), clock 25, endpoint 3305900 + 4782969 z. -/
def route656 : Chain :=
  ⟨⟨208729810, 301989888⟩, 25, [], 25⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208729810 301989888 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 181957 (mod 262144): B = 209614546 (mod 301989888), clock 25, endpoint 3319913 + 4782969 z. -/
def route657 : Chain :=
  ⟨⟨209614546, 301989888⟩, 25, [], 25⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209614546 301989888 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 182120 (mod 262144): B = 209802322 (mod 301989888), clock 25, endpoint 29905976 + 43046721 z. -/
def route658 : Chain :=
  ⟨⟨209802322, 301989888⟩, 25, [], 25⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209802322 301989888 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 182230 (mod 262144): B = 209929042 (mod 301989888), clock 25, endpoint 29924039 + 43046721 z. -/
def route659 : Chain :=
  ⟨⟨209929042, 301989888⟩, 25, [], 25⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209929042 301989888 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 182584 (mod 262144): B = 210336850 (mod 301989888), clock 25, endpoint 29982170 + 43046721 z. -/
def route660 : Chain :=
  ⟨⟨210336850, 301989888⟩, 25, [], 25⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210336850 301989888 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 182743 (mod 262144): B = 210520018 (mod 301989888), clock 25, endpoint 30008279 + 43046721 z. -/
def route661 : Chain :=
  ⟨⟨210520018, 301989888⟩, 25, [], 25⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210520018 301989888 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 183078 (mod 262144): B = 210905938 (mod 301989888), clock 25, endpoint 10021097 + 14348907 z. -/
def route662 : Chain :=
  ⟨⟨210905938, 301989888⟩, 25, [], 25⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210905938 301989888 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 183388 (mod 262144): B = 211263058 (mod 301989888), clock 25, endpoint 3346022 + 4782969 z. -/
def route663 : Chain :=
  ⟨⟨211263058, 301989888⟩, 25, [], 25⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211263058 301989888 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 183518 (mod 262144): B = 211412818 (mod 301989888), clock 25, endpoint 10045181 + 14348907 z. -/
def route664 : Chain :=
  ⟨⟨211412818, 301989888⟩, 25, [], 25⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211412818 301989888 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 183573 (mod 262144): B = 211476178 (mod 301989888), clock 25, endpoint 30144575 + 43046721 z. -/
def route665 : Chain :=
  ⟨⟨211476178, 301989888⟩, 25, [], 25⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211476178 301989888 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 183616 (mod 262144): B = 211525714 (mod 301989888), clock 25, endpoint 10050545 + 14348907 z. -/
def route666 : Chain :=
  ⟨⟨211525714, 301989888⟩, 25, [], 25⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211525714 301989888 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 183774 (mod 262144): B = 211707730 (mod 301989888), clock 25, endpoint 10059194 + 14348907 z. -/
def route667 : Chain :=
  ⟨⟨211707730, 301989888⟩, 25, [], 25⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211707730 301989888 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 183799 (mod 262144): B = 211736530 (mod 301989888), clock 25, endpoint 10060562 + 14348907 z. -/
def route668 : Chain :=
  ⟨⟨211736530, 301989888⟩, 25, [], 25⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211736530 301989888 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 184133 (mod 262144): B = 212121298 (mod 301989888), clock 25, endpoint 1119872 + 1594323 z. -/
def route669 : Chain :=
  ⟨⟨212121298, 301989888⟩, 25, [], 25⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212121298 301989888 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 184238 (mod 262144): B = 212242258 (mod 301989888), clock 25, endpoint 90761318 + 129140163 z. -/
def route670 : Chain :=
  ⟨⟨212242258, 301989888⟩, 25, [], 25⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212242258 301989888 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 184691 (mod 262144): B = 212764114 (mod 301989888), clock 25, endpoint 10109387 + 14348907 z. -/
def route671 : Chain :=
  ⟨⟨212764114, 301989888⟩, 25, [], 25⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212764114 301989888 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 185223 (mod 262144): B = 213376978 (mod 301989888), clock 25, endpoint 273739682 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨213376978, 301989888⟩, 25, [], 25⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213376978 301989888 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 185350 (mod 262144): B = 213523282 (mod 301989888), clock 25, endpoint 10145459 + 14348907 z. -/
def route673 : Chain :=
  ⟨⟨213523282, 301989888⟩, 25, [], 25⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213523282 301989888 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 185390 (mod 262144): B = 213569362 (mod 301989888), clock 25, endpoint 30442943 + 43046721 z. -/
def route674 : Chain :=
  ⟨⟨213569362, 301989888⟩, 25, [], 25⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213569362 301989888 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 185998 (mod 262144): B = 214269778 (mod 301989888), clock 25, endpoint 10180928 + 14348907 z. -/
def route675 : Chain :=
  ⟨⟨214269778, 301989888⟩, 25, [], 25⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214269778 301989888 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 186526 (mod 262144): B = 214878034 (mod 301989888), clock 25, endpoint 30629486 + 43046721 z. -/
def route676 : Chain :=
  ⟨⟨214878034, 301989888⟩, 25, [], 25⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214878034 301989888 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 186615 (mod 262144): B = 214980562 (mod 301989888), clock 25, endpoint 30644102 + 43046721 z. -/
def route677 : Chain :=
  ⟨⟨214980562, 301989888⟩, 25, [], 25⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214980562 301989888 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 186713 (mod 262144): B = 215093458 (mod 301989888), clock 25, endpoint 30660194 + 43046721 z. -/
def route678 : Chain :=
  ⟨⟨215093458, 301989888⟩, 25, [], 25⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215093458 301989888 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 187219 (mod 262144): B = 215676370 (mod 301989888), clock 25, endpoint 10247762 + 14348907 z. -/
def route679 : Chain :=
  ⟨⟨215676370, 301989888⟩, 25, [], 25⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215676370 301989888 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 187992 (mod 262144): B = 216566866 (mod 301989888), clock 25, endpoint 30870218 + 43046721 z. -/
def route680 : Chain :=
  ⟨⟨216566866, 301989888⟩, 25, [], 25⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216566866 301989888 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 188521 (mod 262144): B = 217176274 (mod 301989888), clock 25, endpoint 30957086 + 43046721 z. -/
def route681 : Chain :=
  ⟨⟨217176274, 301989888⟩, 25, [], 25⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217176274 301989888 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 189238 (mod 262144): B = 218002258 (mod 301989888), clock 25, endpoint 31074824 + 43046721 z. -/
def route682 : Chain :=
  ⟨⟨218002258, 301989888⟩, 25, [], 25⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218002258 301989888 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 189272 (mod 262144): B = 218041426 (mod 301989888), clock 25, endpoint 10360136 + 14348907 z. -/
def route683 : Chain :=
  ⟨⟨218041426, 301989888⟩, 25, [], 25⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218041426 301989888 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 189767 (mod 262144): B = 218611666 (mod 301989888), clock 25, endpoint 31161692 + 43046721 z. -/
def route684 : Chain :=
  ⟨⟨218611666, 301989888⟩, 25, [], 25⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218611666 301989888 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 189895 (mod 262144): B = 218759122 (mod 301989888), clock 25, endpoint 10394237 + 14348907 z. -/
def route685 : Chain :=
  ⟨⟨218759122, 301989888⟩, 25, [], 25⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218759122 301989888 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 190335 (mod 262144): B = 219266002 (mod 301989888), clock 25, endpoint 93764891 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨219266002, 301989888⟩, 25, [], 25⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219266002 301989888 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 190359 (mod 262144): B = 219293650 (mod 301989888), clock 25, endpoint 10419635 + 14348907 z. -/
def route687 : Chain :=
  ⟨⟨219293650, 301989888⟩, 25, [], 25⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219293650 301989888 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 190534 (mod 262144): B = 219495250 (mod 301989888), clock 25, endpoint 3476405 + 4782969 z. -/
def route688 : Chain :=
  ⟨⟨219495250, 301989888⟩, 25, [], 25⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219495250 301989888 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 190571 (mod 262144): B = 219537874 (mod 301989888), clock 25, endpoint 3477080 + 4782969 z. -/
def route689 : Chain :=
  ⟨⟨219537874, 301989888⟩, 25, [], 25⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219537874 301989888 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 190890 (mod 262144): B = 219905362 (mod 301989888), clock 25, endpoint 31346099 + 43046721 z. -/
def route690 : Chain :=
  ⟨⟨219905362, 301989888⟩, 25, [], 25⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219905362 301989888 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 191667 (mod 262144): B = 220800466 (mod 301989888), clock 25, endpoint 94421072 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨220800466, 301989888⟩, 25, [], 25⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220800466 301989888 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 191950 (mod 262144): B = 221126482 (mod 301989888), clock 25, endpoint 31520162 + 43046721 z. -/
def route692 : Chain :=
  ⟨⟨221126482, 301989888⟩, 25, [], 25⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221126482 301989888 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 192240 (mod 262144): B = 221460562 (mod 301989888), clock 25, endpoint 10522595 + 14348907 z. -/
def route693 : Chain :=
  ⟨⟨221460562, 301989888⟩, 25, [], 25⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221460562 301989888 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 192241 (mod 262144): B = 221461714 (mod 301989888), clock 25, endpoint 94703843 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨221461714, 301989888⟩, 25, [], 25⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221461714 301989888 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 192403 (mod 262144): B = 221648338 (mod 301989888), clock 25, endpoint 3510506 + 4782969 z. -/
def route695 : Chain :=
  ⟨⟨221648338, 301989888⟩, 25, [], 25⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221648338 301989888 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 192436 (mod 262144): B = 221686354 (mod 301989888), clock 25, endpoint 10533323 + 14348907 z. -/
def route696 : Chain :=
  ⟨⟨221686354, 301989888⟩, 25, [], 25⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221686354 301989888 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 192533 (mod 262144): B = 221798098 (mod 301989888), clock 25, endpoint 10538633 + 14348907 z. -/
def route697 : Chain :=
  ⟨⟨221798098, 301989888⟩, 25, [], 25⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221798098 301989888 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 192638 (mod 262144): B = 221919058 (mod 301989888), clock 25, endpoint 31633139 + 43046721 z. -/
def route698 : Chain :=
  ⟨⟨221919058, 301989888⟩, 25, [], 25⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221919058 301989888 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 192973 (mod 262144): B = 222304978 (mod 301989888), clock 25, endpoint 10562717 + 14348907 z. -/
def route699 : Chain :=
  ⟨⟨222304978, 301989888⟩, 25, [], 25⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222304978 301989888 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 193059 (mod 262144): B = 222404050 (mod 301989888), clock 25, endpoint 10567424 + 14348907 z. -/
def route700 : Chain :=
  ⟨⟨222404050, 301989888⟩, 25, [], 25⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222404050 301989888 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 193071 (mod 262144): B = 222417874 (mod 301989888), clock 25, endpoint 10568081 + 14348907 z. -/
def route701 : Chain :=
  ⟨⟨222417874, 301989888⟩, 25, [], 25⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222417874 301989888 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 193534 (mod 262144): B = 222951250 (mod 301989888), clock 25, endpoint 31780271 + 43046721 z. -/
def route702 : Chain :=
  ⟨⟨222951250, 301989888⟩, 25, [], 25⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222951250 301989888 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 193906 (mod 262144): B = 223379794 (mod 301989888), clock 25, endpoint 3537929 + 4782969 z. -/
def route703 : Chain :=
  ⟨⟨223379794, 301989888⟩, 25, [], 25⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223379794 301989888 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 193944 (mod 262144): B = 223423570 (mod 301989888), clock 25, endpoint 31847597 + 43046721 z. -/
def route704 : Chain :=
  ⟨⟨223423570, 301989888⟩, 25, [], 25⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223423570 301989888 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 194309 (mod 262144): B = 223844050 (mod 301989888), clock 25, endpoint 3545282 + 4782969 z. -/
def route705 : Chain :=
  ⟨⟨223844050, 301989888⟩, 25, [], 25⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223844050 301989888 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 194546 (mod 262144): B = 224117074 (mod 301989888), clock 25, endpoint 95839355 + 129140163 z. -/
def route706 : Chain :=
  ⟨⟨224117074, 301989888⟩, 25, [], 25⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224117074 301989888 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 194552 (mod 262144): B = 224123986 (mod 301989888), clock 25, endpoint 31947437 + 43046721 z. -/
def route707 : Chain :=
  ⟨⟨224123986, 301989888⟩, 25, [], 25⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224123986 301989888 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 195027 (mod 262144): B = 224671186 (mod 301989888), clock 25, endpoint 32025437 + 43046721 z. -/
def route708 : Chain :=
  ⟨⟨224671186, 301989888⟩, 25, [], 25⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224671186 301989888 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 195380 (mod 262144): B = 225077842 (mod 301989888), clock 25, endpoint 10694468 + 14348907 z. -/
def route709 : Chain :=
  ⟨⟨225077842, 301989888⟩, 25, [], 25⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225077842 301989888 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 195704 (mod 262144): B = 225451090 (mod 301989888), clock 25, endpoint 32136608 + 43046721 z. -/
def route710 : Chain :=
  ⟨⟨225451090, 301989888⟩, 25, [], 25⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225451090 301989888 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 195832 (mod 262144): B = 225598546 (mod 301989888), clock 25, endpoint 10719209 + 14348907 z. -/
def route711 : Chain :=
  ⟨⟨225598546, 301989888⟩, 25, [], 25⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225598546 301989888 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 195863 (mod 262144): B = 225634258 (mod 301989888), clock 25, endpoint 32162717 + 43046721 z. -/
def route712 : Chain :=
  ⟨⟨225634258, 301989888⟩, 25, [], 25⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225634258 301989888 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 196015 (mod 262144): B = 225809362 (mod 301989888), clock 25, endpoint 10729226 + 14348907 z. -/
def route713 : Chain :=
  ⟨⟨225809362, 301989888⟩, 25, [], 25⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225809362 301989888 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 196271 (mod 262144): B = 226104274 (mod 301989888), clock 25, endpoint 10743239 + 14348907 z. -/
def route714 : Chain :=
  ⟨⟨226104274, 301989888⟩, 25, [], 25⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226104274 301989888 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 196415 (mod 262144): B = 226270162 (mod 301989888), clock 25, endpoint 96760082 + 129140163 z. -/
def route715 : Chain :=
  ⟨⟨226270162, 301989888⟩, 25, [], 25⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226270162 301989888 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 196691 (mod 262144): B = 226588114 (mod 301989888), clock 25, endpoint 3588743 + 4782969 z. -/
def route716 : Chain :=
  ⟨⟨226588114, 301989888⟩, 25, [], 25⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226588114 301989888 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 197021 (mod 262144): B = 226968274 (mod 301989888), clock 25, endpoint 3594764 + 4782969 z. -/
def route717 : Chain :=
  ⟨⟨226968274, 301989888⟩, 25, [], 25⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226968274 301989888 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 197029 (mod 262144): B = 226977490 (mod 301989888), clock 25, endpoint 10784729 + 14348907 z. -/
def route718 : Chain :=
  ⟨⟨226977490, 301989888⟩, 25, [], 25⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226977490 301989888 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 197553 (mod 262144): B = 227581138 (mod 301989888), clock 25, endpoint 32440232 + 43046721 z. -/
def route719 : Chain :=
  ⟨⟨227581138, 301989888⟩, 25, [], 25⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227581138 301989888 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 197952 (mod 262144): B = 228040786 (mod 301989888), clock 25, endpoint 32505752 + 43046721 z. -/
def route720 : Chain :=
  ⟨⟨228040786, 301989888⟩, 25, [], 25⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228040786 301989888 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 198130 (mod 262144): B = 228245842 (mod 301989888), clock 25, endpoint 32534981 + 43046721 z. -/
def route721 : Chain :=
  ⟨⟨228245842, 301989888⟩, 25, [], 25⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228245842 301989888 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 198135 (mod 262144): B = 228251602 (mod 301989888), clock 25, endpoint 32535803 + 43046721 z. -/
def route722 : Chain :=
  ⟨⟨228251602, 301989888⟩, 25, [], 25⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228251602 301989888 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 198267 (mod 262144): B = 228403666 (mod 301989888), clock 25, endpoint 3617498 + 4782969 z. -/
def route723 : Chain :=
  ⟨⟨228403666, 301989888⟩, 25, [], 25⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228403666 301989888 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 198385 (mod 262144): B = 228539602 (mod 301989888), clock 25, endpoint 10858952 + 14348907 z. -/
def route724 : Chain :=
  ⟨⟨228539602, 301989888⟩, 25, [], 25⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228539602 301989888 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 198398 (mod 262144): B = 228554578 (mod 301989888), clock 25, endpoint 97736969 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨228554578, 301989888⟩, 25, [], 25⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228554578 301989888 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 198470 (mod 262144): B = 228637522 (mod 301989888), clock 25, endpoint 10863605 + 14348907 z. -/
def route726 : Chain :=
  ⟨⟨228637522, 301989888⟩, 25, [], 25⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228637522 301989888 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 198491 (mod 262144): B = 228661714 (mod 301989888), clock 25, endpoint 10864754 + 14348907 z. -/
def route727 : Chain :=
  ⟨⟨228661714, 301989888⟩, 25, [], 25⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228661714 301989888 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 198510 (mod 262144): B = 228683602 (mod 301989888), clock 25, endpoint 32597381 + 43046721 z. -/
def route728 : Chain :=
  ⟨⟨228683602, 301989888⟩, 25, [], 25⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228683602 301989888 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 198853 (mod 262144): B = 229078738 (mod 301989888), clock 25, endpoint 3628190 + 4782969 z. -/
def route729 : Chain :=
  ⟨⟨229078738, 301989888⟩, 25, [], 25⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229078738 301989888 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 199198 (mod 262144): B = 229476178 (mod 301989888), clock 25, endpoint 32710358 + 43046721 z. -/
def route730 : Chain :=
  ⟨⟨229476178, 301989888⟩, 25, [], 25⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229476178 301989888 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 199631 (mod 262144): B = 229974994 (mod 301989888), clock 25, endpoint 10927154 + 14348907 z. -/
def route731 : Chain :=
  ⟨⟨229974994, 301989888⟩, 25, [], 25⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229974994 301989888 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 199718 (mod 262144): B = 230075218 (mod 301989888), clock 25, endpoint 32795747 + 43046721 z. -/
def route732 : Chain :=
  ⟨⟨230075218, 301989888⟩, 25, [], 25⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230075218 301989888 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 199999 (mod 262144): B = 230398930 (mod 301989888), clock 25, endpoint 32841890 + 43046721 z. -/
def route733 : Chain :=
  ⟨⟨230398930, 301989888⟩, 25, [], 25⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230398930 301989888 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 200047 (mod 262144): B = 230454226 (mod 301989888), clock 25, endpoint 98549318 + 129140163 z. -/
def route734 : Chain :=
  ⟨⟨230454226, 301989888⟩, 25, [], 25⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230454226 301989888 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 200094 (mod 262144): B = 230508370 (mod 301989888), clock 25, endpoint 32857490 + 43046721 z. -/
def route735 : Chain :=
  ⟨⟨230508370, 301989888⟩, 25, [], 25⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230508370 301989888 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 200350 (mod 262144): B = 230803282 (mod 301989888), clock 25, endpoint 98698583 + 129140163 z. -/
def route736 : Chain :=
  ⟨⟨230803282, 301989888⟩, 25, [], 25⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230803282 301989888 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 200542 (mod 262144): B = 231024466 (mod 301989888), clock 25, endpoint 296379506 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨231024466, 301989888⟩, 25, [], 25⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231024466 301989888 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 200804 (mod 262144): B = 231326290 (mod 301989888), clock 25, endpoint 10991360 + 14348907 z. -/
def route738 : Chain :=
  ⟨⟨231326290, 301989888⟩, 25, [], 25⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231326290 301989888 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 201108 (mod 262144): B = 231676498 (mod 301989888), clock 25, endpoint 33023999 + 43046721 z. -/
def route739 : Chain :=
  ⟨⟨231676498, 301989888⟩, 25, [], 25⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231676498 301989888 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 201317 (mod 262144): B = 231917266 (mod 301989888), clock 25, endpoint 11019440 + 14348907 z. -/
def route740 : Chain :=
  ⟨⟨231917266, 301989888⟩, 25, [], 25⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231917266 301989888 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 201735 (mod 262144): B = 232398802 (mod 301989888), clock 25, endpoint 33126959 + 43046721 z. -/
def route741 : Chain :=
  ⟨⟨232398802, 301989888⟩, 25, [], 25⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232398802 301989888 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 201903 (mod 262144): B = 232592338 (mod 301989888), clock 25, endpoint 11051516 + 14348907 z. -/
def route742 : Chain :=
  ⟨⟨232592338, 301989888⟩, 25, [], 25⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232592338 301989888 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 202050 (mod 262144): B = 232761682 (mod 301989888), clock 25, endpoint 11059562 + 14348907 z. -/
def route743 : Chain :=
  ⟨⟨232761682, 301989888⟩, 25, [], 25⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232761682 301989888 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 202867 (mod 262144): B = 233702866 (mod 301989888), clock 25, endpoint 33312845 + 43046721 z. -/
def route744 : Chain :=
  ⟨⟨233702866, 301989888⟩, 25, [], 25⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233702866 301989888 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 202887 (mod 262144): B = 233725906 (mod 301989888), clock 25, endpoint 33316130 + 43046721 z. -/
def route745 : Chain :=
  ⟨⟨233725906, 301989888⟩, 25, [], 25⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233725906 301989888 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 203015 (mod 262144): B = 233873362 (mod 301989888), clock 25, endpoint 11112383 + 14348907 z. -/
def route746 : Chain :=
  ⟨⟨233873362, 301989888⟩, 25, [], 25⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233873362 301989888 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 203266 (mod 262144): B = 234162514 (mod 301989888), clock 25, endpoint 33378365 + 43046721 z. -/
def route747 : Chain :=
  ⟨⟨234162514, 301989888⟩, 25, [], 25⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234162514 301989888 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 203479 (mod 262144): B = 234407890 (mod 301989888), clock 25, endpoint 11137781 + 14348907 z. -/
def route748 : Chain :=
  ⟨⟨234407890, 301989888⟩, 25, [], 25⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234407890 301989888 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 203699 (mod 262144): B = 234661330 (mod 301989888), clock 25, endpoint 11149823 + 14348907 z. -/
def route749 : Chain :=
  ⟨⟨234661330, 301989888⟩, 25, [], 25⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234661330 301989888 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 204005 (mod 262144): B = 235013842 (mod 301989888), clock 25, endpoint 100499150 + 129140163 z. -/
def route750 : Chain :=
  ⟨⟨235013842, 301989888⟩, 25, [], 25⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235013842 301989888 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 204133 (mod 262144): B = 235161298 (mod 301989888), clock 25, endpoint 33520736 + 43046721 z. -/
def route751 : Chain :=
  ⟨⟨235161298, 301989888⟩, 25, [], 25⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235161298 301989888 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 204231 (mod 262144): B = 235274194 (mod 301989888), clock 25, endpoint 33536828 + 43046721 z. -/
def route752 : Chain :=
  ⟨⟨235274194, 301989888⟩, 25, [], 25⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235274194 301989888 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 204627 (mod 262144): B = 235730386 (mod 301989888), clock 25, endpoint 11200619 + 14348907 z. -/
def route753 : Chain :=
  ⟨⟨235730386, 301989888⟩, 25, [], 25⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235730386 301989888 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 205032 (mod 262144): B = 236196946 (mod 301989888), clock 25, endpoint 33668360 + 43046721 z. -/
def route754 : Chain :=
  ⟨⟨236196946, 301989888⟩, 25, [], 25⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236196946 301989888 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 205086 (mod 262144): B = 236259154 (mod 301989888), clock 25, endpoint 33677228 + 43046721 z. -/
def route755 : Chain :=
  ⟨⟨236259154, 301989888⟩, 25, [], 25⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236259154 301989888 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 205098 (mod 262144): B = 236272978 (mod 301989888), clock 25, endpoint 101037593 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨236272978, 301989888⟩, 25, [], 25⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236272978 301989888 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 205543 (mod 262144): B = 236785618 (mod 301989888), clock 25, endpoint 11250758 + 14348907 z. -/
def route757 : Chain :=
  ⟨⟨236785618, 301989888⟩, 25, [], 25⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236785618 301989888 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 206143 (mod 262144): B = 237476818 (mod 301989888), clock 25, endpoint 101552393 + 129140163 z. -/
def route758 : Chain :=
  ⟨⟨237476818, 301989888⟩, 25, [], 25⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237476818 301989888 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 206191 (mod 262144): B = 237532114 (mod 301989888), clock 25, endpoint 11286227 + 14348907 z. -/
def route759 : Chain :=
  ⟨⟨237532114, 301989888⟩, 25, [], 25⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237532114 301989888 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 206554 (mod 262144): B = 237950290 (mod 301989888), clock 25, endpoint 101754863 + 129140163 z. -/
def route760 : Chain :=
  ⟨⟨237950290, 301989888⟩, 25, [], 25⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237950290 301989888 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 206989 (mod 262144): B = 238451410 (mod 301989888), clock 25, endpoint 3776636 + 4782969 z. -/
def route761 : Chain :=
  ⟨⟨238451410, 301989888⟩, 25, [], 25⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238451410 301989888 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 207045 (mod 262144): B = 238515922 (mod 301989888), clock 25, endpoint 11332973 + 14348907 z. -/
def route762 : Chain :=
  ⟨⟨238515922, 301989888⟩, 25, [], 25⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238515922 301989888 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 207230 (mod 262144): B = 238729042 (mod 301989888), clock 25, endpoint 102087884 + 129140163 z. -/
def route763 : Chain :=
  ⟨⟨238729042, 301989888⟩, 25, [], 25⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238729042 301989888 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 207672 (mod 262144): B = 239238226 (mod 301989888), clock 25, endpoint 34101875 + 43046721 z. -/
def route764 : Chain :=
  ⟨⟨239238226, 301989888⟩, 25, [], 25⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239238226 301989888 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 208197 (mod 262144): B = 239843026 (mod 301989888), clock 25, endpoint 3798677 + 4782969 z. -/
def route765 : Chain :=
  ⟨⟨239843026, 301989888⟩, 25, [], 25⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239843026 301989888 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 208295 (mod 262144): B = 239955922 (mod 301989888), clock 25, endpoint 34204178 + 43046721 z. -/
def route766 : Chain :=
  ⟨⟨239955922, 301989888⟩, 25, [], 25⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239955922 301989888 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 208648 (mod 262144): B = 240362578 (mod 301989888), clock 25, endpoint 34262144 + 43046721 z. -/
def route767 : Chain :=
  ⟨⟨240362578, 301989888⟩, 25, [], 25⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240362578 301989888 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 209062 (mod 262144): B = 240839506 (mod 301989888), clock 25, endpoint 11443376 + 14348907 z. -/
def route768 : Chain :=
  ⟨⟨240839506, 301989888⟩, 25, [], 25⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240839506 301989888 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 209079 (mod 262144): B = 240859090 (mod 301989888), clock 25, endpoint 102998756 + 129140163 z. -/
def route769 : Chain :=
  ⟨⟨240859090, 301989888⟩, 25, [], 25⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240859090 301989888 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 209391 (mod 262144): B = 241218514 (mod 301989888), clock 25, endpoint 11461385 + 14348907 z. -/
def route770 : Chain :=
  ⟨⟨241218514, 301989888⟩, 25, [], 25⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241218514 301989888 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 209721 (mod 262144): B = 241598674 (mod 301989888), clock 25, endpoint 11479448 + 14348907 z. -/
def route771 : Chain :=
  ⟨⟨241598674, 301989888⟩, 25, [], 25⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241598674 301989888 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 209746 (mod 262144): B = 241627474 (mod 301989888), clock 25, endpoint 11480816 + 14348907 z. -/
def route772 : Chain :=
  ⟨⟨241627474, 301989888⟩, 25, [], 25⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241627474 301989888 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 209769 (mod 262144): B = 241653970 (mod 301989888), clock 25, endpoint 34446224 + 43046721 z. -/
def route773 : Chain :=
  ⟨⟨241653970, 301989888⟩, 25, [], 25⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241653970 301989888 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 210259 (mod 262144): B = 242218450 (mod 301989888), clock 25, endpoint 11508896 + 14348907 z. -/
def route774 : Chain :=
  ⟨⟨242218450, 301989888⟩, 25, [], 25⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242218450 301989888 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 210378 (mod 262144): B = 242355538 (mod 301989888), clock 25, endpoint 103638683 + 129140163 z. -/
def route775 : Chain :=
  ⟨⟨242355538, 301989888⟩, 25, [], 25⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242355538 301989888 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 211182 (mod 262144): B = 243281746 (mod 301989888), clock 25, endpoint 34678253 + 43046721 z. -/
def route776 : Chain :=
  ⟨⟨243281746, 301989888⟩, 25, [], 25⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243281746 301989888 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 212318 (mod 262144): B = 244590418 (mod 301989888), clock 25, endpoint 34864796 + 43046721 z. -/
def route777 : Chain :=
  ⟨⟨244590418, 301989888⟩, 25, [], 25⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244590418 301989888 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 212526 (mod 262144): B = 244830034 (mod 301989888), clock 25, endpoint 314090561 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨244830034, 301989888⟩, 25, [], 25⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244830034 301989888 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 212838 (mod 262144): B = 245189458 (mod 301989888), clock 25, endpoint 34950185 + 43046721 z. -/
def route779 : Chain :=
  ⟨⟨245189458, 301989888⟩, 25, [], 25⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245189458 301989888 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 212948 (mod 262144): B = 245316178 (mod 301989888), clock 25, endpoint 34968248 + 43046721 z. -/
def route780 : Chain :=
  ⟨⟨245316178, 301989888⟩, 25, [], 25⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245316178 301989888 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 213043 (mod 262144): B = 245425618 (mod 301989888), clock 25, endpoint 34983848 + 43046721 z. -/
def route781 : Chain :=
  ⟨⟨245425618, 301989888⟩, 25, [], 25⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245425618 301989888 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 213374 (mod 262144): B = 245806930 (mod 301989888), clock 25, endpoint 11679401 + 14348907 z. -/
def route782 : Chain :=
  ⟨⟨245806930, 301989888⟩, 25, [], 25⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245806930 301989888 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 213432 (mod 262144): B = 245873746 (mod 301989888), clock 25, endpoint 105143177 + 129140163 z. -/
def route783 : Chain :=
  ⟨⟨245873746, 301989888⟩, 25, [], 25⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245873746 301989888 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 213962 (mod 262144): B = 246484306 (mod 301989888), clock 25, endpoint 35134757 + 43046721 z. -/
def route784 : Chain :=
  ⟨⟨246484306, 301989888⟩, 25, [], 25⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246484306 301989888 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 214055 (mod 262144): B = 246591442 (mod 301989888), clock 25, endpoint 105450086 + 129140163 z. -/
def route785 : Chain :=
  ⟨⟨246591442, 301989888⟩, 25, [], 25⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246591442 301989888 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 214376 (mod 262144): B = 246961234 (mod 301989888), clock 25, endpoint 11734247 + 14348907 z. -/
def route786 : Chain :=
  ⟨⟨246961234, 301989888⟩, 25, [], 25⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246961234 301989888 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 214437 (mod 262144): B = 247031506 (mod 301989888), clock 25, endpoint 11737586 + 14348907 z. -/
def route787 : Chain :=
  ⟨⟨247031506, 301989888⟩, 25, [], 25⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247031506 301989888 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 214546 (mod 262144): B = 247157074 (mod 301989888), clock 25, endpoint 105691967 + 129140163 z. -/
def route788 : Chain :=
  ⟨⟨247157074, 301989888⟩, 25, [], 25⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247157074 301989888 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 214633 (mod 262144): B = 247257298 (mod 301989888), clock 25, endpoint 105734828 + 129140163 z. -/
def route789 : Chain :=
  ⟨⟨247257298, 301989888⟩, 25, [], 25⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247257298 301989888 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 214680 (mod 262144): B = 247311442 (mod 301989888), clock 25, endpoint 35252660 + 43046721 z. -/
def route790 : Chain :=
  ⟨⟨247311442, 301989888⟩, 25, [], 25⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247311442 301989888 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 214792 (mod 262144): B = 247440466 (mod 301989888), clock 25, endpoint 105813155 + 129140163 z. -/
def route791 : Chain :=
  ⟨⟨247440466, 301989888⟩, 25, [], 25⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247440466 301989888 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 215181 (mod 262144): B = 247888594 (mod 301989888), clock 25, endpoint 11778311 + 14348907 z. -/
def route792 : Chain :=
  ⟨⟨247888594, 301989888⟩, 25, [], 25⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247888594 301989888 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 215698 (mod 262144): B = 248484178 (mod 301989888), clock 25, endpoint 35419826 + 43046721 z. -/
def route793 : Chain :=
  ⟨⟨248484178, 301989888⟩, 25, [], 25⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248484178 301989888 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 215793 (mod 262144): B = 248593618 (mod 301989888), clock 25, endpoint 11811809 + 14348907 z. -/
def route794 : Chain :=
  ⟨⟨248593618, 301989888⟩, 25, [], 25⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248593618 301989888 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 215878 (mod 262144): B = 248691538 (mod 301989888), clock 25, endpoint 11816462 + 14348907 z. -/
def route795 : Chain :=
  ⟨⟨248691538, 301989888⟩, 25, [], 25⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248691538 301989888 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 216306 (mod 262144): B = 249184594 (mod 301989888), clock 25, endpoint 11839889 + 14348907 z. -/
def route796 : Chain :=
  ⟨⟨249184594, 301989888⟩, 25, [], 25⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249184594 301989888 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 216386 (mod 262144): B = 249276754 (mod 301989888), clock 25, endpoint 35532803 + 43046721 z. -/
def route797 : Chain :=
  ⟨⟨249276754, 301989888⟩, 25, [], 25⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249276754 301989888 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 216506 (mod 262144): B = 249414994 (mod 301989888), clock 25, endpoint 106657523 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨249414994, 301989888⟩, 25, [], 25⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249414994 301989888 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 216703 (mod 262144): B = 249641938 (mod 301989888), clock 25, endpoint 35584859 + 43046721 z. -/
def route799 : Chain :=
  ⟨⟨249641938, 301989888⟩, 25, [], 25⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249641938 301989888 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 216709 (mod 262144): B = 249648850 (mod 301989888), clock 25, endpoint 11861948 + 14348907 z. -/
def route800 : Chain :=
  ⟨⟨249648850, 301989888⟩, 25, [], 25⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249648850 301989888 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 216942 (mod 262144): B = 249917266 (mod 301989888), clock 25, endpoint 106872311 + 129140163 z. -/
def route801 : Chain :=
  ⟨⟨249917266, 301989888⟩, 25, [], 25⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249917266 301989888 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 217016 (mod 262144): B = 250002514 (mod 301989888), clock 25, endpoint 35636255 + 43046721 z. -/
def route802 : Chain :=
  ⟨⟨250002514, 301989888⟩, 25, [], 25⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250002514 301989888 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 217039 (mod 262144): B = 250029010 (mod 301989888), clock 25, endpoint 11880011 + 14348907 z. -/
def route803 : Chain :=
  ⟨⟨250029010, 301989888⟩, 25, [], 25⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250029010 301989888 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 217742 (mod 262144): B = 250838866 (mod 301989888), clock 25, endpoint 35755472 + 43046721 z. -/
def route804 : Chain :=
  ⟨⟨250838866, 301989888⟩, 25, [], 25⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250838866 301989888 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 218031 (mod 262144): B = 251171794 (mod 301989888), clock 25, endpoint 35802929 + 43046721 z. -/
def route805 : Chain :=
  ⟨⟨251171794, 301989888⟩, 25, [], 25⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251171794 301989888 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 218206 (mod 262144): B = 251373394 (mod 301989888), clock 25, endpoint 35831666 + 43046721 z. -/
def route806 : Chain :=
  ⟨⟨251373394, 301989888⟩, 25, [], 25⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251373394 301989888 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 218878 (mod 262144): B = 252147538 (mod 301989888), clock 25, endpoint 35942015 + 43046721 z. -/
def route807 : Chain :=
  ⟨⟨252147538, 301989888⟩, 25, [], 25⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252147538 301989888 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 219727 (mod 262144): B = 253125586 (mod 301989888), clock 25, endpoint 108244289 + 129140163 z. -/
def route808 : Chain :=
  ⟨⟨253125586, 301989888⟩, 25, [], 25⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253125586 301989888 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 220333 (mod 262144): B = 253823698 (mod 301989888), clock 25, endpoint 12060314 + 14348907 z. -/
def route809 : Chain :=
  ⟨⟨253823698, 301989888⟩, 25, [], 25⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253823698 301989888 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 220746 (mod 262144): B = 254299474 (mod 301989888), clock 25, endpoint 36248759 + 43046721 z. -/
def route810 : Chain :=
  ⟨⟨254299474, 301989888⟩, 25, [], 25⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254299474 301989888 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 220792 (mod 262144): B = 254352466 (mod 301989888), clock 25, endpoint 36256313 + 43046721 z. -/
def route811 : Chain :=
  ⟨⟨254352466, 301989888⟩, 25, [], 25⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254352466 301989888 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 220906 (mod 262144): B = 254483794 (mod 301989888), clock 25, endpoint 36275033 + 43046721 z. -/
def route812 : Chain :=
  ⟨⟨254483794, 301989888⟩, 25, [], 25⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254483794 301989888 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 220967 (mod 262144): B = 254554066 (mod 301989888), clock 25, endpoint 36285050 + 43046721 z. -/
def route813 : Chain :=
  ⟨⟨254554066, 301989888⟩, 25, [], 25⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254554066 301989888 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 221168 (mod 262144): B = 254785618 (mod 301989888), clock 25, endpoint 12106019 + 14348907 z. -/
def route814 : Chain :=
  ⟨⟨254785618, 301989888⟩, 25, [], 25⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254785618 301989888 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 221240 (mod 262144): B = 254868562 (mod 301989888), clock 25, endpoint 36329879 + 43046721 z. -/
def route815 : Chain :=
  ⟨⟨254868562, 301989888⟩, 25, [], 25⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254868562 301989888 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 221302 (mod 262144): B = 254939986 (mod 301989888), clock 25, endpoint 12113354 + 14348907 z. -/
def route816 : Chain :=
  ⟨⟨254939986, 301989888⟩, 25, [], 25⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254939986 301989888 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 221510 (mod 262144): B = 255179602 (mod 301989888), clock 25, endpoint 12124739 + 14348907 z. -/
def route817 : Chain :=
  ⟨⟨255179602, 301989888⟩, 25, [], 25⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255179602 301989888 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 221620 (mod 262144): B = 255306322 (mod 301989888), clock 25, endpoint 12130760 + 14348907 z. -/
def route818 : Chain :=
  ⟨⟨255306322, 301989888⟩, 25, [], 25⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255306322 301989888 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 222243 (mod 262144): B = 256024018 (mod 301989888), clock 25, endpoint 12164861 + 14348907 z. -/
def route819 : Chain :=
  ⟨⟨256024018, 301989888⟩, 25, [], 25⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256024018 301989888 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 222258 (mod 262144): B = 256041298 (mod 301989888), clock 25, endpoint 36497045 + 43046721 z. -/
def route820 : Chain :=
  ⟨⟨256041298, 301989888⟩, 25, [], 25⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256041298 301989888 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 222323 (mod 262144): B = 256116178 (mod 301989888), clock 25, endpoint 36507719 + 43046721 z. -/
def route821 : Chain :=
  ⟨⟨256116178, 301989888⟩, 25, [], 25⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256116178 301989888 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 222771 (mod 262144): B = 256632274 (mod 301989888), clock 25, endpoint 36581285 + 43046721 z. -/
def route822 : Chain :=
  ⟨⟨256632274, 301989888⟩, 25, [], 25⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256632274 301989888 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 222787 (mod 262144): B = 256650706 (mod 301989888), clock 25, endpoint 36583913 + 43046721 z. -/
def route823 : Chain :=
  ⟨⟨256650706, 301989888⟩, 25, [], 25⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256650706 301989888 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 223171 (mod 262144): B = 257093074 (mod 301989888), clock 25, endpoint 12215657 + 14348907 z. -/
def route824 : Chain :=
  ⟨⟨257093074, 301989888⟩, 25, [], 25⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257093074 301989888 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 223379 (mod 262144): B = 257332690 (mod 301989888), clock 25, endpoint 12227042 + 14348907 z. -/
def route825 : Chain :=
  ⟨⟨257332690, 301989888⟩, 25, [], 25⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257332690 301989888 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 223398 (mod 262144): B = 257354578 (mod 301989888), clock 25, endpoint 36684245 + 43046721 z. -/
def route826 : Chain :=
  ⟨⟨257354578, 301989888⟩, 25, [], 25⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257354578 301989888 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 223481 (mod 262144): B = 257450194 (mod 301989888), clock 25, endpoint 4077542 + 4782969 z. -/
def route827 : Chain :=
  ⟨⟨257450194, 301989888⟩, 25, [], 25⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257450194 301989888 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 223599 (mod 262144): B = 257586130 (mod 301989888), clock 25, endpoint 12239084 + 14348907 z. -/
def route828 : Chain :=
  ⟨⟨257586130, 301989888⟩, 25, [], 25⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257586130 301989888 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 223783 (mod 262144): B = 257798098 (mod 301989888), clock 25, endpoint 110242397 + 129140163 z. -/
def route829 : Chain :=
  ⟨⟨257798098, 301989888⟩, 25, [], 25⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257798098 301989888 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 224739 (mod 262144): B = 258899410 (mod 301989888), clock 25, endpoint 1366832 + 1594323 z. -/
def route830 : Chain :=
  ⟨⟨258899410, 301989888⟩, 25, [], 25⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258899410 301989888 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 224815 (mod 262144): B = 258986962 (mod 301989888), clock 25, endpoint 36916931 + 43046721 z. -/
def route831 : Chain :=
  ⟨⟨258986962, 301989888⟩, 25, [], 25⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258986962 301989888 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 225749 (mod 262144): B = 260062930 (mod 301989888), clock 25, endpoint 12356768 + 14348907 z. -/
def route832 : Chain :=
  ⟨⟨260062930, 301989888⟩, 25, [], 25⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260062930 301989888 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 225871 (mod 262144): B = 260203474 (mod 301989888), clock 25, endpoint 12363446 + 14348907 z. -/
def route833 : Chain :=
  ⟨⟨260203474, 301989888⟩, 25, [], 25⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260203474 301989888 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 226104 (mod 262144): B = 260471890 (mod 301989888), clock 25, endpoint 111385793 + 129140163 z. -/
def route834 : Chain :=
  ⟨⟨260471890, 301989888⟩, 25, [], 25⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260471890 301989888 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 226193 (mod 262144): B = 260574418 (mod 301989888), clock 25, endpoint 4127024 + 4782969 z. -/
def route835 : Chain :=
  ⟨⟨260574418, 301989888⟩, 25, [], 25⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260574418 301989888 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 226323 (mod 262144): B = 260724178 (mod 301989888), clock 25, endpoint 12388187 + 14348907 z. -/
def route836 : Chain :=
  ⟨⟨260724178, 301989888⟩, 25, [], 25⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260724178 301989888 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 226579 (mod 262144): B = 261019090 (mod 301989888), clock 25, endpoint 12402200 + 14348907 z. -/
def route837 : Chain :=
  ⟨⟨261019090, 301989888⟩, 25, [], 25⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261019090 301989888 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 226727 (mod 262144): B = 261189586 (mod 301989888), clock 25, endpoint 111692702 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨261189586, 301989888⟩, 25, [], 25⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261189586 301989888 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 227422 (mod 262144): B = 261990226 (mod 301989888), clock 25, endpoint 12448343 + 14348907 z. -/
def route839 : Chain :=
  ⟨⟨261990226, 301989888⟩, 25, [], 25⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261990226 301989888 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 227975 (mod 262144): B = 262627282 (mod 301989888), clock 25, endpoint 37435835 + 43046721 z. -/
def route840 : Chain :=
  ⟨⟨262627282, 301989888⟩, 25, [], 25⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262627282 301989888 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 228795 (mod 262144): B = 263571922 (mod 301989888), clock 25, endpoint 4174499 + 4782969 z. -/
def route841 : Chain :=
  ⟨⟨263571922, 301989888⟩, 25, [], 25⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263571922 301989888 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 228803 (mod 262144): B = 263581138 (mod 301989888), clock 25, endpoint 12523934 + 14348907 z. -/
def route842 : Chain :=
  ⟨⟨263581138, 301989888⟩, 25, [], 25⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263581138 301989888 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 228818 (mod 262144): B = 263598418 (mod 301989888), clock 25, endpoint 37574264 + 43046721 z. -/
def route843 : Chain :=
  ⟨⟨263598418, 301989888⟩, 25, [], 25⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263598418 301989888 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 229023 (mod 262144): B = 263834578 (mod 301989888), clock 25, endpoint 12535976 + 14348907 z. -/
def route844 : Chain :=
  ⟨⟨263834578, 301989888⟩, 25, [], 25⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263834578 301989888 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 229719 (mod 262144): B = 264636370 (mod 301989888), clock 25, endpoint 12574073 + 14348907 z. -/
def route845 : Chain :=
  ⟨⟨264636370, 301989888⟩, 25, [], 25⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264636370 301989888 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 229731 (mod 262144): B = 264650194 (mod 301989888), clock 25, endpoint 12574730 + 14348907 z. -/
def route846 : Chain :=
  ⟨⟨264650194, 301989888⟩, 25, [], 25⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264650194 301989888 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 229829 (mod 262144): B = 264763090 (mod 301989888), clock 25, endpoint 12580094 + 14348907 z. -/
def route847 : Chain :=
  ⟨⟨264763090, 301989888⟩, 25, [], 25⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264763090 301989888 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 230129 (mod 262144): B = 265108690 (mod 301989888), clock 25, endpoint 37789544 + 43046721 z. -/
def route848 : Chain :=
  ⟨⟨265108690, 301989888⟩, 25, [], 25⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265108690 301989888 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 230208 (mod 262144): B = 265199698 (mod 301989888), clock 25, endpoint 12600839 + 14348907 z. -/
def route849 : Chain :=
  ⟨⟨265199698, 301989888⟩, 25, [], 25⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265199698 301989888 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 230355 (mod 262144): B = 265369042 (mod 301989888), clock 25, endpoint 113479967 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨265369042, 301989888⟩, 25, [], 25⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265369042 301989888 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 230391 (mod 262144): B = 265410514 (mod 301989888), clock 25, endpoint 12610856 + 14348907 z. -/
def route851 : Chain :=
  ⟨⟨265410514, 301989888⟩, 25, [], 25⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265410514 301989888 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 230647 (mod 262144): B = 265705426 (mod 301989888), clock 25, endpoint 12624869 + 14348907 z. -/
def route852 : Chain :=
  ⟨⟨265705426, 301989888⟩, 25, [], 25⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265705426 301989888 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 231479 (mod 262144): B = 266663890 (mod 301989888), clock 25, endpoint 114033683 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨266663890, 301989888⟩, 25, [], 25⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266663890 301989888 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 232211 (mod 262144): B = 267507154 (mod 301989888), clock 25, endpoint 12710477 + 14348907 z. -/
def route854 : Chain :=
  ⟨⟨267507154, 301989888⟩, 25, [], 25⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267507154 301989888 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 232487 (mod 262144): B = 267825106 (mod 301989888), clock 25, endpoint 343590761 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨267825106, 301989888⟩, 25, [], 25⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267825106 301989888 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 232552 (mod 262144): B = 267899986 (mod 301989888), clock 25, endpoint 38187425 + 43046721 z. -/
def route856 : Chain :=
  ⟨⟨267899986, 301989888⟩, 25, [], 25⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267899986 301989888 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 233205 (mod 262144): B = 268652242 (mod 301989888), clock 25, endpoint 1418321 + 1594323 z. -/
def route857 : Chain :=
  ⟨⟨268652242, 301989888⟩, 25, [], 25⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268652242 301989888 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 233268 (mod 262144): B = 268724818 (mod 301989888), clock 25, endpoint 38305001 + 43046721 z. -/
def route858 : Chain :=
  ⟨⟨268724818, 301989888⟩, 25, [], 25⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268724818 301989888 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 233342 (mod 262144): B = 268810066 (mod 301989888), clock 25, endpoint 344854361 + 387420489 z. -/
def route859 : Chain :=
  ⟨⟨268810066, 301989888⟩, 25, [], 25⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268810066 301989888 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 233647 (mod 262144): B = 269161426 (mod 301989888), clock 25, endpoint 38367236 + 43046721 z. -/
def route860 : Chain :=
  ⟨⟨269161426, 301989888⟩, 25, [], 25⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269161426 301989888 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 233669 (mod 262144): B = 269186770 (mod 301989888), clock 25, endpoint 4263428 + 4782969 z. -/
def route861 : Chain :=
  ⟨⟨269186770, 301989888⟩, 25, [], 25⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269186770 301989888 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 233797 (mod 262144): B = 269334226 (mod 301989888), clock 25, endpoint 12797291 + 14348907 z. -/
def route862 : Chain :=
  ⟨⟨269334226, 301989888⟩, 25, [], 25⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269334226 301989888 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 234087 (mod 262144): B = 269668306 (mod 301989888), clock 25, endpoint 38439488 + 43046721 z. -/
def route863 : Chain :=
  ⟨⟨269668306, 301989888⟩, 25, [], 25⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269668306 301989888 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 234117 (mod 262144): B = 269702866 (mod 301989888), clock 25, endpoint 12814805 + 14348907 z. -/
def route864 : Chain :=
  ⟨⟨269702866, 301989888⟩, 25, [], 25⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269702866 301989888 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 235046 (mod 262144): B = 270773074 (mod 301989888), clock 25, endpoint 115790897 + 129140163 z. -/
def route865 : Chain :=
  ⟨⟨270773074, 301989888⟩, 25, [], 25⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270773074 301989888 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 235135 (mod 262144): B = 270875602 (mod 301989888), clock 25, endpoint 4290176 + 4782969 z. -/
def route866 : Chain :=
  ⟨⟨270875602, 301989888⟩, 25, [], 25⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270875602 301989888 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 235241 (mod 262144): B = 270997714 (mod 301989888), clock 25, endpoint 12876329 + 14348907 z. -/
def route867 : Chain :=
  ⟨⟨270997714, 301989888⟩, 25, [], 25⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270997714 301989888 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 235443 (mod 262144): B = 271230418 (mod 301989888), clock 25, endpoint 38662157 + 43046721 z. -/
def route868 : Chain :=
  ⟨⟨271230418, 301989888⟩, 25, [], 25⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271230418 301989888 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 235583 (mod 262144): B = 271391698 (mod 301989888), clock 25, endpoint 12895049 + 14348907 z. -/
def route869 : Chain :=
  ⟨⟨271391698, 301989888⟩, 25, [], 25⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271391698 301989888 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 235674 (mod 262144): B = 271496530 (mod 301989888), clock 25, endpoint 38700089 + 43046721 z. -/
def route870 : Chain :=
  ⟨⟨271496530, 301989888⟩, 25, [], 25⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271496530 301989888 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 236244 (mod 262144): B = 272153170 (mod 301989888), clock 25, endpoint 38793689 + 43046721 z. -/
def route871 : Chain :=
  ⟨⟨272153170, 301989888⟩, 25, [], 25⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272153170 301989888 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 236499 (mod 262144): B = 272446930 (mod 301989888), clock 25, endpoint 12945188 + 14348907 z. -/
def route872 : Chain :=
  ⟨⟨272446930, 301989888⟩, 25, [], 25⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272446930 301989888 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 236903 (mod 262144): B = 272912338 (mod 301989888), clock 25, endpoint 116705711 + 129140163 z. -/
def route873 : Chain :=
  ⟨⟨272912338, 301989888⟩, 25, [], 25⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272912338 301989888 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 236933 (mod 262144): B = 272946898 (mod 301989888), clock 25, endpoint 38906831 + 43046721 z. -/
def route874 : Chain :=
  ⟨⟨272946898, 301989888⟩, 25, [], 25⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272946898 301989888 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 236951 (mod 262144): B = 272967634 (mod 301989888), clock 25, endpoint 12969929 + 14348907 z. -/
def route875 : Chain :=
  ⟨⟨272967634, 301989888⟩, 25, [], 25⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272967634 301989888 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 237186 (mod 262144): B = 273238354 (mod 301989888), clock 25, endpoint 38948375 + 43046721 z. -/
def route876 : Chain :=
  ⟨⟨273238354, 301989888⟩, 25, [], 25⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273238354 301989888 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 237422 (mod 262144): B = 273510226 (mod 301989888), clock 25, endpoint 38987129 + 43046721 z. -/
def route877 : Chain :=
  ⟨⟨273510226, 301989888⟩, 25, [], 25⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273510226 301989888 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 237886 (mod 262144): B = 274044754 (mod 301989888), clock 25, endpoint 39063323 + 43046721 z. -/
def route878 : Chain :=
  ⟨⟨274044754, 301989888⟩, 25, [], 25⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274044754 301989888 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 237935 (mod 262144): B = 274101202 (mod 301989888), clock 25, endpoint 39071369 + 43046721 z. -/
def route879 : Chain :=
  ⟨⟨274101202, 301989888⟩, 25, [], 25⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274101202 301989888 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 238014 (mod 262144): B = 274192210 (mod 301989888), clock 25, endpoint 13028114 + 14348907 z. -/
def route880 : Chain :=
  ⟨⟨274192210, 301989888⟩, 25, [], 25⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274192210 301989888 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 238501 (mod 262144): B = 274753234 (mod 301989888), clock 25, endpoint 39164312 + 43046721 z. -/
def route881 : Chain :=
  ⟨⟨274753234, 301989888⟩, 25, [], 25⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274753234 301989888 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 239224 (mod 262144): B = 275586130 (mod 301989888), clock 25, endpoint 117849107 + 129140163 z. -/
def route882 : Chain :=
  ⟨⟨275586130, 301989888⟩, 25, [], 25⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275586130 301989888 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 239242 (mod 262144): B = 275606866 (mod 301989888), clock 25, endpoint 39285992 + 43046721 z. -/
def route883 : Chain :=
  ⟨⟨275606866, 301989888⟩, 25, [], 25⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275606866 301989888 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 239407 (mod 262144): B = 275796946 (mod 301989888), clock 25, endpoint 117939260 + 129140163 z. -/
def route884 : Chain :=
  ⟨⟨275796946, 301989888⟩, 25, [], 25⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275796946 301989888 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 239411 (mod 262144): B = 275801554 (mod 301989888), clock 25, endpoint 117941228 + 129140163 z. -/
def route885 : Chain :=
  ⟨⟨275801554, 301989888⟩, 25, [], 25⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275801554 301989888 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 239431 (mod 262144): B = 275824594 (mod 301989888), clock 25, endpoint 13105676 + 14348907 z. -/
def route886 : Chain :=
  ⟨⟨275824594, 301989888⟩, 25, [], 25⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275824594 301989888 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 239699 (mod 262144): B = 276133330 (mod 301989888), clock 25, endpoint 13120346 + 14348907 z. -/
def route887 : Chain :=
  ⟨⟨276133330, 301989888⟩, 25, [], 25⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276133330 301989888 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 240686 (mod 262144): B = 277270354 (mod 301989888), clock 25, endpoint 118569332 + 129140163 z. -/
def route888 : Chain :=
  ⟨⟨277270354, 301989888⟩, 25, [], 25⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277270354 301989888 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 240858 (mod 262144): B = 277468498 (mod 301989888), clock 25, endpoint 118654064 + 129140163 z. -/
def route889 : Chain :=
  ⟨⟨277468498, 301989888⟩, 25, [], 25⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277468498 301989888 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 241190 (mod 262144): B = 277850962 (mod 301989888), clock 25, endpoint 13201958 + 14348907 z. -/
def route890 : Chain :=
  ⟨⟨277850962, 301989888⟩, 25, [], 25⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277850962 301989888 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 241203 (mod 262144): B = 277865938 (mod 301989888), clock 25, endpoint 118824023 + 129140163 z. -/
def route891 : Chain :=
  ⟨⟨277865938, 301989888⟩, 25, [], 25⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277865938 301989888 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 241490 (mod 262144): B = 278196562 (mod 301989888), clock 25, endpoint 39655136 + 43046721 z. -/
def route892 : Chain :=
  ⟨⟨278196562, 301989888⟩, 25, [], 25⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278196562 301989888 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 242804 (mod 262144): B = 279710290 (mod 301989888), clock 25, endpoint 39870908 + 43046721 z. -/
def route893 : Chain :=
  ⟨⟨279710290, 301989888⟩, 25, [], 25⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279710290 301989888 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 242834 (mod 262144): B = 279744850 (mod 301989888), clock 25, endpoint 358882508 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨279744850, 301989888⟩, 25, [], 25⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279744850 301989888 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 243279 (mod 262144): B = 280257490 (mod 301989888), clock 25, endpoint 13316303 + 14348907 z. -/
def route895 : Chain :=
  ⟨⟨280257490, 301989888⟩, 25, [], 25⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280257490 301989888 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 243288 (mod 262144): B = 280267858 (mod 301989888), clock 25, endpoint 119851157 + 129140163 z. -/
def route896 : Chain :=
  ⟨⟨280267858, 301989888⟩, 25, [], 25⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280267858 301989888 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 243298 (mod 262144): B = 280279378 (mod 301989888), clock 25, endpoint 39952028 + 43046721 z. -/
def route897 : Chain :=
  ⟨⟨280279378, 301989888⟩, 25, [], 25⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280279378 301989888 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 243359 (mod 262144): B = 280349650 (mod 301989888), clock 25, endpoint 39962045 + 43046721 z. -/
def route898 : Chain :=
  ⟨⟨280349650, 301989888⟩, 25, [], 25⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280349650 301989888 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 244534 (mod 262144): B = 281703250 (mod 301989888), clock 25, endpoint 120464975 + 129140163 z. -/
def route899 : Chain :=
  ⟨⟨281703250, 301989888⟩, 25, [], 25⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281703250 301989888 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 244768 (mod 262144): B = 281972818 (mod 301989888), clock 25, endpoint 40193417 + 43046721 z. -/
def route900 : Chain :=
  ⟨⟨281972818, 301989888⟩, 25, [], 25⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281972818 301989888 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 245013 (mod 262144): B = 282255058 (mod 301989888), clock 25, endpoint 13411217 + 14348907 z. -/
def route901 : Chain :=
  ⟨⟨282255058, 301989888⟩, 25, [], 25⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282255058 301989888 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 245102 (mod 262144): B = 282357586 (mod 301989888), clock 25, endpoint 40248263 + 43046721 z. -/
def route902 : Chain :=
  ⟨⟨282357586, 301989888⟩, 25, [], 25⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282357586 301989888 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 245551 (mod 262144): B = 282874834 (mod 301989888), clock 25, endpoint 13440665 + 14348907 z. -/
def route903 : Chain :=
  ⟨⟨282874834, 301989888⟩, 25, [], 25⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282874834 301989888 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 245637 (mod 262144): B = 282973906 (mod 301989888), clock 25, endpoint 121008350 + 129140163 z. -/
def route904 : Chain :=
  ⟨⟨282973906, 301989888⟩, 25, [], 25⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282973906 301989888 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 245673 (mod 262144): B = 283015378 (mod 301989888), clock 25, endpoint 13447343 + 14348907 z. -/
def route905 : Chain :=
  ⟨⟨283015378, 301989888⟩, 25, [], 25⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283015378 301989888 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 246362 (mod 262144): B = 283809106 (mod 301989888), clock 25, endpoint 121365503 + 129140163 z. -/
def route906 : Chain :=
  ⟨⟨283809106, 301989888⟩, 25, [], 25⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283809106 301989888 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 246407 (mod 262144): B = 283860946 (mod 301989888), clock 25, endpoint 121387673 + 129140163 z. -/
def route907 : Chain :=
  ⟨⟨283860946, 301989888⟩, 25, [], 25⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283860946 301989888 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 246584 (mod 262144): B = 284064850 (mod 301989888), clock 25, endpoint 40491623 + 43046721 z. -/
def route908 : Chain :=
  ⟨⟨284064850, 301989888⟩, 25, [], 25⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284064850 301989888 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 246872 (mod 262144): B = 284396626 (mod 301989888), clock 25, endpoint 40538915 + 43046721 z. -/
def route909 : Chain :=
  ⟨⟨284396626, 301989888⟩, 25, [], 25⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284396626 301989888 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 247207 (mod 262144): B = 284782546 (mod 301989888), clock 25, endpoint 40593926 + 43046721 z. -/
def route910 : Chain :=
  ⟨⟨284782546, 301989888⟩, 25, [], 25⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284782546 301989888 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 247246 (mod 262144): B = 284827474 (mod 301989888), clock 25, endpoint 121800989 + 129140163 z. -/
def route911 : Chain :=
  ⟨⟨284827474, 301989888⟩, 25, [], 25⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284827474 301989888 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 247250 (mod 262144): B = 284832082 (mod 301989888), clock 25, endpoint 121802960 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨284832082, 301989888⟩, 25, [], 25⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284832082 301989888 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 247750 (mod 262144): B = 285408082 (mod 301989888), clock 25, endpoint 13561031 + 14348907 z. -/
def route913 : Chain :=
  ⟨⟨285408082, 301989888⟩, 25, [], 25⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285408082 301989888 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 248050 (mod 262144): B = 285753682 (mod 301989888), clock 25, endpoint 40732355 + 43046721 z. -/
def route914 : Chain :=
  ⟨⟨285753682, 301989888⟩, 25, [], 25⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285753682 301989888 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 248118 (mod 262144): B = 285832018 (mod 301989888), clock 25, endpoint 40743521 + 43046721 z. -/
def route915 : Chain :=
  ⟨⟨285832018, 301989888⟩, 25, [], 25⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285832018 301989888 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 248165 (mod 262144): B = 285886162 (mod 301989888), clock 25, endpoint 13583747 + 14348907 z. -/
def route916 : Chain :=
  ⟨⟨285886162, 301989888⟩, 25, [], 25⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285886162 301989888 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 248184 (mod 262144): B = 285908050 (mod 301989888), clock 25, endpoint 40754360 + 43046721 z. -/
def route917 : Chain :=
  ⟨⟨285908050, 301989888⟩, 25, [], 25⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285908050 301989888 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 248339 (mod 262144): B = 286086610 (mod 301989888), clock 25, endpoint 40779812 + 43046721 z. -/
def route918 : Chain :=
  ⟨⟨286086610, 301989888⟩, 25, [], 25⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286086610 301989888 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 248642 (mod 262144): B = 286435666 (mod 301989888), clock 25, endpoint 13609856 + 14348907 z. -/
def route919 : Chain :=
  ⟨⟨286435666, 301989888⟩, 25, [], 25⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286435666 301989888 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 249011 (mod 262144): B = 286860754 (mod 301989888), clock 25, endpoint 40890161 + 43046721 z. -/
def route920 : Chain :=
  ⟨⟨286860754, 301989888⟩, 25, [], 25⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286860754 301989888 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 249848 (mod 262144): B = 287824978 (mod 301989888), clock 25, endpoint 123082814 + 129140163 z. -/
def route921 : Chain :=
  ⟨⟨287824978, 301989888⟩, 25, [], 25⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287824978 301989888 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 249854 (mod 262144): B = 287831890 (mod 301989888), clock 25, endpoint 41028590 + 43046721 z. -/
def route922 : Chain :=
  ⟨⟨287831890, 301989888⟩, 25, [], 25⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287831890 301989888 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 249919 (mod 262144): B = 287906770 (mod 301989888), clock 25, endpoint 41039264 + 43046721 z. -/
def route923 : Chain :=
  ⟨⟨287906770, 301989888⟩, 25, [], 25⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287906770 301989888 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 250071 (mod 262144): B = 288081874 (mod 301989888), clock 25, endpoint 13688075 + 14348907 z. -/
def route924 : Chain :=
  ⟨⟨288081874, 301989888⟩, 25, [], 25⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288081874 301989888 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 250414 (mod 262144): B = 288477010 (mod 301989888), clock 25, endpoint 123361643 + 129140163 z. -/
def route925 : Chain :=
  ⟨⟨288477010, 301989888⟩, 25, [], 25⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288477010 301989888 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 250792 (mod 262144): B = 288912466 (mod 301989888), clock 25, endpoint 13727540 + 14348907 z. -/
def route926 : Chain :=
  ⟨⟨288912466, 301989888⟩, 25, [], 25⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288912466 301989888 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 250830 (mod 262144): B = 288956242 (mod 301989888), clock 25, endpoint 41188859 + 43046721 z. -/
def route927 : Chain :=
  ⟨⟨288956242, 301989888⟩, 25, [], 25⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288956242 301989888 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 251006 (mod 262144): B = 289158994 (mod 301989888), clock 25, endpoint 41217761 + 43046721 z. -/
def route928 : Chain :=
  ⟨⟨289158994, 301989888⟩, 25, [], 25⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289158994 301989888 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 251134 (mod 262144): B = 289306450 (mod 301989888), clock 25, endpoint 13746260 + 14348907 z. -/
def route929 : Chain :=
  ⟨⟨289306450, 301989888⟩, 25, [], 25⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289306450 301989888 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 251700 (mod 262144): B = 289958482 (mod 301989888), clock 25, endpoint 4592414 + 4782969 z. -/
def route930 : Chain :=
  ⟨⟨289958482, 301989888⟩, 25, [], 25⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289958482 301989888 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 251734 (mod 262144): B = 289997650 (mod 301989888), clock 25, endpoint 41337305 + 43046721 z. -/
def route931 : Chain :=
  ⟨⟨289997650, 301989888⟩, 25, [], 25⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289997650 301989888 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 252008 (mod 262144): B = 290313298 (mod 301989888), clock 25, endpoint 41382299 + 43046721 z. -/
def route932 : Chain :=
  ⟨⟨290313298, 301989888⟩, 25, [], 25⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290313298 301989888 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 252350 (mod 262144): B = 290707282 (mod 301989888), clock 25, endpoint 41438459 + 43046721 z. -/
def route933 : Chain :=
  ⟨⟨290707282, 301989888⟩, 25, [], 25⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290707282 301989888 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 252407 (mod 262144): B = 290772946 (mod 301989888), clock 25, endpoint 41447819 + 43046721 z. -/
def route934 : Chain :=
  ⟨⟨290772946, 301989888⟩, 25, [], 25⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290772946 301989888 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 253079 (mod 262144): B = 291547090 (mod 301989888), clock 25, endpoint 41558168 + 43046721 z. -/
def route935 : Chain :=
  ⟨⟨291547090, 301989888⟩, 25, [], 25⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291547090 301989888 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 253432 (mod 262144): B = 291953746 (mod 301989888), clock 25, endpoint 41616134 + 43046721 z. -/
def route936 : Chain :=
  ⟨⟨291953746, 301989888⟩, 25, [], 25⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291953746 301989888 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 253656 (mod 262144): B = 292211794 (mod 301989888), clock 25, endpoint 41652917 + 43046721 z. -/
def route937 : Chain :=
  ⟨⟨292211794, 301989888⟩, 25, [], 25⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292211794 301989888 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 253662 (mod 262144): B = 292218706 (mod 301989888), clock 25, endpoint 13884635 + 14348907 z. -/
def route938 : Chain :=
  ⟨⟨292218706, 301989888⟩, 25, [], 25⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292218706 301989888 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 253675 (mod 262144): B = 292233682 (mod 301989888), clock 25, endpoint 13885346 + 14348907 z. -/
def route939 : Chain :=
  ⟨⟨292233682, 301989888⟩, 25, [], 25⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292233682 301989888 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 253797 (mod 262144): B = 292374226 (mod 301989888), clock 25, endpoint 13892024 + 14348907 z. -/
def route940 : Chain :=
  ⟨⟨292374226, 301989888⟩, 25, [], 25⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292374226 301989888 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 253907 (mod 262144): B = 292500946 (mod 301989888), clock 25, endpoint 13898045 + 14348907 z. -/
def route941 : Chain :=
  ⟨⟨292500946, 301989888⟩, 25, [], 25⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292500946 301989888 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 254231 (mod 262144): B = 292874194 (mod 301989888), clock 25, endpoint 41747339 + 43046721 z. -/
def route942 : Chain :=
  ⟨⟨292874194, 301989888⟩, 25, [], 25⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292874194 301989888 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 254262 (mod 262144): B = 292909906 (mod 301989888), clock 25, endpoint 125257286 + 129140163 z. -/
def route943 : Chain :=
  ⟨⟨292909906, 301989888⟩, 25, [], 25⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292909906 301989888 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 254725 (mod 262144): B = 293443282 (mod 301989888), clock 25, endpoint 13942820 + 14348907 z. -/
def route944 : Chain :=
  ⟨⟨293443282, 301989888⟩, 25, [], 25⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293443282 301989888 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 255055 (mod 262144): B = 293823442 (mod 301989888), clock 25, endpoint 13960883 + 14348907 z. -/
def route945 : Chain :=
  ⟨⟨293823442, 301989888⟩, 25, [], 25⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293823442 301989888 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 255123 (mod 262144): B = 293901778 (mod 301989888), clock 25, endpoint 41893814 + 43046721 z. -/
def route946 : Chain :=
  ⟨⟨293901778, 301989888⟩, 25, [], 25⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293901778 301989888 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 255240 (mod 262144): B = 294036562 (mod 301989888), clock 25, endpoint 41913026 + 43046721 z. -/
def route947 : Chain :=
  ⟨⟨294036562, 301989888⟩, 25, [], 25⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294036562 301989888 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 255367 (mod 262144): B = 294182866 (mod 301989888), clock 25, endpoint 41933882 + 43046721 z. -/
def route948 : Chain :=
  ⟨⟨294182866, 301989888⟩, 25, [], 25⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294182866 301989888 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 256414 (mod 262144): B = 295389010 (mod 301989888), clock 25, endpoint 42105809 + 43046721 z. -/
def route949 : Chain :=
  ⟨⟨295389010, 301989888⟩, 25, [], 25⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295389010 301989888 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 256943 (mod 262144): B = 295998418 (mod 301989888), clock 25, endpoint 42192677 + 43046721 z. -/
def route950 : Chain :=
  ⟨⟨295998418, 301989888⟩, 25, [], 25⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295998418 301989888 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 257031 (mod 262144): B = 296099794 (mod 301989888), clock 25, endpoint 126621380 + 129140163 z. -/
def route951 : Chain :=
  ⟨⟨296099794, 301989888⟩, 25, [], 25⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296099794 301989888 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 257255 (mod 262144): B = 296357842 (mod 301989888), clock 25, endpoint 1140585563 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨296357842, 301989888⟩, 25, [], 25⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296357842 301989888 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 257614 (mod 262144): B = 296771410 (mod 301989888), clock 25, endpoint 42302861 + 43046721 z. -/
def route953 : Chain :=
  ⟨⟨296771410, 301989888⟩, 25, [], 25⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296771410 301989888 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 257615 (mod 262144): B = 296772562 (mod 301989888), clock 25, endpoint 42303026 + 43046721 z. -/
def route954 : Chain :=
  ⟨⟨296772562, 301989888⟩, 25, [], 25⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296772562 301989888 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 258181 (mod 262144): B = 297424594 (mod 301989888), clock 25, endpoint 42395969 + 43046721 z. -/
def route955 : Chain :=
  ⟨⟨297424594, 301989888⟩, 25, [], 25⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297424594 301989888 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 258598 (mod 262144): B = 297904978 (mod 301989888), clock 25, endpoint 14154815 + 14348907 z. -/
def route956 : Chain :=
  ⟨⟨297904978, 301989888⟩, 25, [], 25⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297904978 301989888 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 258659 (mod 262144): B = 297975250 (mod 301989888), clock 25, endpoint 14158154 + 14348907 z. -/
def route957 : Chain :=
  ⟨⟨297975250, 301989888⟩, 25, [], 25⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297975250 301989888 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 258967 (mod 262144): B = 298330066 (mod 301989888), clock 25, endpoint 42525038 + 43046721 z. -/
def route958 : Chain :=
  ⟨⟨298330066, 301989888⟩, 25, [], 25⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298330066 301989888 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 259704 (mod 262144): B = 299179090 (mod 301989888), clock 25, endpoint 42646061 + 43046721 z. -/
def route959 : Chain :=
  ⟨⟨299179090, 301989888⟩, 25, [], 25⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299179090 301989888 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 260615 (mod 262144): B = 300228562 (mod 301989888), clock 25, endpoint 42795656 + 43046721 z. -/
def route960 : Chain :=
  ⟨⟨300228562, 301989888⟩, 25, [], 25⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300228562 301989888 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 260663 (mod 262144): B = 300283858 (mod 301989888), clock 25, endpoint 128410616 + 129140163 z. -/
def route961 : Chain :=
  ⟨⟨300283858, 301989888⟩, 25, [], 25⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300283858 301989888 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 260677 (mod 262144): B = 300299986 (mod 301989888), clock 25, endpoint 4756205 + 4782969 z. -/
def route962 : Chain :=
  ⟨⟨300299986, 301989888⟩, 25, [], 25⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300299986 301989888 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 261290 (mod 262144): B = 301006162 (mod 301989888), clock 25, endpoint 128719493 + 129140163 z. -/
def route963 : Chain :=
  ⟨⟨301006162, 301989888⟩, 25, [], 25⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301006162 301989888 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 261463 (mod 262144): B = 301205458 (mod 301989888), clock 25, endpoint 42934907 + 43046721 z. -/
def route964 : Chain :=
  ⟨⟨301205458, 301989888⟩, 25, [], 25⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301205458 301989888 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 261634 (mod 262144): B = 301402450 (mod 301989888), clock 25, endpoint 42962987 + 43046721 z. -/
def route965 : Chain :=
  ⟨⟨301402450, 301989888⟩, 25, [], 25⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301402450 301989888 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 261683 (mod 262144): B = 301458898 (mod 301989888), clock 25, endpoint 42971033 + 43046721 z. -/
def route966 : Chain :=
  ⟨⟨301458898, 301989888⟩, 25, [], 25⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301458898 301989888 :=
  path (face J) hinv route966 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth18
