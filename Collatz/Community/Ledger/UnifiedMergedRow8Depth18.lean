import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) depth 18: 788 merged classes

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(through UnifiedMergedRow8Depth17 n-020c261a61); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 1365, 1498, 1701, 1763, 2743, 3114, 3171, 3342, 3847, 3965, 4038, 4299, 4381, 4663, 4679, 4702, 4923, 5091, 5175, 5319, 5426, 5722, 5885, 6787, 7034, 7173, 8006, 8730, 10243, 10709, 10926, 11262, 11482, 11502, 11826, 12178, 12291, 12709, 13310, 14150, 14215, 14874, 15307, 15621, 15629, 15685, 16293, 16570, 16853, 16878, 17143, 17274, 17330, 17431, 17795, 17818, 18158, 18405, 19290, 19797, 20197, 20359, 20711, 20874, 20963, 21605, 21773, 21829, 22366, 22397, 22462, 22647, 23869, 23941, 24099, 24794, 24830, 25223, 26430, 26630, 26938, 27107, 27485, 27818, 28363, 28519, 29134, 29690, 29830, 30085, 30258, 30279, 30851, 30859, 31182, 32746, 33082, 33214, 33347, 33477, 33627, 33842, 34218, 34558, 34715, 34725, 35802, 35821, 36109, 36366, 36606, 36890, 36982, 37047, 37179, 37575, 37722, 38294, 38327, 38586, 38659, 38869, 39306, 39722, 39982, 40515, 40803, 41074, 41306, 41355, 41563, 41582, 42262, 42474, 43031, 43845, 44522, 44730, 44939, 45245, 45827, 46114, 46282, 46770, 47130, 47287, 47879, 48331, 49034, 49046, 49109, 49989, 50034, 50506, 50630, 50755, 50819, 51082, 51442, 51515, 51570, 52189, 52503, 52650, 53251, 54669, 55493, 55514, 55963, 56046, 56234, 56266, 56547, 56581, 56951, 57093, 57117, 57742, 58094, 58342, 58507, 58589, 59098, 59546, 59651, 60021, 60135, 60354, 60983, 61525, 61590, 61637, 61946, 62139, 62455, 63333, 63527, 63677, 64074, 64093, 64187, 64391, 64535, 65202, 65861, 66501, 66566, 66845, 66915, 67166, 67191, 67474, 67555, 68365, 68535, 68893, 69162, 69578, 69614, 69895, 69938, 70087, 70411, 70653, 71879, 71986, 72446, 73059, 73405, 73530, 73869, 74877, 74926, 74981, 75282, 75453, 75813, 76174, 76453, 76590, 77021, 77042, 77422, 77530, 77595, 77771, 77874, 78055, 78150, 79287, 79342, 79794, 79853, 80259, 80267, 80362, 80394, 80586, 80605, 80637, 81390, 81842, 81850, 82506, 83150, 83431, 84725, 84886, 84935, 85338, 85349, 85902, 86090, 86298, 86366, 86807, 87594, 87950, 88277, 88445, 88510, 88762, 89371, 89403, 89542, 90381, 90542, 91250, 91291, 91326, 91493, 91783, 91802, 92330, 92877, 92987, 93383, 93533, 93781, 93787, 93949, 94247, 94378, 95070, 95075, 96250, 96318, 96357, 96759, 96878, 98910, 99019, 100218, 100266, 100298, 100579, 100923, 100955, 101067, 101219, 101413, 101446, 101507, 101850, 102171, 102186, 102919, 103493, 103555, 103882, 104158, 104234, 104262, 104342, 104733, 104765, 104957, 104963, 105147, 105314, 105470, 105669, 105994, 106007, 106030, 106877, 106898, 107117, 107786, 108709, 109189, 109467, 109662, 109709, 109998, 110114, 110461, 111154, 111934, 111965, 112186, 113157, 113287, 113677, 113739, 114814, 114866, 116222, 116701, 117091, 117230, 117262, 117507, 117682, 117754, 118618, 118642, 118667, 118749, 118839, 119013, 119991, 119995, 122206, 122314, 122558, 122595, 123397, 124103, 124295, 124314, 124462, 124637, 124669, 124818, 124875, 125243, 126106, 126293, 126394, 126557, 127363, 128085, 128253, 128605, 128766, 129093, 129165, 129293, 130074, 130122, 130194, 130365, 130999, 131326, 131610, 131698, 132043, 132053, 132157, 133061, 133546, 133589, 133690, 133979, 134043, 134531, 135230, 135525, 135738, 135863, 136567, 136682, 136754, 137095, 137258, 137975, 138565, 138733, 139054, 139162, 139242, 139895, 139979, 140074, 141029, 141102, 141141, 141221, 141662, 142007, 142283, 142467, 142862, 143013, 143242, 144007, 144218, 144254, 144483, 144654, 144771, 145614, 145802, 145854, 146634, 146685, 147591, 147610, 147662, 148294, 148474, 148666, 148763, 149126, 149589, 149987, 150254, 150366, 150597, 151179, 152414, 152510, 152599, 152965, 153227, 153266, 153926, 154222, 154493, 154565, 155715, 155767, 155962, 156069, 157275, 157701, 157917, 159146, 159687, 160698, 161006, 161053, 161466, 161470, 161629, 161686, 161911, 161947, 162246, 162563, 162570, 162686, 162917, 163278, 163402, 163613, 163954, 163989, 164445, 164507, 164517, 165051, 165259, 165573, 165655, 165850, 166915, 167342, 167495, 167514, 167613, 169051, 170173, 171005, 171518, 171862, 172603, 172718, 172869, 172999, 173498, 173550, 174002, 174053, 174126, 175607, 175619, 175658, 175782, 175883, 175934, 176110, 176839, 176942, 177667, 177931, 178103, 178310, 178330, 178373, 180110, 180309, 182455, 182670, 183502, 183517, 183783, 183815, 184026, 184155, 184291, 184421, 184454, 184638, 184754, 185271, 185285, 185670, 185923, 185927, 186509, 186941, 187773, 188869, 189002, 189298, 189490, 189795, 190398, 190770, 191351, 191469, 191767, 192069, 192446, 192711, 193339, 194187, 194354, 194430, 194531, 195237, 195429, 195511, 196101, 196394, 196675, 196954, 197298, 197911, 198790, 198874, 199006, 199438, 200029, 200086, 200218, 200506, 201210, 201719, 202197, 202359, 202807, 203355, 203719, 203834, 203963, 204195, 204805, 205111, 205666, 205837, 206230, 206450, 206470, 206602, 207022, 207109, 207130, 207146, 207303, 207707, 207858, 207863, 207922, 208229, 209035, 209109, 209415, 210458, 210634, 210774, 211207, 211774, 211882, 212298, 212437, 212526, 212615, 213162, 213373, 213914, 214258, 214970, 215141, 215166, 215386, 215893, 216302, 216579, 216746, 217082, 218182, 218706, 218725, 218891, 219590, 219690, 219762, 219927, 220195, 220765, 221114, 224099, 225014, 225150, 225470, 225735, 226071, 226359, 227226, 227559, 228357, 228407, 228618, 228734, 228810, 228862, 229205, 229879, 230037, 230314, 230374, 230546, 230821, 230859, 230973, 231066, 231230, 231517, 231574, 231611, 231813, 232562, 232690, 233045, 233262, 233347, 234238, 234810, 235005, 235383, 235518, 235982, 236023, 236253, 236550, 236669, 236939, 237533, 238629, 238661, 239159, 239474, 239822, 239934, 241117, 241645, 241738, 241943, 241982, 242154, 242866, 243470, 243515, 243658, 244014, 244038, 244061, 244133, 246142, 246938, 247579, 247610, 247973, 248387, 248917, 250482, 250574, 250750, 251031, 251163, 251717, 251895, 252215, 252989, 253062, 253181, 253893, 254091, 254213, 254343, 254685, 254949, 256558, 257061, 257399, 257946, 258443, 258565, 259454, 259925, 260170, 260702, 261530, 261562, 261642 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 32, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 788/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from
vadymshvydun's landed largest row-8 class `n = 0 (mod 4)`; the
0 further depth-18 minimal classes n = none (mod 262144)
are largest subclasses and were excluded. Ternary overlap not
computed, no net coverage claimed. Rest of row, both callbacks,
Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1365 (mod 262144): B = 201297682 (mod 38654705664), clock 32, endpoint 672509 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨201297682, 38654705664⟩, 32, [], 32⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201297682 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1498 (mod 262144): B = 220909330 (mod 38654705664), clock 32, endpoint 738029 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨220909330, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220909330 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1701 (mod 262144): B = 250842898 (mod 38654705664), clock 32, endpoint 2514098 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨250842898, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250842898 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1763 (mod 262144): B = 259985170 (mod 38654705664), clock 32, endpoint 2605727 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨259985170, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259985170 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2743 (mod 262144): B = 404492050 (mod 38654705664), clock 32, endpoint 4054061 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨404492050, 38654705664⟩, 32, [], 32⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404492050 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3114 (mod 262144): B = 459198226 (mod 38654705664), clock 32, endpoint 41421233 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨459198226, 38654705664⟩, 32, [], 32⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459198226 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3171 (mod 262144): B = 467603218 (mod 38654705664), clock 32, endpoint 4686599 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨467603218, 38654705664⟩, 32, [], 32⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467603218 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3342 (mod 262144): B = 492818194 (mod 38654705664), clock 32, endpoint 4939319 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨492818194, 38654705664⟩, 32, [], 32⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492818194 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3847 (mod 262144): B = 567283474 (mod 38654705664), clock 32, endpoint 460537913 + 31381059609 z. -/
def route8 : Chain :=
  ⟨⟨567283474, 38654705664⟩, 32, [], 32⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567283474 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3965 (mod 262144): B = 584683282 (mod 38654705664), clock 32, endpoint 5860046 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨584683282, 38654705664⟩, 32, [], 32⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584683282 38654705664 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4038 (mod 262144): B = 595447570 (mod 38654705664), clock 32, endpoint 663104 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨595447570, 38654705664⟩, 32, [], 32⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595447570 38654705664 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4299 (mod 262144): B = 633933586 (mod 38654705664), clock 32, endpoint 514646480 + 31381059609 z. -/
def route11 : Chain :=
  ⟨⟨633933586, 38654705664⟩, 32, [], 32⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633933586 38654705664 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4381 (mod 262144): B = 646024978 (mod 38654705664), clock 32, endpoint 2158283 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨646024978, 38654705664⟩, 32, [], 32⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 646024978 38654705664 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4663 (mod 262144): B = 687607570 (mod 38654705664), clock 32, endpoint 62024516 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨687607570, 38654705664⟩, 32, [], 32⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687607570 38654705664 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4679 (mod 262144): B = 689966866 (mod 38654705664), clock 32, endpoint 6915260 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨689966866, 38654705664⟩, 32, [], 32⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689966866 38654705664 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4702 (mod 262144): B = 693358354 (mod 38654705664), clock 32, endpoint 6949253 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨693358354, 38654705664⟩, 32, [], 32⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693358354 38654705664 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4923 (mod 262144): B = 725946130 (mod 38654705664), clock 32, endpoint 196448348 + 10460353203 z. -/
def route16 : Chain :=
  ⟨⟨725946130, 38654705664⟩, 32, [], 32⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725946130 38654705664 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5091 (mod 262144): B = 750718738 (mod 38654705664), clock 32, endpoint 203152070 + 10460353203 z. -/
def route17 : Chain :=
  ⟨⟨750718738, 38654705664⟩, 32, [], 32⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750718738 38654705664 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5175 (mod 262144): B = 763105042 (mod 38654705664), clock 32, endpoint 22944881 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨763105042, 38654705664⟩, 32, [], 32⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763105042 38654705664 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5319 (mod 262144): B = 784338706 (mod 38654705664), clock 32, endpoint 23583332 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨784338706, 38654705664⟩, 32, [], 32⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784338706 38654705664 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5426 (mod 262144): B = 800116498 (mod 38654705664), clock 32, endpoint 8019245 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨800116498, 38654705664⟩, 32, [], 32⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800116498 38654705664 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5722 (mod 262144): B = 843763474 (mod 38654705664), clock 32, endpoint 2818901 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨843763474, 38654705664⟩, 32, [], 32⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843763474 38654705664 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5885 (mod 262144): B = 867798802 (mod 38654705664), clock 32, endpoint 26092793 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨867798802, 38654705664⟩, 32, [], 32⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867798802 38654705664 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6787 (mod 262144): B = 1000804114 (mod 38654705664), clock 32, endpoint 812483075 + 31381059609 z. -/
def route23 : Chain :=
  ⟨⟨1000804114, 38654705664⟩, 32, [], 32⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000804114 38654705664 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7034 (mod 262144): B = 1037225746 (mod 38654705664), clock 32, endpoint 10395695 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨1037225746, 38654705664⟩, 32, [], 32⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037225746 38654705664 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7173 (mod 262144): B = 1057722130 (mod 38654705664), clock 32, endpoint 31803365 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨1057722130, 38654705664⟩, 32, [], 32⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057722130 38654705664 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 8006 (mod 262144): B = 1180552978 (mod 38654705664), clock 32, endpoint 3944072 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨1180552978, 38654705664⟩, 32, [], 32⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180552978 38654705664 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 8730 (mod 262144): B = 1287311122 (mod 38654705664), clock 32, endpoint 38706599 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨1287311122, 38654705664⟩, 32, [], 32⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1287311122 38654705664 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 10243 (mod 262144): B = 1510412050 (mod 38654705664), clock 32, endpoint 45414749 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨1510412050, 38654705664⟩, 32, [], 32⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1510412050 38654705664 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 10709 (mod 262144): B = 1579126546 (mod 38654705664), clock 32, endpoint 47480843 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨1579126546, 38654705664⟩, 32, [], 32⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579126546 38654705664 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 10926 (mod 262144): B = 1611124498 (mod 38654705664), clock 32, endpoint 5382551 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨1611124498, 38654705664⟩, 32, [], 32⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611124498 38654705664 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 11262 (mod 262144): B = 1660669714 (mod 38654705664), clock 32, endpoint 16644224 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨1660669714, 38654705664⟩, 32, [], 32⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660669714 38654705664 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 11482 (mod 262144): B = 1693110034 (mod 38654705664), clock 32, endpoint 152724224 + 3486784401 z. -/
def route32 : Chain :=
  ⟨⟨1693110034, 38654705664⟩, 32, [], 32⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693110034 38654705664 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 11502 (mod 262144): B = 1696059154 (mod 38654705664), clock 32, endpoint 1888769 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨1696059154, 38654705664⟩, 32, [], 32⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1696059154 38654705664 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 11826 (mod 262144): B = 1743834898 (mod 38654705664), clock 32, endpoint 5825918 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨1743834898, 38654705664⟩, 32, [], 32⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743834898 38654705664 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 12178 (mod 262144): B = 1795739410 (mod 38654705664), clock 32, endpoint 1999775 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨1795739410, 38654705664⟩, 32, [], 32⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795739410 38654705664 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 12291 (mod 262144): B = 1812401938 (mod 38654705664), clock 32, endpoint 163484750 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨1812401938, 38654705664⟩, 32, [], 32⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1812401938 38654705664 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 12709 (mod 262144): B = 1874038546 (mod 38654705664), clock 32, endpoint 18782732 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨1874038546, 38654705664⟩, 32, [], 32⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1874038546 38654705664 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 13310 (mod 262144): B = 1962659602 (mod 38654705664), clock 32, endpoint 2185661 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨1962659602, 38654705664⟩, 32, [], 32⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962659602 38654705664 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 14150 (mod 262144): B = 2086522642 (mod 38654705664), clock 32, endpoint 774533 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨2086522642, 38654705664⟩, 32, [], 32⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086522642 38654705664 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 14215 (mod 262144): B = 2096107282 (mod 38654705664), clock 32, endpoint 63025310 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨2096107282, 38654705664⟩, 32, [], 32⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096107282 38654705664 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 14874 (mod 262144): B = 2193280786 (mod 38654705664), clock 32, endpoint 197841305 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨2193280786, 38654705664⟩, 32, [], 32⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193280786 38654705664 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 15307 (mod 262144): B = 2257129234 (mod 38654705664), clock 32, endpoint 203600648 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨2257129234, 38654705664⟩, 32, [], 32⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257129234 38654705664 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 15621 (mod 262144): B = 2303430418 (mod 38654705664), clock 32, endpoint 207777170 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨2303430418, 38654705664⟩, 32, [], 32⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2303430418 38654705664 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 15629 (mod 262144): B = 2304610066 (mod 38654705664), clock 32, endpoint 7699394 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨2304610066, 38654705664⟩, 32, [], 32⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2304610066 38654705664 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 15685 (mod 262144): B = 2312867602 (mod 38654705664), clock 32, endpoint 69542813 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨2312867602, 38654705664⟩, 32, [], 32⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312867602 38654705664 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 16293 (mod 262144): B = 2402520850 (mod 38654705664), clock 32, endpoint 8026499 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨2402520850, 38654705664⟩, 32, [], 32⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402520850 38654705664 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 16570 (mod 262144): B = 2443366162 (mod 38654705664), clock 32, endpoint 661199537 + 10460353203 z. -/
def route47 : Chain :=
  ⟨⟨2443366162, 38654705664⟩, 32, [], 32⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443366162 38654705664 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 16853 (mod 262144): B = 2485096210 (mod 38654705664), clock 32, endpoint 224164037 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨2485096210, 38654705664⟩, 32, [], 32⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2485096210 38654705664 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 16878 (mod 262144): B = 2488782610 (mod 38654705664), clock 32, endpoint 8314688 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨2488782610, 38654705664⟩, 32, [], 32⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488782610 38654705664 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 17143 (mod 262144): B = 2527858450 (mod 38654705664), clock 32, endpoint 25335704 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨2527858450, 38654705664⟩, 32, [], 32⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527858450 38654705664 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 17274 (mod 262144): B = 2547175186 (mod 38654705664), clock 32, endpoint 76587923 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨2547175186, 38654705664⟩, 32, [], 32⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547175186 38654705664 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 17330 (mod 262144): B = 2555432722 (mod 38654705664), clock 32, endpoint 8537357 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨2555432722, 38654705664⟩, 32, [], 32⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2555432722 38654705664 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 17431 (mod 262144): B = 2570325778 (mod 38654705664), clock 32, endpoint 77284010 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨2570325778, 38654705664⟩, 32, [], 32⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570325778 38654705664 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 17795 (mod 262144): B = 2623999762 (mod 38654705664), clock 32, endpoint 236693603 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨2623999762, 38654705664⟩, 32, [], 32⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623999762 38654705664 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 17818 (mod 262144): B = 2627391250 (mod 38654705664), clock 32, endpoint 26333282 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨2627391250, 38654705664⟩, 32, [], 32⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2627391250 38654705664 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 18158 (mod 262144): B = 2677526290 (mod 38654705664), clock 32, endpoint 80507297 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨2677526290, 38654705664⟩, 32, [], 32⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677526290 38654705664 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 18405 (mod 262144): B = 2713947922 (mod 38654705664), clock 32, endpoint 9066935 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨2713947922, 38654705664⟩, 32, [], 32⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2713947922 38654705664 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 19290 (mod 262144): B = 2844446482 (mod 38654705664), clock 32, endpoint 9502913 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨2844446482, 38654705664⟩, 32, [], 32⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2844446482 38654705664 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 19797 (mod 262144): B = 2919206674 (mod 38654705664), clock 32, endpoint 29258030 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨2919206674, 38654705664⟩, 32, [], 32⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2919206674 38654705664 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 20197 (mod 262144): B = 2978189074 (mod 38654705664), clock 32, endpoint 29849186 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨2978189074, 38654705664⟩, 32, [], 32⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2978189074 38654705664 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 20359 (mod 262144): B = 3002076946 (mod 38654705664), clock 32, endpoint 270797438 + 3486784401 z. -/
def route61 : Chain :=
  ⟨⟨3002076946, 38654705664⟩, 32, [], 32⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3002076946 38654705664 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 20711 (mod 262144): B = 3053981458 (mod 38654705664), clock 32, endpoint 10202942 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨3053981458, 38654705664⟩, 32, [], 32⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053981458 38654705664 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 20874 (mod 262144): B = 3078016786 (mod 38654705664), clock 32, endpoint 10283240 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨3078016786, 38654705664⟩, 32, [], 32⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3078016786 38654705664 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 20963 (mod 262144): B = 3091140370 (mod 38654705664), clock 32, endpoint 30981251 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨3091140370, 38654705664⟩, 32, [], 32⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3091140370 38654705664 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 21605 (mod 262144): B = 3185807122 (mod 38654705664), clock 32, endpoint 31930058 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨3185807122, 38654705664⟩, 32, [], 32⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185807122 38654705664 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 21773 (mod 262144): B = 3210579730 (mod 38654705664), clock 32, endpoint 1191791 + 14348907 z. -/
def route66 : Chain :=
  ⟨⟨3210579730, 38654705664⟩, 32, [], 32⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3210579730 38654705664 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 21829 (mod 262144): B = 3218837266 (mod 38654705664), clock 32, endpoint 290349947 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨3218837266, 38654705664⟩, 32, [], 32⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218837266 38654705664 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 22366 (mod 262144): B = 3298021138 (mod 38654705664), clock 32, endpoint 3672749 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨3298021138, 38654705664⟩, 32, [], 32⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3298021138 38654705664 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 22397 (mod 262144): B = 3302592274 (mod 38654705664), clock 32, endpoint 99301646 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨3302592274, 38654705664⟩, 32, [], 32⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3302592274 38654705664 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 22462 (mod 262144): B = 3312176914 (mod 38654705664), clock 32, endpoint 11065538 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨3312176914, 38654705664⟩, 32, [], 32⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312176914 38654705664 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 22647 (mod 262144): B = 3339456274 (mod 38654705664), clock 32, endpoint 33470021 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨3339456274, 38654705664⟩, 32, [], 32⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3339456274 38654705664 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 23869 (mod 262144): B = 3519647506 (mod 38654705664), clock 32, endpoint 35276006 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨3519647506, 38654705664⟩, 32, [], 32⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519647506 38654705664 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 23941 (mod 262144): B = 3530264338 (mod 38654705664), clock 32, endpoint 35382413 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨3530264338, 38654705664⟩, 32, [], 32⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3530264338 38654705664 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 24099 (mod 262144): B = 3553562386 (mod 38654705664), clock 32, endpoint 11871974 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨3553562386, 38654705664⟩, 32, [], 32⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3553562386 38654705664 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 24794 (mod 262144): B = 3656044306 (mod 38654705664), clock 32, endpoint 12214352 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨3656044306, 38654705664⟩, 32, [], 32⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3656044306 38654705664 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 24830 (mod 262144): B = 3661352722 (mod 38654705664), clock 32, endpoint 36696260 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨3661352722, 38654705664⟩, 32, [], 32⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3661352722 38654705664 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 25223 (mod 262144): B = 3719302930 (mod 38654705664), clock 32, endpoint 111831212 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨3719302930, 38654705664⟩, 32, [], 32⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3719302930 38654705664 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 26430 (mod 262144): B = 3897282322 (mod 38654705664), clock 32, endpoint 4340099 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨3897282322, 38654705664⟩, 32, [], 32⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897282322 38654705664 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 26630 (mod 262144): B = 3926773522 (mod 38654705664), clock 32, endpoint 13118822 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨3926773522, 38654705664⟩, 32, [], 32⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3926773522 38654705664 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 26938 (mod 262144): B = 3972189970 (mod 38654705664), clock 32, endpoint 39811655 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨3972189970, 38654705664⟩, 32, [], 32⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972189970 38654705664 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 27107 (mod 262144): B = 3997110034 (mod 38654705664), clock 32, endpoint 120184256 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨3997110034, 38654705664⟩, 32, [], 32⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3997110034 38654705664 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 27485 (mod 262144): B = 4052848402 (mod 38654705664), clock 32, endpoint 365580560 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨4052848402, 38654705664⟩, 32, [], 32⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4052848402 38654705664 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 27818 (mod 262144): B = 4101951250 (mod 38654705664), clock 32, endpoint 41112200 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨4101951250, 38654705664⟩, 32, [], 32⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4101951250 38654705664 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 28363 (mod 262144): B = 4182314770 (mod 38654705664), clock 32, endpoint 125752952 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨4182314770, 38654705664⟩, 32, [], 32⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182314770 38654705664 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 28519 (mod 262144): B = 4205317906 (mod 38654705664), clock 32, endpoint 4683134 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨4205317906, 38654705664⟩, 32, [], 32⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4205317906 38654705664 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 29134 (mod 262144): B = 4296003346 (mod 38654705664), clock 32, endpoint 43057109 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨4296003346, 38654705664⟩, 32, [], 32⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4296003346 38654705664 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 29690 (mod 262144): B = 4377988882 (mod 38654705664), clock 32, endpoint 131636441 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨4377988882, 38654705664⟩, 32, [], 32⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4377988882 38654705664 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 29830 (mod 262144): B = 4398632722 (mod 38654705664), clock 32, endpoint 4898414 + 43046721 z. -/
def route88 : Chain :=
  ⟨⟨4398632722, 38654705664⟩, 32, [], 32⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4398632722 38654705664 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 30085 (mod 262144): B = 4436234002 (mod 38654705664), clock 32, endpoint 133387742 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨4436234002, 38654705664⟩, 32, [], 32⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4436234002 38654705664 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 30258 (mod 262144): B = 4461743890 (mod 38654705664), clock 32, endpoint 44718257 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨4461743890, 38654705664⟩, 32, [], 32⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4461743890 38654705664 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 30279 (mod 262144): B = 4464840466 (mod 38654705664), clock 32, endpoint 14916431 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨4464840466, 38654705664⟩, 32, [], 32⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4464840466 38654705664 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 30851 (mod 262144): B = 4549185298 (mod 38654705664), clock 32, endpoint 136783937 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨4549185298, 38654705664⟩, 32, [], 32⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4549185298 38654705664 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 30859 (mod 262144): B = 4550364946 (mod 38654705664), clock 32, endpoint 136819406 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨4550364946, 38654705664⟩, 32, [], 32⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550364946 38654705664 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 31182 (mod 262144): B = 4597993234 (mod 38654705664), clock 32, endpoint 5120426 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨4597993234, 38654705664⟩, 32, [], 32⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597993234 38654705664 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 32746 (mod 262144): B = 4828614418 (mod 38654705664), clock 32, endpoint 48395252 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨4828614418, 38654705664⟩, 32, [], 32⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4828614418 38654705664 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 33082 (mod 262144): B = 4878159634 (mod 38654705664), clock 32, endpoint 146675468 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨4878159634, 38654705664⟩, 32, [], 32⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4878159634 38654705664 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 33214 (mod 262144): B = 4897623826 (mod 38654705664), clock 32, endpoint 5454101 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨4897623826, 38654705664⟩, 32, [], 32⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4897623826 38654705664 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 33347 (mod 262144): B = 4917235474 (mod 38654705664), clock 32, endpoint 147850391 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨4917235474, 38654705664⟩, 32, [], 32⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4917235474 38654705664 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 33477 (mod 262144): B = 4936404754 (mod 38654705664), clock 32, endpoint 1335840923 + 10460353203 z. -/
def route99 : Chain :=
  ⟨⟨4936404754, 38654705664⟩, 32, [], 32⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4936404754 38654705664 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 33627 (mod 262144): B = 4958523154 (mod 38654705664), clock 32, endpoint 4025479133 + 31381059609 z. -/
def route100 : Chain :=
  ⟨⟨4958523154, 38654705664⟩, 32, [], 32⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4958523154 38654705664 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 33842 (mod 262144): B = 4990226194 (mod 38654705664), clock 32, endpoint 16671674 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨4990226194, 38654705664⟩, 32, [], 32⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4990226194 38654705664 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 34218 (mod 262144): B = 5045669650 (mod 38654705664), clock 32, endpoint 16856903 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨5045669650, 38654705664⟩, 32, [], 32⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5045669650 38654705664 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 34558 (mod 262144): B = 5095804690 (mod 38654705664), clock 32, endpoint 51073193 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨5095804690, 38654705664⟩, 32, [], 32⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5095804690 38654705664 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 34715 (mod 262144): B = 5118955282 (mod 38654705664), clock 32, endpoint 4155722786 + 31381059609 z. -/
def route104 : Chain :=
  ⟨⟨5118955282, 38654705664⟩, 32, [], 32⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5118955282 38654705664 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 34725 (mod 262144): B = 5120429842 (mod 38654705664), clock 32, endpoint 51320000 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨5120429842, 38654705664⟩, 32, [], 32⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5120429842 38654705664 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 35802 (mod 262144): B = 5279239954 (mod 38654705664), clock 32, endpoint 17637230 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨5279239954, 38654705664⟩, 32, [], 32⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5279239954 38654705664 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 35821 (mod 262144): B = 5282041618 (mod 38654705664), clock 32, endpoint 17646590 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨5282041618, 38654705664⟩, 32, [], 32⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5282041618 38654705664 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 36109 (mod 262144): B = 5324508946 (mod 38654705664), clock 32, endpoint 5929490 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨5324508946, 38654705664⟩, 32, [], 32⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5324508946 38654705664 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 36366 (mod 262144): B = 5362405138 (mod 38654705664), clock 32, endpoint 53745221 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨5362405138, 38654705664⟩, 32, [], 32⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5362405138 38654705664 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 36606 (mod 262144): B = 5397794578 (mod 38654705664), clock 32, endpoint 6011102 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨5397794578, 38654705664⟩, 32, [], 32⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5397794578 38654705664 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 36890 (mod 262144): B = 5439672082 (mod 38654705664), clock 32, endpoint 54519635 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨5439672082, 38654705664⟩, 32, [], 32⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5439672082 38654705664 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 36982 (mod 262144): B = 5453238034 (mod 38654705664), clock 32, endpoint 2024282 + 14348907 z. -/
def route112 : Chain :=
  ⟨⟨5453238034, 38654705664⟩, 32, [], 32⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453238034 38654705664 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 37047 (mod 262144): B = 5462822674 (mod 38654705664), clock 32, endpoint 54751664 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨5462822674, 38654705664⟩, 32, [], 32⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5462822674 38654705664 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 37179 (mod 262144): B = 5482286866 (mod 38654705664), clock 32, endpoint 494520707 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨5482286866, 38654705664⟩, 32, [], 32⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482286866 38654705664 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 37575 (mod 262144): B = 5540679442 (mod 38654705664), clock 32, endpoint 55531991 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨5540679442, 38654705664⟩, 32, [], 32⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5540679442 38654705664 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 37722 (mod 262144): B = 5562355474 (mod 38654705664), clock 32, endpoint 55749242 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨5562355474, 38654705664⟩, 32, [], 32⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5562355474 38654705664 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 38294 (mod 262144): B = 5646700306 (mod 38654705664), clock 32, endpoint 18864866 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨5646700306, 38654705664⟩, 32, [], 32⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5646700306 38654705664 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 38327 (mod 262144): B = 5651566354 (mod 38654705664), clock 32, endpoint 509790287 + 3486784401 z. -/
def route118 : Chain :=
  ⟨⟨5651566354, 38654705664⟩, 32, [], 32⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5651566354 38654705664 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 38586 (mod 262144): B = 5689757458 (mod 38654705664), clock 32, endpoint 171078419 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨5689757458, 38654705664⟩, 32, [], 32⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5689757458 38654705664 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 38659 (mod 262144): B = 5700521746 (mod 38654705664), clock 32, endpoint 514206227 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨5700521746, 38654705664⟩, 32, [], 32⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5700521746 38654705664 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 38869 (mod 262144): B = 5731487506 (mod 38654705664), clock 32, endpoint 57444383 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨5731487506, 38654705664⟩, 32, [], 32⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5731487506 38654705664 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 39306 (mod 262144): B = 5795925778 (mod 38654705664), clock 32, endpoint 58090223 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨5795925778, 38654705664⟩, 32, [], 32⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5795925778 38654705664 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 39722 (mod 262144): B = 5857267474 (mod 38654705664), clock 32, endpoint 19568342 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨5857267474, 38654705664⟩, 32, [], 32⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5857267474 38654705664 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 39982 (mod 262144): B = 5895606034 (mod 38654705664), clock 32, endpoint 531803495 + 3486784401 z. -/
def route124 : Chain :=
  ⟨⟨5895606034, 38654705664⟩, 32, [], 32⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5895606034 38654705664 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 40515 (mod 262144): B = 5974200082 (mod 38654705664), clock 32, endpoint 59876993 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨5974200082, 38654705664⟩, 32, [], 32⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5974200082 38654705664 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 40803 (mod 262144): B = 6016667410 (mod 38654705664), clock 32, endpoint 180907877 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨6016667410, 38654705664⟩, 32, [], 32⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6016667410 38654705664 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 41074 (mod 262144): B = 6056627986 (mod 38654705664), clock 32, endpoint 182109404 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨6056627986, 38654705664⟩, 32, [], 32⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6056627986 38654705664 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 41306 (mod 262144): B = 6090837778 (mod 38654705664), clock 32, endpoint 20348669 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨6090837778, 38654705664⟩, 32, [], 32⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6090837778 38654705664 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 41355 (mod 262144): B = 6098063122 (mod 38654705664), clock 32, endpoint 1650197387 + 10460353203 z. -/
def route129 : Chain :=
  ⟨⟨6098063122, 38654705664⟩, 32, [], 32⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6098063122 38654705664 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 41563 (mod 262144): B = 6128733970 (mod 38654705664), clock 32, endpoint 552832409 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨6128733970, 38654705664⟩, 32, [], 32⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6128733970 38654705664 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 41582 (mod 262144): B = 6131535634 (mod 38654705664), clock 32, endpoint 6828212 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨6131535634, 38654705664⟩, 32, [], 32⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6131535634 38654705664 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 42262 (mod 262144): B = 6231805714 (mod 38654705664), clock 32, endpoint 6939875 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨6231805714, 38654705664⟩, 32, [], 32⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6231805714 38654705664 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 42474 (mod 262144): B = 6263066386 (mod 38654705664), clock 32, endpoint 62772185 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨6263066386, 38654705664⟩, 32, [], 32⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6263066386 38654705664 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 43031 (mod 262144): B = 6345199378 (mod 38654705664), clock 32, endpoint 190786106 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨6345199378, 38654705664⟩, 32, [], 32⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6345199378 38654705664 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 43845 (mod 262144): B = 6465228562 (mod 38654705664), clock 32, endpoint 64798373 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨6465228562, 38654705664⟩, 32, [], 32⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465228562 38654705664 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 44522 (mod 262144): B = 6565056274 (mod 38654705664), clock 32, endpoint 7310990 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨6565056274, 38654705664⟩, 32, [], 32⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6565056274 38654705664 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 44730 (mod 262144): B = 6595727122 (mod 38654705664), clock 32, endpoint 594956765 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨6595727122, 38654705664⟩, 32, [], 32⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6595727122 38654705664 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 44939 (mod 262144): B = 6626545426 (mod 38654705664), clock 32, endpoint 597736676 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨6626545426, 38654705664⟩, 32, [], 32⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6626545426 38654705664 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 45245 (mod 262144): B = 6671666962 (mod 38654705664), clock 32, endpoint 22289141 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨6671666962, 38654705664⟩, 32, [], 32⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6671666962 38654705664 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 45827 (mod 262144): B = 6757486354 (mod 38654705664), clock 32, endpoint 609547988 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨6757486354, 38654705664⟩, 32, [], 32⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6757486354 38654705664 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 46114 (mod 262144): B = 6799806226 (mod 38654705664), clock 32, endpoint 7572413 + 43046721 z. -/
def route141 : Chain :=
  ⟨⟨6799806226, 38654705664⟩, 32, [], 32⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6799806226 38654705664 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 46282 (mod 262144): B = 6824578834 (mod 38654705664), clock 32, endpoint 22799999 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨6824578834, 38654705664⟩, 32, [], 32⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6824578834 38654705664 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 46770 (mod 262144): B = 6896537362 (mod 38654705664), clock 32, endpoint 69121208 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨6896537362, 38654705664⟩, 32, [], 32⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6896537362 38654705664 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 47130 (mod 262144): B = 6949621522 (mod 38654705664), clock 32, endpoint 208959743 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨6949621522, 38654705664⟩, 32, [], 32⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6949621522 38654705664 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 47287 (mod 262144): B = 6972772114 (mod 38654705664), clock 32, endpoint 209655830 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨6972772114, 38654705664⟩, 32, [], 32⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6972772114 38654705664 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 47879 (mod 262144): B = 7060066066 (mod 38654705664), clock 32, endpoint 70760189 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨7060066066, 38654705664⟩, 32, [], 32⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060066066 38654705664 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 48331 (mod 262144): B = 7126716178 (mod 38654705664), clock 32, endpoint 71428196 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨7126716178, 38654705664⟩, 32, [], 32⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7126716178 38654705664 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 49034 (mod 262144): B = 7230377746 (mod 38654705664), clock 32, endpoint 72467156 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨7230377746, 38654705664⟩, 32, [], 32⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7230377746 38654705664 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 49046 (mod 262144): B = 7232147218 (mod 38654705664), clock 32, endpoint 8053877 + 43046721 z. -/
def route149 : Chain :=
  ⟨⟨7232147218, 38654705664⟩, 32, [], 32⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7232147218 38654705664 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 49109 (mod 262144): B = 7241436946 (mod 38654705664), clock 32, endpoint 217733987 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨7241436946, 38654705664⟩, 32, [], 32⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7241436946 38654705664 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 49989 (mod 262144): B = 7371198226 (mod 38654705664), clock 32, endpoint 221635622 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨7371198226, 38654705664⟩, 32, [], 32⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7371198226 38654705664 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 50034 (mod 262144): B = 7377833746 (mod 38654705664), clock 32, endpoint 73945046 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨7377833746, 38654705664⟩, 32, [], 32⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7377833746 38654705664 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 50506 (mod 262144): B = 7447432978 (mod 38654705664), clock 32, endpoint 24880871 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨7447432978, 38654705664⟩, 32, [], 32⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7447432978 38654705664 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 50630 (mod 262144): B = 7465717522 (mod 38654705664), clock 32, endpoint 8313986 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨7465717522, 38654705664⟩, 32, [], 32⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7465717522 38654705664 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 50755 (mod 262144): B = 7484149522 (mod 38654705664), clock 32, endpoint 225031817 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨7484149522, 38654705664⟩, 32, [], 32⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7484149522 38654705664 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 50819 (mod 262144): B = 7493586706 (mod 38654705664), clock 32, endpoint 75105191 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨7493586706, 38654705664⟩, 32, [], 32⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7493586706 38654705664 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 51082 (mod 262144): B = 7532367634 (mod 38654705664), clock 32, endpoint 8388209 + 43046721 z. -/
def route157 : Chain :=
  ⟨⟨7532367634, 38654705664⟩, 32, [], 32⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7532367634 38654705664 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 51442 (mod 262144): B = 7585451794 (mod 38654705664), clock 32, endpoint 76025918 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨7585451794, 38654705664⟩, 32, [], 32⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7585451794 38654705664 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 51515 (mod 262144): B = 7596216082 (mod 38654705664), clock 32, endpoint 685204229 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨7596216082, 38654705664⟩, 32, [], 32⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7596216082 38654705664 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 51570 (mod 262144): B = 7604326162 (mod 38654705664), clock 32, endpoint 228645263 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨7604326162, 38654705664⟩, 32, [], 32⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7604326162 38654705664 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 52189 (mod 262144): B = 7695601426 (mod 38654705664), clock 32, endpoint 77129903 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨7695601426, 38654705664⟩, 32, [], 32⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7695601426 38654705664 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 52503 (mod 262144): B = 7741902610 (mod 38654705664), clock 32, endpoint 77593961 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨7741902610, 38654705664⟩, 32, [], 32⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7741902610 38654705664 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 52650 (mod 262144): B = 7763578642 (mod 38654705664), clock 32, endpoint 77811212 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨7763578642, 38654705664⟩, 32, [], 32⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7763578642 38654705664 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 53251 (mod 262144): B = 7852199698 (mod 38654705664), clock 32, endpoint 236098271 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨7852199698, 38654705664⟩, 32, [], 32⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7852199698 38654705664 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 54669 (mod 262144): B = 8061292306 (mod 38654705664), clock 32, endpoint 26931692 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨8061292306, 38654705664⟩, 32, [], 32⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8061292306 38654705664 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 55493 (mod 262144): B = 8182796050 (mod 38654705664), clock 32, endpoint 246038573 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨8182796050, 38654705664⟩, 32, [], 32⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8182796050 38654705664 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 55514 (mod 262144): B = 8185892626 (mod 38654705664), clock 32, endpoint 82043894 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨8185892626, 38654705664⟩, 32, [], 32⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8185892626 38654705664 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 55963 (mod 262144): B = 8252100370 (mod 38654705664), clock 32, endpoint 6699304766 + 31381059609 z. -/
def route168 : Chain :=
  ⟨⟨8252100370, 38654705664⟩, 32, [], 32⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8252100370 38654705664 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 56046 (mod 262144): B = 8264339218 (mod 38654705664), clock 32, endpoint 82830134 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨8264339218, 38654705664⟩, 32, [], 32⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8264339218 38654705664 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 56234 (mod 262144): B = 8292060946 (mod 38654705664), clock 32, endpoint 27702659 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨8292060946, 38654705664⟩, 32, [], 32⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8292060946 38654705664 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 56266 (mod 262144): B = 8296779538 (mod 38654705664), clock 32, endpoint 748397414 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨8296779538, 38654705664⟩, 32, [], 32⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8296779538 38654705664 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 56547 (mod 262144): B = 8338214674 (mod 38654705664), clock 32, endpoint 6769214975 + 31381059609 z. -/
def route172 : Chain :=
  ⟨⟨8338214674, 38654705664⟩, 32, [], 32⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8338214674 38654705664 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 56581 (mod 262144): B = 8343228178 (mod 38654705664), clock 32, endpoint 250862411 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨8343228178, 38654705664⟩, 32, [], 32⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8343228178 38654705664 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 56951 (mod 262144): B = 8397786898 (mod 38654705664), clock 32, endpoint 84167624 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨8397786898, 38654705664⟩, 32, [], 32⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8397786898 38654705664 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 57093 (mod 262144): B = 8418725650 (mod 38654705664), clock 32, endpoint 759397358 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨8418725650, 38654705664⟩, 32, [], 32⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8418725650 38654705664 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 57117 (mod 262144): B = 8422264594 (mod 38654705664), clock 32, endpoint 84412955 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨8422264594, 38654705664⟩, 32, [], 32⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8422264594 38654705664 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 57742 (mod 262144): B = 8514424594 (mod 38654705664), clock 32, endpoint 28445546 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨8514424594, 38654705664⟩, 32, [], 32⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8514424594 38654705664 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 58094 (mod 262144): B = 8566329106 (mod 38654705664), clock 32, endpoint 9539651 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨8566329106, 38654705664⟩, 32, [], 32⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8566329106 38654705664 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 58342 (mod 262144): B = 8602898194 (mod 38654705664), clock 32, endpoint 9580376 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨8602898194, 38654705664⟩, 32, [], 32⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8602898194 38654705664 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 58507 (mod 262144): B = 8627228434 (mod 38654705664), clock 32, endpoint 7003845083 + 31381059609 z. -/
def route180 : Chain :=
  ⟨⟨8627228434, 38654705664⟩, 32, [], 32⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8627228434 38654705664 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 58589 (mod 262144): B = 8639319826 (mod 38654705664), clock 32, endpoint 28862804 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨8639319826, 38654705664⟩, 32, [], 32⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8639319826 38654705664 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 59098 (mod 262144): B = 8714374930 (mod 38654705664), clock 32, endpoint 29113553 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨8714374930, 38654705664⟩, 32, [], 32⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8714374930 38654705664 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 59546 (mod 262144): B = 8780435218 (mod 38654705664), clock 32, endpoint 264008261 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨8780435218, 38654705664⟩, 32, [], 32⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8780435218 38654705664 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 59651 (mod 262144): B = 8795918098 (mod 38654705664), clock 32, endpoint 264473795 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨8795918098, 38654705664⟩, 32, [], 32⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8795918098 38654705664 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 60021 (mod 262144): B = 8850476818 (mod 38654705664), clock 32, endpoint 29568251 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨8850476818, 38654705664⟩, 32, [], 32⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8850476818 38654705664 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 60135 (mod 262144): B = 8867286802 (mod 38654705664), clock 32, endpoint 29624411 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨8867286802, 38654705664⟩, 32, [], 32⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8867286802 38654705664 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 60354 (mod 262144): B = 8899579666 (mod 38654705664), clock 32, endpoint 9910766 + 43046721 z. -/
def route187 : Chain :=
  ⟨⟨8899579666, 38654705664⟩, 32, [], 32⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8899579666 38654705664 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 60983 (mod 262144): B = 8992329490 (mod 38654705664), clock 32, endpoint 270379451 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨8992329490, 38654705664⟩, 32, [], 32⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8992329490 38654705664 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 61525 (mod 262144): B = 9072250642 (mod 38654705664), clock 32, endpoint 272782505 + 1162261467 z. -/
def route189 : Chain :=
  ⟨⟨9072250642, 38654705664⟩, 32, [], 32⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9072250642 38654705664 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 61590 (mod 262144): B = 9081835282 (mod 38654705664), clock 32, endpoint 30341189 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨9081835282, 38654705664⟩, 32, [], 32⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9081835282 38654705664 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 61637 (mod 262144): B = 9088765714 (mod 38654705664), clock 32, endpoint 819837227 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨9088765714, 38654705664⟩, 32, [], 32⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9088765714 38654705664 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 61946 (mod 262144): B = 9134329618 (mod 38654705664), clock 32, endpoint 91549694 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨9134329618, 38654705664⟩, 32, [], 32⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9134329618 38654705664 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 62139 (mod 262144): B = 9162788626 (mod 38654705664), clock 32, endpoint 275504780 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨9162788626, 38654705664⟩, 32, [], 32⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9162788626 38654705664 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 62455 (mod 262144): B = 9209384722 (mod 38654705664), clock 32, endpoint 92301941 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨9209384722, 38654705664⟩, 32, [], 32⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9209384722 38654705664 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 63333 (mod 262144): B = 9338851090 (mod 38654705664), clock 32, endpoint 2527187303 + 10460353203 z. -/
def route195 : Chain :=
  ⟨⟨9338851090, 38654705664⟩, 32, [], 32⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9338851090 38654705664 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 63527 (mod 262144): B = 9367457554 (mod 38654705664), clock 32, endpoint 31295414 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨9367457554, 38654705664⟩, 32, [], 32⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9367457554 38654705664 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 63677 (mod 262144): B = 9389575954 (mod 38654705664), clock 32, endpoint 94107926 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨9389575954, 38654705664⟩, 32, [], 32⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389575954 38654705664 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 64074 (mod 262144): B = 9448115986 (mod 38654705664), clock 32, endpoint 31564883 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨9448115986, 38654705664⟩, 32, [], 32⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9448115986 38654705664 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 64093 (mod 262144): B = 9450917650 (mod 38654705664), clock 32, endpoint 31574243 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨9450917650, 38654705664⟩, 32, [], 32⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9450917650 38654705664 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 64187 (mod 262144): B = 9464778514 (mod 38654705664), clock 32, endpoint 853754843 + 3486784401 z. -/
def route200 : Chain :=
  ⟨⟨9464778514, 38654705664⟩, 32, [], 32⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464778514 38654705664 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 64391 (mod 262144): B = 9494859538 (mod 38654705664), clock 32, endpoint 95163140 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨9494859538, 38654705664⟩, 32, [], 32⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9494859538 38654705664 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 64535 (mod 262144): B = 9516093202 (mod 38654705664), clock 32, endpoint 286127867 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨9516093202, 38654705664⟩, 32, [], 32⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9516093202 38654705664 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 65202 (mod 262144): B = 9614446354 (mod 38654705664), clock 32, endpoint 289085132 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨9614446354, 38654705664⟩, 32, [], 32⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9614446354 38654705664 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 65861 (mod 262144): B = 9711619858 (mod 38654705664), clock 32, endpoint 97335641 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨9711619858, 38654705664⟩, 32, [], 32⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9711619858 38654705664 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 66501 (mod 262144): B = 9805991698 (mod 38654705664), clock 32, endpoint 294844475 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨9805991698, 38654705664⟩, 32, [], 32⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9805991698 38654705664 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 66566 (mod 262144): B = 9815576338 (mod 38654705664), clock 32, endpoint 32792519 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨9815576338, 38654705664⟩, 32, [], 32⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9815576338 38654705664 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 66845 (mod 262144): B = 9856716562 (mod 38654705664), clock 32, endpoint 98789888 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨9856716562, 38654705664⟩, 32, [], 32⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9856716562 38654705664 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 66915 (mod 262144): B = 9867038482 (mod 38654705664), clock 32, endpoint 296680016 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨9867038482, 38654705664⟩, 32, [], 32⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9867038482 38654705664 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 67166 (mod 262144): B = 9904049938 (mod 38654705664), clock 32, endpoint 33088097 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨9904049938, 38654705664⟩, 32, [], 32⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9904049938 38654705664 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 67191 (mod 262144): B = 9907736338 (mod 38654705664), clock 32, endpoint 297903710 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨9907736338, 38654705664⟩, 32, [], 32⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9907736338 38654705664 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 67474 (mod 262144): B = 9949466386 (mod 38654705664), clock 32, endpoint 33239828 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨9949466386, 38654705664⟩, 32, [], 32⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9949466386 38654705664 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 67555 (mod 262144): B = 9961410322 (mod 38654705664), clock 32, endpoint 898552703 + 3486784401 z. -/
def route212 : Chain :=
  ⟨⟨9961410322, 38654705664⟩, 32, [], 32⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9961410322 38654705664 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 68365 (mod 262144): B = 10080849682 (mod 38654705664), clock 32, endpoint 3742085 + 14348907 z. -/
def route213 : Chain :=
  ⟨⟨10080849682, 38654705664⟩, 32, [], 32⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10080849682 38654705664 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 68535 (mod 262144): B = 10105917202 (mod 38654705664), clock 32, endpoint 911587709 + 3486784401 z. -/
def route214 : Chain :=
  ⟨⟨10105917202, 38654705664⟩, 32, [], 32⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10105917202 38654705664 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 68893 (mod 262144): B = 10158706450 (mod 38654705664), clock 32, endpoint 11312957 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨10158706450, 38654705664⟩, 32, [], 32⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10158706450 38654705664 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 69162 (mod 262144): B = 10198372114 (mod 38654705664), clock 32, endpoint 102214163 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨10198372114, 38654705664⟩, 32, [], 32⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10198372114 38654705664 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 69578 (mod 262144): B = 10259713810 (mod 38654705664), clock 32, endpoint 34276322 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨10259713810, 38654705664⟩, 32, [], 32⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10259713810 38654705664 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 69614 (mod 262144): B = 10265022226 (mod 38654705664), clock 32, endpoint 102882170 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨10265022226, 38654705664⟩, 32, [], 32⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10265022226 38654705664 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 69895 (mod 262144): B = 10306457362 (mod 38654705664), clock 32, endpoint 103297457 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨10306457362, 38654705664⟩, 32, [], 32⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10306457362 38654705664 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 69938 (mod 262144): B = 10312797970 (mod 38654705664), clock 32, endpoint 103361006 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨10312797970, 38654705664⟩, 32, [], 32⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10312797970 38654705664 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 70087 (mod 262144): B = 10334768914 (mod 38654705664), clock 32, endpoint 34527071 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨10334768914, 38654705664⟩, 32, [], 32⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10334768914 38654705664 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 70411 (mod 262144): B = 10382544658 (mod 38654705664), clock 32, endpoint 936540434 + 3486784401 z. -/
def route222 : Chain :=
  ⟨⟨10382544658, 38654705664⟩, 32, [], 32⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10382544658 38654705664 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 70653 (mod 262144): B = 10418229010 (mod 38654705664), clock 32, endpoint 34805900 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨10418229010, 38654705664⟩, 32, [], 32⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10418229010 38654705664 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 71879 (mod 262144): B = 10599010066 (mod 38654705664), clock 32, endpoint 106229594 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨10599010066, 38654705664⟩, 32, [], 32⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10599010066 38654705664 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 71986 (mod 262144): B = 10614787858 (mod 38654705664), clock 32, endpoint 319163186 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨10614787858, 38654705664⟩, 32, [], 32⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10614787858 38654705664 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 72446 (mod 262144): B = 10682617618 (mod 38654705664), clock 32, endpoint 35689187 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨10682617618, 38654705664⟩, 32, [], 32⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10682617618 38654705664 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 73059 (mod 262144): B = 10773008146 (mod 38654705664), clock 32, endpoint 971761556 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨10773008146, 38654705664⟩, 32, [], 32⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10773008146 38654705664 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 73405 (mod 262144): B = 10824027922 (mod 38654705664), clock 32, endpoint 108484859 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨10824027922, 38654705664⟩, 32, [], 32⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10824027922 38654705664 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 73530 (mod 262144): B = 10842459922 (mod 38654705664), clock 32, endpoint 978026339 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨10842459922, 38654705664⟩, 32, [], 32⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10842459922 38654705664 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 73869 (mod 262144): B = 10892447506 (mod 38654705664), clock 32, endpoint 12130067 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨10892447506, 38654705664⟩, 32, [], 32⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10892447506 38654705664 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 74877 (mod 262144): B = 11041083154 (mod 38654705664), clock 32, endpoint 36886772 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨11041083154, 38654705664⟩, 32, [], 32⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11041083154 38654705664 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 74926 (mod 262144): B = 11048308498 (mod 38654705664), clock 32, endpoint 2989783730 + 10460353203 z. -/
def route232 : Chain :=
  ⟨⟨11048308498, 38654705664⟩, 32, [], 32⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11048308498 38654705664 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 74981 (mod 262144): B = 11056418578 (mod 38654705664), clock 32, endpoint 8975935154 + 31381059609 z. -/
def route233 : Chain :=
  ⟨⟨11056418578, 38654705664⟩, 32, [], 32⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11056418578 38654705664 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 75282 (mod 262144): B = 11100802834 (mod 38654705664), clock 32, endpoint 12362096 + 43046721 z. -/
def route234 : Chain :=
  ⟨⟨11100802834, 38654705664⟩, 32, [], 32⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11100802834 38654705664 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 75453 (mod 262144): B = 11126017810 (mod 38654705664), clock 32, endpoint 12390176 + 43046721 z. -/
def route235 : Chain :=
  ⟨⟨11126017810, 38654705664⟩, 32, [], 32⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11126017810 38654705664 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 75813 (mod 262144): B = 11179101970 (mod 38654705664), clock 32, endpoint 112043621 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨11179101970, 38654705664⟩, 32, [], 32⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11179101970 38654705664 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 76174 (mod 262144): B = 11232333586 (mod 38654705664), clock 32, endpoint 112577141 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨11232333586, 38654705664⟩, 32, [], 32⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11232333586 38654705664 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 76453 (mod 262144): B = 11273473810 (mod 38654705664), clock 32, endpoint 338968415 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨11273473810, 38654705664⟩, 32, [], 32⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11273473810 38654705664 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 76590 (mod 262144): B = 11293675282 (mod 38654705664), clock 32, endpoint 37730648 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨11293675282, 38654705664⟩, 32, [], 32⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11293675282 38654705664 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 77021 (mod 262144): B = 11357228818 (mod 38654705664), clock 32, endpoint 113828915 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨11357228818, 38654705664⟩, 32, [], 32⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11357228818 38654705664 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 77042 (mod 262144): B = 11360325394 (mod 38654705664), clock 32, endpoint 37953317 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨11360325394, 38654705664⟩, 32, [], 32⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11360325394 38654705664 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 77422 (mod 262144): B = 11416358674 (mod 38654705664), clock 32, endpoint 38140517 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨11416358674, 38654705664⟩, 32, [], 32⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11416358674 38654705664 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 77530 (mod 262144): B = 11432283922 (mod 38654705664), clock 32, endpoint 114581162 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨11432283922, 38654705664⟩, 32, [], 32⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11432283922 38654705664 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 77595 (mod 262144): B = 11441868562 (mod 38654705664), clock 32, endpoint 3096285032 + 10460353203 z. -/
def route244 : Chain :=
  ⟨⟨11441868562, 38654705664⟩, 32, [], 32⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11441868562 38654705664 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 77771 (mod 262144): B = 11467820818 (mod 38654705664), clock 32, endpoint 344811998 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨11467820818, 38654705664⟩, 32, [], 32⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11467820818 38654705664 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 77874 (mod 262144): B = 11483008786 (mod 38654705664), clock 32, endpoint 38363186 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨11483008786, 38654705664⟩, 32, [], 32⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11483008786 38654705664 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 78055 (mod 262144): B = 11509698322 (mod 38654705664), clock 32, endpoint 12817451 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨11509698322, 38654705664⟩, 32, [], 32⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11509698322 38654705664 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 78150 (mod 262144): B = 11523706642 (mod 38654705664), clock 32, endpoint 4277684 + 14348907 z. -/
def route248 : Chain :=
  ⟨⟨11523706642, 38654705664⟩, 32, [], 32⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11523706642 38654705664 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 79287 (mod 262144): B = 11691364114 (mod 38654705664), clock 32, endpoint 351533450 + 1162261467 z. -/
def route249 : Chain :=
  ⟨⟨11691364114, 38654705664⟩, 32, [], 32⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11691364114 38654705664 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 79342 (mod 262144): B = 11699474194 (mod 38654705664), clock 32, endpoint 117259103 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨11699474194, 38654705664⟩, 32, [], 32⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11699474194 38654705664 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 79794 (mod 262144): B = 11766124306 (mod 38654705664), clock 32, endpoint 117927110 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨11766124306, 38654705664⟩, 32, [], 32⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11766124306 38654705664 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 79853 (mod 262144): B = 11774824210 (mod 38654705664), clock 32, endpoint 39338102 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨11774824210, 38654705664⟩, 32, [], 32⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11774824210 38654705664 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 80259 (mod 262144): B = 11834691346 (mod 38654705664), clock 32, endpoint 355842983 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨11834691346, 38654705664⟩, 32, [], 32⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11834691346 38654705664 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 80267 (mod 262144): B = 11835870994 (mod 38654705664), clock 32, endpoint 355878452 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨11835870994, 38654705664⟩, 32, [], 32⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11835870994 38654705664 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 80362 (mod 262144): B = 11849879314 (mod 38654705664), clock 32, endpoint 39588851 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨11849879314, 38654705664⟩, 32, [], 32⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11849879314 38654705664 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 80394 (mod 262144): B = 11854597906 (mod 38654705664), clock 32, endpoint 118813844 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨11854597906, 38654705664⟩, 32, [], 32⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11854597906 38654705664 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 80586 (mod 262144): B = 11882909458 (mod 38654705664), clock 32, endpoint 39699200 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨11882909458, 38654705664⟩, 32, [], 32⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11882909458 38654705664 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 80605 (mod 262144): B = 11885711122 (mod 38654705664), clock 32, endpoint 39708560 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨11885711122, 38654705664⟩, 32, [], 32⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11885711122 38654705664 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 80637 (mod 262144): B = 11890429714 (mod 38654705664), clock 32, endpoint 1072556741 + 3486784401 z. -/
def route259 : Chain :=
  ⟨⟨11890429714, 38654705664⟩, 32, [], 32⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11890429714 38654705664 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 81390 (mod 262144): B = 12001464082 (mod 38654705664), clock 32, endpoint 13365092 + 43046721 z. -/
def route260 : Chain :=
  ⟨⟨12001464082, 38654705664⟩, 32, [], 32⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12001464082 38654705664 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 81842 (mod 262144): B = 12068114194 (mod 38654705664), clock 32, endpoint 13439315 + 43046721 z. -/
def route261 : Chain :=
  ⟨⟨12068114194, 38654705664⟩, 32, [], 32⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12068114194 38654705664 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 81850 (mod 262144): B = 12069293842 (mod 38654705664), clock 32, endpoint 120965654 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨12069293842, 38654705664⟩, 32, [], 32⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12069293842 38654705664 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 82506 (mod 262144): B = 12166024978 (mod 38654705664), clock 32, endpoint 121935152 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨12166024978, 38654705664⟩, 32, [], 32⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12166024978 38654705664 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 83150 (mod 262144): B = 12260986642 (mod 38654705664), clock 32, endpoint 40962305 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨12260986642, 38654705664⟩, 32, [], 32⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12260986642 38654705664 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 83431 (mod 262144): B = 12302421778 (mod 38654705664), clock 32, endpoint 41100734 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨12302421778, 38654705664⟩, 32, [], 32⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12302421778 38654705664 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 84725 (mod 262144): B = 12493229842 (mod 38654705664), clock 32, endpoint 13912733 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨12493229842, 38654705664⟩, 32, [], 32⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12493229842 38654705664 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 84886 (mod 262144): B = 12516970258 (mod 38654705664), clock 32, endpoint 41817512 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨12516970258, 38654705664⟩, 32, [], 32⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12516970258 38654705664 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 84935 (mod 262144): B = 12524195602 (mod 38654705664), clock 32, endpoint 376574852 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨12524195602, 38654705664⟩, 32, [], 32⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12524195602 38654705664 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 85338 (mod 262144): B = 12583620370 (mod 38654705664), clock 32, endpoint 42040181 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨12583620370, 38654705664⟩, 32, [], 32⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12583620370 38654705664 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 85349 (mod 262144): B = 12585242386 (mod 38654705664), clock 32, endpoint 378410393 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨12585242386, 38654705664⟩, 32, [], 32⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12585242386 38654705664 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 85902 (mod 262144): B = 12666785554 (mod 38654705664), clock 32, endpoint 126954074 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨12666785554, 38654705664⟩, 32, [], 32⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12666785554 38654705664 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 86090 (mod 262144): B = 12694507282 (mod 38654705664), clock 32, endpoint 42410639 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨12694507282, 38654705664⟩, 32, [], 32⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12694507282 38654705664 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 86298 (mod 262144): B = 12725178130 (mod 38654705664), clock 32, endpoint 127539317 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨12725178130, 38654705664⟩, 32, [], 32⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12725178130 38654705664 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 86366 (mod 262144): B = 12735205138 (mod 38654705664), clock 32, endpoint 14182202 + 43046721 z. -/
def route274 : Chain :=
  ⟨⟨12735205138, 38654705664⟩, 32, [], 32⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12735205138 38654705664 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 86807 (mod 262144): B = 12800233234 (mod 38654705664), clock 32, endpoint 128291564 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨12800233234, 38654705664⟩, 32, [], 32⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12800233234 38654705664 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 87594 (mod 262144): B = 12916281106 (mod 38654705664), clock 32, endpoint 388363997 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨12916281106, 38654705664⟩, 32, [], 32⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12916281106 38654705664 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 87950 (mod 262144): B = 12968775442 (mod 38654705664), clock 32, endpoint 14442311 + 43046721 z. -/
def route277 : Chain :=
  ⟨⟨12968775442, 38654705664⟩, 32, [], 32⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12968775442 38654705664 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 88277 (mod 262144): B = 13016993554 (mod 38654705664), clock 32, endpoint 130464065 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨13016993554, 38654705664⟩, 32, [], 32⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13016993554 38654705664 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 88445 (mod 262144): B = 13041766162 (mod 38654705664), clock 32, endpoint 43570784 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨13041766162, 38654705664⟩, 32, [], 32⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13041766162 38654705664 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 88510 (mod 262144): B = 13051350802 (mod 38654705664), clock 32, endpoint 43602806 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨13051350802, 38654705664⟩, 32, [], 32⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13051350802 38654705664 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 88762 (mod 262144): B = 13088509714 (mod 38654705664), clock 32, endpoint 131180843 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨13088509714, 38654705664⟩, 32, [], 32⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13088509714 38654705664 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 89371 (mod 262144): B = 13178310418 (mod 38654705664), clock 32, endpoint 1188727904 + 3486784401 z. -/
def route282 : Chain :=
  ⟨⟨13178310418, 38654705664⟩, 32, [], 32⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13178310418 38654705664 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 89403 (mod 262144): B = 13183029010 (mod 38654705664), clock 32, endpoint 3567460610 + 10460353203 z. -/
def route283 : Chain :=
  ⟨⟨13183029010, 38654705664⟩, 32, [], 32⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13183029010 38654705664 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 89542 (mod 262144): B = 13203525394 (mod 38654705664), clock 32, endpoint 14703734 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨13203525394, 38654705664⟩, 32, [], 32⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13203525394 38654705664 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 90381 (mod 262144): B = 13327240978 (mod 38654705664), clock 32, endpoint 14841506 + 43046721 z. -/
def route285 : Chain :=
  ⟨⟨13327240978, 38654705664⟩, 32, [], 32⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13327240978 38654705664 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 90542 (mod 262144): B = 13350981394 (mod 38654705664), clock 32, endpoint 44603831 + 129140163 z. -/
def route286 : Chain :=
  ⟨⟨13350981394, 38654705664⟩, 32, [], 32⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13350981394 38654705664 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 91250 (mod 262144): B = 13455380242 (mod 38654705664), clock 32, endpoint 134857838 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨13455380242, 38654705664⟩, 32, [], 32⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13455380242 38654705664 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 91291 (mod 262144): B = 13461425938 (mod 38654705664), clock 32, endpoint 10928392877 + 31381059609 z. -/
def route288 : Chain :=
  ⟨⟨13461425938, 38654705664⟩, 32, [], 32⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13461425938 38654705664 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 91326 (mod 262144): B = 13466586898 (mod 38654705664), clock 32, endpoint 1214731424 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨13466586898, 38654705664⟩, 32, [], 32⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13466586898 38654705664 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 91493 (mod 262144): B = 13491212050 (mod 38654705664), clock 32, endpoint 1216952687 + 3486784401 z. -/
def route290 : Chain :=
  ⟨⟨13491212050, 38654705664⟩, 32, [], 32⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13491212050 38654705664 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 91783 (mod 262144): B = 13533974290 (mod 38654705664), clock 32, endpoint 135645554 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨13533974290, 38654705664⟩, 32, [], 32⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13533974290 38654705664 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 91802 (mod 262144): B = 13536775954 (mod 38654705664), clock 32, endpoint 135673634 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨13536775954, 38654705664⟩, 32, [], 32⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13536775954 38654705664 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 92330 (mod 262144): B = 13614632722 (mod 38654705664), clock 32, endpoint 136453961 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨13614632722, 38654705664⟩, 32, [], 32⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13614632722 38654705664 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 92877 (mod 262144): B = 13695291154 (mod 38654705664), clock 32, endpoint 15251375 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨13695291154, 38654705664⟩, 32, [], 32⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13695291154 38654705664 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 92987 (mod 262144): B = 13711511314 (mod 38654705664), clock 32, endpoint 11131419755 + 31381059609 z. -/
def route295 : Chain :=
  ⟨⟨13711511314, 38654705664⟩, 32, [], 32⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13711511314 38654705664 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 93383 (mod 262144): B = 13769903890 (mod 38654705664), clock 32, endpoint 46003394 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨13769903890, 38654705664⟩, 32, [], 32⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13769903890 38654705664 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 93533 (mod 262144): B = 13792022290 (mod 38654705664), clock 32, endpoint 138231866 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨13792022290, 38654705664⟩, 32, [], 32⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13792022290 38654705664 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 93781 (mod 262144): B = 13828591378 (mod 38654705664), clock 32, endpoint 138598382 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨13828591378, 38654705664⟩, 32, [], 32⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13828591378 38654705664 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 93787 (mod 262144): B = 13829476114 (mod 38654705664), clock 32, endpoint 3742395716 + 10460353203 z. -/
def route299 : Chain :=
  ⟨⟨13829476114, 38654705664⟩, 32, [], 32⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13829476114 38654705664 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 93949 (mod 262144): B = 13853363986 (mod 38654705664), clock 32, endpoint 46282223 + 129140163 z. -/
def route300 : Chain :=
  ⟨⟨13853363986, 38654705664⟩, 32, [], 32⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13853363986 38654705664 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 94247 (mod 262144): B = 13897305874 (mod 38654705664), clock 32, endpoint 139287080 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨13897305874, 38654705664⟩, 32, [], 32⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13897305874 38654705664 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 94378 (mod 262144): B = 13916622610 (mod 38654705664), clock 32, endpoint 418442051 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨13916622610, 38654705664⟩, 32, [], 32⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13916622610 38654705664 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 95070 (mod 262144): B = 14018662162 (mod 38654705664), clock 32, endpoint 46834463 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨14018662162, 38654705664⟩, 32, [], 32⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14018662162 38654705664 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 95075 (mod 262144): B = 14019399442 (mod 38654705664), clock 32, endpoint 140510774 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨14019399442, 38654705664⟩, 32, [], 32⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14019399442 38654705664 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 96250 (mod 262144): B = 14192660242 (mod 38654705664), clock 32, endpoint 142247297 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨14192660242, 38654705664⟩, 32, [], 32⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14192660242 38654705664 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 96318 (mod 262144): B = 14202687250 (mod 38654705664), clock 32, endpoint 15816422 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨14202687250, 38654705664⟩, 32, [], 32⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14202687250 38654705664 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 96357 (mod 262144): B = 14208438034 (mod 38654705664), clock 32, endpoint 427216295 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨14208438034, 38654705664⟩, 32, [], 32⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14208438034 38654705664 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 96759 (mod 262144): B = 14267715346 (mod 38654705664), clock 32, endpoint 142999544 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨14267715346, 38654705664⟩, 32, [], 32⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14267715346 38654705664 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 96878 (mod 262144): B = 14285262610 (mod 38654705664), clock 32, endpoint 47725139 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨14285262610, 38654705664⟩, 32, [], 32⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14285262610 38654705664 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 98910 (mod 262144): B = 14584893202 (mod 38654705664), clock 32, endpoint 48726164 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨14584893202, 38654705664⟩, 32, [], 32⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14584893202 38654705664 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 99019 (mod 262144): B = 14600965906 (mod 38654705664), clock 32, endpoint 1317056213 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨14600965906, 38654705664⟩, 32, [], 32⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14600965906 38654705664 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 100218 (mod 262144): B = 14777765650 (mod 38654705664), clock 32, endpoint 444334715 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨14777765650, 38654705664⟩, 32, [], 32⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14777765650 38654705664 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 100266 (mod 262144): B = 14784843538 (mod 38654705664), clock 32, endpoint 49394171 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨14784843538, 38654705664⟩, 32, [], 32⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14784843538 38654705664 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 100298 (mod 262144): B = 14789562130 (mod 38654705664), clock 32, endpoint 148229804 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨14789562130, 38654705664⟩, 32, [], 32⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14789562130 38654705664 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 100579 (mod 262144): B = 14830997266 (mod 38654705664), clock 32, endpoint 148645091 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨14830997266, 38654705664⟩, 32, [], 32⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14830997266 38654705664 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 100923 (mod 262144): B = 14881722130 (mod 38654705664), clock 32, endpoint 1342381367 + 3486784401 z. -/
def route316 : Chain :=
  ⟨⟨14881722130, 38654705664⟩, 32, [], 32⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14881722130 38654705664 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 100955 (mod 262144): B = 14886440722 (mod 38654705664), clock 32, endpoint 4028420999 + 10460353203 z. -/
def route317 : Chain :=
  ⟨⟨14886440722, 38654705664⟩, 32, [], 32⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14886440722 38654705664 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 101067 (mod 262144): B = 14902955794 (mod 38654705664), clock 32, endpoint 4032890147 + 10460353203 z. -/
def route318 : Chain :=
  ⟨⟨14902955794, 38654705664⟩, 32, [], 32⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14902955794 38654705664 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 101219 (mod 262144): B = 14925369106 (mod 38654705664), clock 32, endpoint 448772825 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨14925369106, 38654705664⟩, 32, [], 32⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14925369106 38654705664 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 101413 (mod 262144): B = 14953975570 (mod 38654705664), clock 32, endpoint 49959218 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨14953975570, 38654705664⟩, 32, [], 32⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14953975570 38654705664 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 101446 (mod 262144): B = 14958841618 (mod 38654705664), clock 32, endpoint 5552831 + 14348907 z. -/
def route321 : Chain :=
  ⟨⟨14958841618, 38654705664⟩, 32, [], 32⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14958841618 38654705664 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 101507 (mod 262144): B = 14967836434 (mod 38654705664), clock 32, endpoint 1350149168 + 3486784401 z. -/
def route322 : Chain :=
  ⟨⟨14967836434, 38654705664⟩, 32, [], 32⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14967836434 38654705664 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 101850 (mod 262144): B = 15018413842 (mod 38654705664), clock 32, endpoint 50174498 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨15018413842, 38654705664⟩, 32, [], 32⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15018413842 38654705664 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 102171 (mod 262144): B = 15065747218 (mod 38654705664), clock 32, endpoint 12230829434 + 31381059609 z. -/
def route324 : Chain :=
  ⟨⟨15065747218, 38654705664⟩, 32, [], 32⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15065747218 38654705664 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 102186 (mod 262144): B = 15067959058 (mod 38654705664), clock 32, endpoint 151020065 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨15067959058, 38654705664⟩, 32, [], 32⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15067959058 38654705664 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 102919 (mod 262144): B = 15176044306 (mod 38654705664), clock 32, endpoint 152103359 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨15176044306, 38654705664⟩, 32, [], 32⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15176044306 38654705664 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 103493 (mod 262144): B = 15260684050 (mod 38654705664), clock 32, endpoint 458855003 + 1162261467 z. -/
def route327 : Chain :=
  ⟨⟨15260684050, 38654705664⟩, 32, [], 32⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15260684050 38654705664 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 103555 (mod 262144): B = 15269826322 (mod 38654705664), clock 32, endpoint 4132169012 + 10460353203 z. -/
def route328 : Chain :=
  ⟨⟨15269826322, 38654705664⟩, 32, [], 32⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15269826322 38654705664 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 103882 (mod 262144): B = 15318044434 (mod 38654705664), clock 32, endpoint 51175523 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨15318044434, 38654705664⟩, 32, [], 32⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15318044434 38654705664 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 104158 (mod 262144): B = 15358742290 (mod 38654705664), clock 32, endpoint 5701277 + 14348907 z. -/
def route330 : Chain :=
  ⟨⟨15358742290, 38654705664⟩, 32, [], 32⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15358742290 38654705664 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 104234 (mod 262144): B = 15369948946 (mod 38654705664), clock 32, endpoint 17116310 + 43046721 z. -/
def route331 : Chain :=
  ⟨⟨15369948946, 38654705664⟩, 32, [], 32⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15369948946 38654705664 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 104262 (mod 262144): B = 15374077714 (mod 38654705664), clock 32, endpoint 17120909 + 43046721 z. -/
def route332 : Chain :=
  ⟨⟨15374077714, 38654705664⟩, 32, [], 32⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15374077714 38654705664 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 104342 (mod 262144): B = 15385874194 (mod 38654705664), clock 32, endpoint 51402134 + 129140163 z. -/
def route333 : Chain :=
  ⟨⟨15385874194, 38654705664⟩, 32, [], 32⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15385874194 38654705664 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 104733 (mod 262144): B = 15443529490 (mod 38654705664), clock 32, endpoint 51594752 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨15443529490, 38654705664⟩, 32, [], 32⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15443529490 38654705664 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 104765 (mod 262144): B = 15448248082 (mod 38654705664), clock 32, endpoint 154831547 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨15448248082, 38654705664⟩, 32, [], 32⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15448248082 38654705664 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 104957 (mod 262144): B = 15476559634 (mod 38654705664), clock 32, endpoint 51705101 + 129140163 z. -/
def route336 : Chain :=
  ⟨⟨15476559634, 38654705664⟩, 32, [], 32⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15476559634 38654705664 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 104963 (mod 262144): B = 15477444370 (mod 38654705664), clock 32, endpoint 465372506 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨15477444370, 38654705664⟩, 32, [], 32⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15477444370 38654705664 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 105147 (mod 262144): B = 15504576274 (mod 38654705664), clock 32, endpoint 466188302 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨15504576274, 38654705664⟩, 32, [], 32⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15504576274 38654705664 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 105314 (mod 262144): B = 15529201426 (mod 38654705664), clock 32, endpoint 51880970 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨15529201426, 38654705664⟩, 32, [], 32⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15529201426 38654705664 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 105470 (mod 262144): B = 15552204562 (mod 38654705664), clock 32, endpoint 51957821 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨15552204562, 38654705664⟩, 32, [], 32⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15552204562 38654705664 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 105669 (mod 262144): B = 15581548306 (mod 38654705664), clock 32, endpoint 156167561 + 387420489 z. -/
def route341 : Chain :=
  ⟨⟨15581548306, 38654705664⟩, 32, [], 32⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15581548306 38654705664 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 105994 (mod 262144): B = 15629471506 (mod 38654705664), clock 32, endpoint 52215959 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨15629471506, 38654705664⟩, 32, [], 32⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15629471506 38654705664 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 106007 (mod 262144): B = 15631388434 (mod 38654705664), clock 32, endpoint 156667088 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨15631388434, 38654705664⟩, 32, [], 32⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15631388434 38654705664 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 106030 (mod 262144): B = 15634779922 (mod 38654705664), clock 32, endpoint 156701081 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨15634779922, 38654705664⟩, 32, [], 32⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15634779922 38654705664 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 106877 (mod 262144): B = 15759675154 (mod 38654705664), clock 32, endpoint 157952855 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨15759675154, 38654705664⟩, 32, [], 32⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15759675154 38654705664 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 106898 (mod 262144): B = 15762771730 (mod 38654705664), clock 32, endpoint 52661297 + 129140163 z. -/
def route346 : Chain :=
  ⟨⟨15762771730, 38654705664⟩, 32, [], 32⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15762771730 38654705664 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 107117 (mod 262144): B = 15795064594 (mod 38654705664), clock 32, endpoint 17589728 + 43046721 z. -/
def route347 : Chain :=
  ⟨⟨15795064594, 38654705664⟩, 32, [], 32⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15795064594 38654705664 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 107786 (mod 262144): B = 15893712658 (mod 38654705664), clock 32, endpoint 159296258 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨15893712658, 38654705664⟩, 32, [], 32⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15893712658 38654705664 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 108709 (mod 262144): B = 16029814546 (mod 38654705664), clock 32, endpoint 160660352 + 387420489 z. -/
def route349 : Chain :=
  ⟨⟨16029814546, 38654705664⟩, 32, [], 32⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16029814546 38654705664 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 109189 (mod 262144): B = 16100593426 (mod 38654705664), clock 32, endpoint 484109219 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨16100593426, 38654705664⟩, 32, [], 32⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16100593426 38654705664 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 109467 (mod 262144): B = 16141586194 (mod 38654705664), clock 32, endpoint 4368076022 + 10460353203 z. -/
def route351 : Chain :=
  ⟨⟨16141586194, 38654705664⟩, 32, [], 32⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16141586194 38654705664 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 109662 (mod 262144): B = 16170340114 (mod 38654705664), clock 32, endpoint 18007643 + 43046721 z. -/
def route352 : Chain :=
  ⟨⟨16170340114, 38654705664⟩, 32, [], 32⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16170340114 38654705664 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 109709 (mod 262144): B = 16177270546 (mod 38654705664), clock 32, endpoint 54046082 + 129140163 z. -/
def route353 : Chain :=
  ⟨⟨16177270546, 38654705664⟩, 32, [], 32⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16177270546 38654705664 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 109998 (mod 262144): B = 16219885330 (mod 38654705664), clock 32, endpoint 54188453 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨16219885330, 38654705664⟩, 32, [], 32⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16219885330 38654705664 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 110114 (mod 262144): B = 16236990226 (mod 38654705664), clock 32, endpoint 18081866 + 43046721 z. -/
def route355 : Chain :=
  ⟨⟨16236990226, 38654705664⟩, 32, [], 32⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16236990226 38654705664 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 110461 (mod 262144): B = 16288157458 (mod 38654705664), clock 32, endpoint 54416540 + 129140163 z. -/
def route356 : Chain :=
  ⟨⟨16288157458, 38654705664⟩, 32, [], 32⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16288157458 38654705664 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 111154 (mod 262144): B = 16390344466 (mod 38654705664), clock 32, endpoint 164273798 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨16390344466, 38654705664⟩, 32, [], 32⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16390344466 38654705664 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 111934 (mod 262144): B = 16505360146 (mod 38654705664), clock 32, endpoint 18380729 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨16505360146, 38654705664⟩, 32, [], 32⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16505360146 38654705664 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 111965 (mod 262144): B = 16509931282 (mod 38654705664), clock 32, endpoint 496417106 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨16509931282, 38654705664⟩, 32, [], 32⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16509931282 38654705664 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 112186 (mod 262144): B = 16542519058 (mod 38654705664), clock 32, endpoint 497396945 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨16542519058, 38654705664⟩, 32, [], 32⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16542519058 38654705664 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 113157 (mod 262144): B = 16685698834 (mod 38654705664), clock 32, endpoint 167234015 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨16685698834, 38654705664⟩, 32, [], 32⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16685698834 38654705664 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 113287 (mod 262144): B = 16704868114 (mod 38654705664), clock 32, endpoint 55808714 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨16704868114, 38654705664⟩, 32, [], 32⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16704868114 38654705664 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 113677 (mod 262144): B = 16762375954 (mod 38654705664), clock 32, endpoint 18666947 + 43046721 z. -/
def route363 : Chain :=
  ⟨⟨16762375954, 38654705664⟩, 32, [], 32⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16762375954 38654705664 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 113739 (mod 262144): B = 16771518226 (mod 38654705664), clock 32, endpoint 56031383 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨16771518226, 38654705664⟩, 32, [], 32⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16771518226 38654705664 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 114814 (mod 262144): B = 16930033426 (mod 38654705664), clock 32, endpoint 56560961 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨16930033426, 38654705664⟩, 32, [], 32⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16930033426 38654705664 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 114866 (mod 262144): B = 16937701138 (mod 38654705664), clock 32, endpoint 18862193 + 43046721 z. -/
def route366 : Chain :=
  ⟨⟨16937701138, 38654705664⟩, 32, [], 32⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16937701138 38654705664 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 116222 (mod 262144): B = 17137651474 (mod 38654705664), clock 32, endpoint 19084862 + 43046721 z. -/
def route367 : Chain :=
  ⟨⟨17137651474, 38654705664⟩, 32, [], 32⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17137651474 38654705664 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 116701 (mod 262144): B = 17208282898 (mod 38654705664), clock 32, endpoint 172471664 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨17208282898, 38654705664⟩, 32, [], 32⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17208282898 38654705664 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 117091 (mod 262144): B = 17265790738 (mod 38654705664), clock 32, endpoint 173048042 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨17265790738, 38654705664⟩, 32, [], 32⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17265790738 38654705664 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 117230 (mod 262144): B = 17286287122 (mod 38654705664), clock 32, endpoint 57751157 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨17286287122, 38654705664⟩, 32, [], 32⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17286287122 38654705664 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 117262 (mod 262144): B = 17291005714 (mod 38654705664), clock 32, endpoint 173300762 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨17291005714, 38654705664⟩, 32, [], 32⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17291005714 38654705664 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 117507 (mod 262144): B = 17327132434 (mod 38654705664), clock 32, endpoint 1562965598 + 3486784401 z. -/
def route372 : Chain :=
  ⟨⟨17327132434, 38654705664⟩, 32, [], 32⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17327132434 38654705664 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 117682 (mod 262144): B = 17352937234 (mod 38654705664), clock 32, endpoint 57973826 + 129140163 z. -/
def route373 : Chain :=
  ⟨⟨17352937234, 38654705664⟩, 32, [], 32⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17352937234 38654705664 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 117754 (mod 262144): B = 17363554066 (mod 38654705664), clock 32, endpoint 58009295 + 129140163 z. -/
def route374 : Chain :=
  ⟨⟨17363554066, 38654705664⟩, 32, [], 32⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17363554066 38654705664 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 118618 (mod 262144): B = 17490956050 (mod 38654705664), clock 32, endpoint 175304783 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨17490956050, 38654705664⟩, 32, [], 32⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17490956050 38654705664 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 118642 (mod 262144): B = 17494494994 (mod 38654705664), clock 32, endpoint 175340252 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨17494494994, 38654705664⟩, 32, [], 32⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17494494994 38654705664 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 118667 (mod 262144): B = 17498181394 (mod 38654705664), clock 32, endpoint 4735184366 + 10460353203 z. -/
def route377 : Chain :=
  ⟨⟨17498181394, 38654705664⟩, 32, [], 32⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17498181394 38654705664 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 118749 (mod 262144): B = 17510272786 (mod 38654705664), clock 32, endpoint 526495160 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨17510272786, 38654705664⟩, 32, [], 32⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17510272786 38654705664 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 118839 (mod 262144): B = 17523543826 (mod 38654705664), clock 32, endpoint 1580682566 + 3486784401 z. -/
def route379 : Chain :=
  ⟨⟨17523543826, 38654705664⟩, 32, [], 32⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17523543826 38654705664 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 119013 (mod 262144): B = 17549201170 (mod 38654705664), clock 32, endpoint 175888550 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨17549201170, 38654705664⟩, 32, [], 32⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17549201170 38654705664 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 119991 (mod 262144): B = 17693413138 (mod 38654705664), clock 32, endpoint 4788016049 + 10460353203 z. -/
def route381 : Chain :=
  ⟨⟨17693413138, 38654705664⟩, 32, [], 32⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17693413138 38654705664 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 119995 (mod 262144): B = 17694002962 (mod 38654705664), clock 32, endpoint 1596058553 + 3486784401 z. -/
def route382 : Chain :=
  ⟨⟨17694002962, 38654705664⟩, 32, [], 32⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17694002962 38654705664 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 122206 (mod 262144): B = 18020028178 (mod 38654705664), clock 32, endpoint 60202487 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨18020028178, 38654705664⟩, 32, [], 32⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18020028178 38654705664 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 122314 (mod 262144): B = 18035953426 (mod 38654705664), clock 32, endpoint 180767072 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨18035953426, 38654705664⟩, 32, [], 32⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18035953426 38654705664 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 122558 (mod 262144): B = 18071932690 (mod 38654705664), clock 32, endpoint 20125298 + 43046721 z. -/
def route385 : Chain :=
  ⟨⟨18071932690, 38654705664⟩, 32, [], 32⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18071932690 38654705664 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 122595 (mod 262144): B = 18077388562 (mod 38654705664), clock 32, endpoint 181182359 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨18077388562, 38654705664⟩, 32, [], 32⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18077388562 38654705664 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 123397 (mod 262144): B = 18195648274 (mod 38654705664), clock 32, endpoint 547102883 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨18195648274, 38654705664⟩, 32, [], 32⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18195648274 38654705664 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 124103 (mod 262144): B = 18299752210 (mod 38654705664), clock 32, endpoint 183411020 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨18299752210, 38654705664⟩, 32, [], 32⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18299752210 38654705664 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 124295 (mod 262144): B = 18328063762 (mod 38654705664), clock 32, endpoint 61231592 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨18328063762, 38654705664⟩, 32, [], 32⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18328063762 38654705664 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 124314 (mod 262144): B = 18330865426 (mod 38654705664), clock 32, endpoint 61240952 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨18330865426, 38654705664⟩, 32, [], 32⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18330865426 38654705664 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 124462 (mod 262144): B = 18352688914 (mod 38654705664), clock 32, endpoint 551824751 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨18352688914, 38654705664⟩, 32, [], 32⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18352688914 38654705664 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 124637 (mod 262144): B = 18378493714 (mod 38654705664), clock 32, endpoint 61400072 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨18378493714, 38654705664⟩, 32, [], 32⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18378493714 38654705664 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 124669 (mod 262144): B = 18383212306 (mod 38654705664), clock 32, endpoint 184247507 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨18383212306, 38654705664⟩, 32, [], 32⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18383212306 38654705664 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 124818 (mod 262144): B = 18405183250 (mod 38654705664), clock 32, endpoint 20496413 + 43046721 z. -/
def route394 : Chain :=
  ⟨⟨18405183250, 38654705664⟩, 32, [], 32⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18405183250 38654705664 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 124875 (mod 262144): B = 18413588242 (mod 38654705664), clock 32, endpoint 553655855 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨18413588242, 38654705664⟩, 32, [], 32⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18413588242 38654705664 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 125243 (mod 262144): B = 18467852050 (mod 38654705664), clock 32, endpoint 4997587025 + 10460353203 z. -/
def route396 : Chain :=
  ⟨⟨18467852050, 38654705664⟩, 32, [], 32⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18467852050 38654705664 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 126106 (mod 262144): B = 18595106578 (mod 38654705664), clock 32, endpoint 186371237 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨18595106578, 38654705664⟩, 32, [], 32⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18595106578 38654705664 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 126293 (mod 262144): B = 18622680850 (mod 38654705664), clock 32, endpoint 62215868 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨18622680850, 38654705664⟩, 32, [], 32⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18622680850 38654705664 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 126394 (mod 262144): B = 18637573906 (mod 38654705664), clock 32, endpoint 560390609 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨18637573906, 38654705664⟩, 32, [], 32⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18637573906 38654705664 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 126557 (mod 262144): B = 18661609234 (mod 38654705664), clock 32, endpoint 187037768 + 387420489 z. -/
def route400 : Chain :=
  ⟨⟨18661609234, 38654705664⟩, 32, [], 32⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18661609234 38654705664 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 127363 (mod 262144): B = 18780458770 (mod 38654705664), clock 32, endpoint 564686840 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨18780458770, 38654705664⟩, 32, [], 32⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18780458770 38654705664 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 128085 (mod 262144): B = 18886922002 (mod 38654705664), clock 32, endpoint 189295985 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨18886922002, 38654705664⟩, 32, [], 32⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18886922002 38654705664 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 128253 (mod 262144): B = 18911694610 (mod 38654705664), clock 32, endpoint 63181424 + 129140163 z. -/
def route403 : Chain :=
  ⟨⟨18911694610, 38654705664⟩, 32, [], 32⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18911694610 38654705664 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 128605 (mod 262144): B = 18963599122 (mod 38654705664), clock 32, endpoint 21118277 + 43046721 z. -/
def route404 : Chain :=
  ⟨⟨18963599122, 38654705664⟩, 32, [], 32⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18963599122 38654705664 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 128766 (mod 262144): B = 18987339538 (mod 38654705664), clock 32, endpoint 63434144 + 129140163 z. -/
def route405 : Chain :=
  ⟨⟨18987339538, 38654705664⟩, 32, [], 32⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18987339538 38654705664 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 129093 (mod 262144): B = 19035557650 (mod 38654705664), clock 32, endpoint 572357099 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨19035557650, 38654705664⟩, 32, [], 32⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19035557650 38654705664 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 129165 (mod 262144): B = 19046174482 (mod 38654705664), clock 32, endpoint 63630704 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨19046174482, 38654705664⟩, 32, [], 32⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19046174482 38654705664 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 129293 (mod 262144): B = 19065048850 (mod 38654705664), clock 32, endpoint 21231254 + 43046721 z. -/
def route408 : Chain :=
  ⟨⟨19065048850, 38654705664⟩, 32, [], 32⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19065048850 38654705664 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 130074 (mod 262144): B = 19180211986 (mod 38654705664), clock 32, endpoint 576706535 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨19180211986, 38654705664⟩, 32, [], 32⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19180211986 38654705664 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 130122 (mod 262144): B = 19187289874 (mod 38654705664), clock 32, endpoint 64102151 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨19187289874, 38654705664⟩, 32, [], 32⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19187289874 38654705664 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 130194 (mod 262144): B = 19197906706 (mod 38654705664), clock 32, endpoint 64137620 + 129140163 z. -/
def route411 : Chain :=
  ⟨⟨19197906706, 38654705664⟩, 32, [], 32⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19197906706 38654705664 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 130365 (mod 262144): B = 19223121682 (mod 38654705664), clock 32, endpoint 64221860 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨19223121682, 38654705664⟩, 32, [], 32⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19223121682 38654705664 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 130999 (mod 262144): B = 19316608786 (mod 38654705664), clock 32, endpoint 580807685 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨19316608786, 38654705664⟩, 32, [], 32⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19316608786 38654705664 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 131326 (mod 262144): B = 19364826898 (mod 38654705664), clock 32, endpoint 64695278 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨19364826898, 38654705664⟩, 32, [], 32⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19364826898 38654705664 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 131610 (mod 262144): B = 19406704402 (mod 38654705664), clock 32, endpoint 194505554 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨19406704402, 38654705664⟩, 32, [], 32⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19406704402 38654705664 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 131698 (mod 262144): B = 19419680530 (mod 38654705664), clock 32, endpoint 583906826 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨19419680530, 38654705664⟩, 32, [], 32⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19419680530 38654705664 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 132043 (mod 262144): B = 19470552850 (mod 38654705664), clock 32, endpoint 195145481 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨19470552850, 38654705664⟩, 32, [], 32⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19470552850 38654705664 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 132053 (mod 262144): B = 19472027410 (mod 38654705664), clock 32, endpoint 585480779 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨19472027410, 38654705664⟩, 32, [], 32⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19472027410 38654705664 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 132157 (mod 262144): B = 19487362834 (mod 38654705664), clock 32, endpoint 195313961 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨19487362834, 38654705664⟩, 32, [], 32⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19487362834 38654705664 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 133061 (mod 262144): B = 19620663058 (mod 38654705664), clock 32, endpoint 196649975 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨19620663058, 38654705664⟩, 32, [], 32⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19620663058 38654705664 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 133546 (mod 262144): B = 19692179218 (mod 38654705664), clock 32, endpoint 197366753 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨19692179218, 38654705664⟩, 32, [], 32⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19692179218 38654705664 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 133589 (mod 262144): B = 19698519826 (mod 38654705664), clock 32, endpoint 197430302 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨19698519826, 38654705664⟩, 32, [], 32⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19698519826 38654705664 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 133690 (mod 262144): B = 19713412882 (mod 38654705664), clock 32, endpoint 592738706 + 1162261467 z. -/
def route423 : Chain :=
  ⟨⟨19713412882, 38654705664⟩, 32, [], 32⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19713412882 38654705664 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 133979 (mod 262144): B = 19756027666 (mod 38654705664), clock 32, endpoint 1782060113 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨19756027666, 38654705664⟩, 32, [], 32⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19756027666 38654705664 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 134043 (mod 262144): B = 19765464850 (mod 38654705664), clock 32, endpoint 16046202404 + 31381059609 z. -/
def route425 : Chain :=
  ⟨⟨19765464850, 38654705664⟩, 32, [], 32⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19765464850 38654705664 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 134531 (mod 262144): B = 19837423378 (mod 38654705664), clock 32, endpoint 198822476 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨19837423378, 38654705664⟩, 32, [], 32⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19837423378 38654705664 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 135230 (mod 262144): B = 19940495122 (mod 38654705664), clock 32, endpoint 22206170 + 43046721 z. -/
def route427 : Chain :=
  ⟨⟨19940495122, 38654705664⟩, 32, [], 32⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19940495122 38654705664 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 135525 (mod 262144): B = 19983994642 (mod 38654705664), clock 32, endpoint 200291501 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨19983994642, 38654705664⟩, 32, [], 32⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19983994642 38654705664 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 135738 (mod 262144): B = 20015402770 (mod 38654705664), clock 32, endpoint 1805456621 + 3486784401 z. -/
def route429 : Chain :=
  ⟨⟨20015402770, 38654705664⟩, 32, [], 32⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20015402770 38654705664 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 135863 (mod 262144): B = 20033834770 (mod 38654705664), clock 32, endpoint 200791028 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨20033834770, 38654705664⟩, 32, [], 32⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20033834770 38654705664 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 136567 (mod 262144): B = 20137643794 (mod 38654705664), clock 32, endpoint 201831464 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨20137643794, 38654705664⟩, 32, [], 32⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20137643794 38654705664 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 136682 (mod 262144): B = 20154601234 (mod 38654705664), clock 32, endpoint 67333808 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨20154601234, 38654705664⟩, 32, [], 32⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20154601234 38654705664 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 136754 (mod 262144): B = 20165218066 (mod 38654705664), clock 32, endpoint 67369277 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨20165218066, 38654705664⟩, 32, [], 32⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20165218066 38654705664 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 137095 (mod 262144): B = 20215500562 (mod 38654705664), clock 32, endpoint 202611791 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨20215500562, 38654705664⟩, 32, [], 32⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20215500562 38654705664 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 137258 (mod 262144): B = 20239535890 (mod 38654705664), clock 32, endpoint 22539188 + 43046721 z. -/
def route435 : Chain :=
  ⟨⟨20239535890, 38654705664⟩, 32, [], 32⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20239535890 38654705664 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 137975 (mod 262144): B = 20345261842 (mod 38654705664), clock 32, endpoint 203912336 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨20345261842, 38654705664⟩, 32, [], 32⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20345261842 38654705664 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 138565 (mod 262144): B = 20432260882 (mod 38654705664), clock 32, endpoint 204784292 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨20432260882, 38654705664⟩, 32, [], 32⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20432260882 38654705664 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 138733 (mod 262144): B = 20457033490 (mod 38654705664), clock 32, endpoint 68344193 + 129140163 z. -/
def route438 : Chain :=
  ⟨⟨20457033490, 38654705664⟩, 32, [], 32⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20457033490 38654705664 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 139054 (mod 262144): B = 20504366866 (mod 38654705664), clock 32, endpoint 205506983 + 387420489 z. -/
def route439 : Chain :=
  ⟨⟨20504366866, 38654705664⟩, 32, [], 32⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20504366866 38654705664 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 139162 (mod 262144): B = 20520292114 (mod 38654705664), clock 32, endpoint 616999781 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨20520292114, 38654705664⟩, 32, [], 32⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20520292114 38654705664 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 139242 (mod 262144): B = 20532088594 (mod 38654705664), clock 32, endpoint 68594942 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨20532088594, 38654705664⟩, 32, [], 32⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20532088594 38654705664 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 139895 (mod 262144): B = 20628377362 (mod 38654705664), clock 32, endpoint 5582246969 + 10460353203 z. -/
def route442 : Chain :=
  ⟨⟨20628377362, 38654705664⟩, 32, [], 32⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20628377362 38654705664 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 139979 (mod 262144): B = 20640763666 (mod 38654705664), clock 32, endpoint 620622092 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨20640763666, 38654705664⟩, 32, [], 32⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20640763666 38654705664 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 140074 (mod 262144): B = 20654771986 (mod 38654705664), clock 32, endpoint 69004811 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨20654771986, 38654705664⟩, 32, [], 32⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20654771986 38654705664 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 141029 (mod 262144): B = 20795592466 (mod 38654705664), clock 32, endpoint 208425818 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨20795592466, 38654705664⟩, 32, [], 32⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20795592466 38654705664 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 141102 (mod 262144): B = 20806356754 (mod 38654705664), clock 32, endpoint 23170412 + 43046721 z. -/
def route446 : Chain :=
  ⟨⟨20806356754, 38654705664⟩, 32, [], 32⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20806356754 38654705664 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 141141 (mod 262144): B = 20812107538 (mod 38654705664), clock 32, endpoint 625774025 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨20812107538, 38654705664⟩, 32, [], 32⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20812107538 38654705664 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 141221 (mod 262144): B = 20823904018 (mod 38654705664), clock 32, endpoint 69569858 + 129140163 z. -/
def route448 : Chain :=
  ⟨⟨20823904018, 38654705664⟩, 32, [], 32⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20823904018 38654705664 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 141662 (mod 262144): B = 20888932114 (mod 38654705664), clock 32, endpoint 69787109 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨20888932114, 38654705664⟩, 32, [], 32⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20888932114 38654705664 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 142007 (mod 262144): B = 20939804434 (mod 38654705664), clock 32, endpoint 629613587 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨20939804434, 38654705664⟩, 32, [], 32⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20939804434 38654705664 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 142283 (mod 262144): B = 20980502290 (mod 38654705664), clock 32, endpoint 630837281 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨20980502290, 38654705664⟩, 32, [], 32⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20980502290 38654705664 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 142467 (mod 262144): B = 21007634194 (mod 38654705664), clock 32, endpoint 631653077 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨21007634194, 38654705664⟩, 32, [], 32⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21007634194 38654705664 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 142862 (mod 262144): B = 21065879314 (mod 38654705664), clock 32, endpoint 70378265 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨21065879314, 38654705664⟩, 32, [], 32⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21065879314 38654705664 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 143013 (mod 262144): B = 21088145170 (mod 38654705664), clock 32, endpoint 211357955 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨21088145170, 38654705664⟩, 32, [], 32⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21088145170 38654705664 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 143242 (mod 262144): B = 21121912594 (mod 38654705664), clock 32, endpoint 70565465 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨21121912594, 38654705664⟩, 32, [], 32⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21121912594 38654705664 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 144007 (mod 262144): B = 21234716434 (mod 38654705664), clock 32, endpoint 212826980 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨21234716434, 38654705664⟩, 32, [], 32⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21234716434 38654705664 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 144218 (mod 262144): B = 21265829650 (mod 38654705664), clock 32, endpoint 71046272 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨21265829650, 38654705664⟩, 32, [], 32⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21265829650 38654705664 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 144254 (mod 262144): B = 21271138066 (mod 38654705664), clock 32, endpoint 213192020 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨21271138066, 38654705664⟩, 32, [], 32⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21271138066 38654705664 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 144483 (mod 262144): B = 21304905490 (mod 38654705664), clock 32, endpoint 213530456 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨21304905490, 38654705664⟩, 32, [], 32⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21304905490 38654705664 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 144654 (mod 262144): B = 21330120466 (mod 38654705664), clock 32, endpoint 213783176 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨21330120466, 38654705664⟩, 32, [], 32⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21330120466 38654705664 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 144771 (mod 262144): B = 21347372818 (mod 38654705664), clock 32, endpoint 641868266 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨21347372818, 38654705664⟩, 32, [], 32⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21347372818 38654705664 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 145614 (mod 262144): B = 21471678226 (mod 38654705664), clock 32, endpoint 215201954 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨21471678226, 38654705664⟩, 32, [], 32⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21471678226 38654705664 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 145802 (mod 262144): B = 21499399954 (mod 38654705664), clock 32, endpoint 71826599 + 129140163 z. -/
def route463 : Chain :=
  ⟨⟨21499399954, 38654705664⟩, 32, [], 32⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21499399954 38654705664 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 145854 (mod 262144): B = 21507067666 (mod 38654705664), clock 32, endpoint 23950739 + 43046721 z. -/
def route464 : Chain :=
  ⟨⟨21507067666, 38654705664⟩, 32, [], 32⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21507067666 38654705664 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 146634 (mod 262144): B = 21622083346 (mod 38654705664), clock 32, endpoint 72236468 + 129140163 z. -/
def route465 : Chain :=
  ⟨⟨21622083346, 38654705664⟩, 32, [], 32⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21622083346 38654705664 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 146685 (mod 262144): B = 21629603602 (mod 38654705664), clock 32, endpoint 216784775 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨21629603602, 38654705664⟩, 32, [], 32⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21629603602 38654705664 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 147591 (mod 262144): B = 21763198738 (mod 38654705664), clock 32, endpoint 72707915 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨21763198738, 38654705664⟩, 32, [], 32⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21763198738 38654705664 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 147610 (mod 262144): B = 21766000402 (mod 38654705664), clock 32, endpoint 72717275 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨21766000402, 38654705664⟩, 32, [], 32⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21766000402 38654705664 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 147662 (mod 262144): B = 21773668114 (mod 38654705664), clock 32, endpoint 24247631 + 43046721 z. -/
def route469 : Chain :=
  ⟨⟨21773668114, 38654705664⟩, 32, [], 32⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21773668114 38654705664 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 148294 (mod 262144): B = 21866860306 (mod 38654705664), clock 32, endpoint 8117138 + 14348907 z. -/
def route470 : Chain :=
  ⟨⟨21866860306, 38654705664⟩, 32, [], 32⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21866860306 38654705664 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 148474 (mod 262144): B = 21893402386 (mod 38654705664), clock 32, endpoint 219428723 + 387420489 z. -/
def route471 : Chain :=
  ⟨⟨21893402386, 38654705664⟩, 32, [], 32⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21893402386 38654705664 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 148666 (mod 262144): B = 21921713938 (mod 38654705664), clock 32, endpoint 73237493 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨21921713938, 38654705664⟩, 32, [], 32⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21921713938 38654705664 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 148763 (mod 262144): B = 21936017170 (mod 38654705664), clock 32, endpoint 5936107484 + 10460353203 z. -/
def route473 : Chain :=
  ⟨⟨21936017170, 38654705664⟩, 32, [], 32⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21936017170 38654705664 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 149126 (mod 262144): B = 21989543698 (mod 38654705664), clock 32, endpoint 73464104 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨21989543698, 38654705664⟩, 32, [], 32⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21989543698 38654705664 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 149589 (mod 262144): B = 22057815826 (mod 38654705664), clock 32, endpoint 73692191 + 129140163 z. -/
def route475 : Chain :=
  ⟨⟨22057815826, 38654705664⟩, 32, [], 32⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22057815826 38654705664 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 149987 (mod 262144): B = 22116503314 (mod 38654705664), clock 32, endpoint 221664773 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨22116503314, 38654705664⟩, 32, [], 32⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22116503314 38654705664 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 150254 (mod 262144): B = 22155874066 (mod 38654705664), clock 32, endpoint 74019791 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨22155874066, 38654705664⟩, 32, [], 32⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22155874066 38654705664 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 150366 (mod 262144): B = 22172389138 (mod 38654705664), clock 32, endpoint 222224897 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨22172389138, 38654705664⟩, 32, [], 32⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22172389138 38654705664 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 150597 (mod 262144): B = 22206451474 (mod 38654705664), clock 32, endpoint 667698860 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨22206451474, 38654705664⟩, 32, [], 32⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22206451474 38654705664 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 151179 (mod 262144): B = 22292270866 (mod 38654705664), clock 32, endpoint 670279259 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨22292270866, 38654705664⟩, 32, [], 32⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22292270866 38654705664 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 152414 (mod 262144): B = 22474379026 (mod 38654705664), clock 32, endpoint 25027958 + 43046721 z. -/
def route481 : Chain :=
  ⟨⟨22474379026, 38654705664⟩, 32, [], 32⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22474379026 38654705664 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 152510 (mod 262144): B = 22488534802 (mod 38654705664), clock 32, endpoint 676180487 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨22488534802, 38654705664⟩, 32, [], 32⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22488534802 38654705664 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 152599 (mod 262144): B = 22501658386 (mod 38654705664), clock 32, endpoint 2029725236 + 3486784401 z. -/
def route483 : Chain :=
  ⟨⟨22501658386, 38654705664⟩, 32, [], 32⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22501658386 38654705664 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 152965 (mod 262144): B = 22555627282 (mod 38654705664), clock 32, endpoint 226065935 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨22555627282, 38654705664⟩, 32, [], 32⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22555627282 38654705664 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 153227 (mod 262144): B = 22594260754 (mod 38654705664), clock 32, endpoint 2038078280 + 3486784401 z. -/
def route485 : Chain :=
  ⟨⟨22594260754, 38654705664⟩, 32, [], 32⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22594260754 38654705664 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 153266 (mod 262144): B = 22600011538 (mod 38654705664), clock 32, endpoint 75503594 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨22600011538, 38654705664⟩, 32, [], 32⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22600011538 38654705664 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 153926 (mod 262144): B = 22697332498 (mod 38654705664), clock 32, endpoint 8425415 + 14348907 z. -/
def route487 : Chain :=
  ⟨⟨22697332498, 38654705664⟩, 32, [], 32⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22697332498 38654705664 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 154222 (mod 262144): B = 22740979474 (mod 38654705664), clock 32, endpoint 25324850 + 43046721 z. -/
def route488 : Chain :=
  ⟨⟨22740979474, 38654705664⟩, 32, [], 32⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22740979474 38654705664 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 154493 (mod 262144): B = 22780940050 (mod 38654705664), clock 32, endpoint 76108052 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨22780940050, 38654705664⟩, 32, [], 32⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22780940050 38654705664 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 154565 (mod 262144): B = 22791556882 (mod 38654705664), clock 32, endpoint 76143521 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨22791556882, 38654705664⟩, 32, [], 32⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22791556882 38654705664 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 155715 (mod 262144): B = 22961131282 (mod 38654705664), clock 32, endpoint 2071171235 + 3486784401 z. -/
def route491 : Chain :=
  ⟨⟨22961131282, 38654705664⟩, 32, [], 32⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22961131282 38654705664 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 155767 (mod 262144): B = 22968798994 (mod 38654705664), clock 32, endpoint 230206988 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨22968798994, 38654705664⟩, 32, [], 32⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22968798994 38654705664 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 155962 (mod 262144): B = 22997552914 (mod 38654705664), clock 32, endpoint 230495177 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨22997552914, 38654705664⟩, 32, [], 32⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22997552914 38654705664 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 156069 (mod 262144): B = 23013330706 (mod 38654705664), clock 32, endpoint 691959935 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨23013330706, 38654705664⟩, 32, [], 32⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23013330706 38654705664 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 157275 (mod 262144): B = 23191162642 (mod 38654705664), clock 32, endpoint 6275762507 + 10460353203 z. -/
def route495 : Chain :=
  ⟨⟨23191162642, 38654705664⟩, 32, [], 32⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23191162642 38654705664 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 157701 (mod 262144): B = 23253978898 (mod 38654705664), clock 32, endpoint 699195692 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨23253978898, 38654705664⟩, 32, [], 32⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23253978898 38654705664 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 157917 (mod 262144): B = 23285829394 (mod 38654705664), clock 32, endpoint 233384456 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨23285829394, 38654705664⟩, 32, [], 32⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23285829394 38654705664 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 159146 (mod 262144): B = 23467052818 (mod 38654705664), clock 32, endpoint 78400262 + 129140163 z. -/
def route498 : Chain :=
  ⟨⟨23467052818, 38654705664⟩, 32, [], 32⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23467052818 38654705664 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 159687 (mod 262144): B = 23546826514 (mod 38654705664), clock 32, endpoint 2124002918 + 3486784401 z. -/
def route499 : Chain :=
  ⟨⟨23546826514, 38654705664⟩, 32, [], 32⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23546826514 38654705664 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 160698 (mod 262144): B = 23695904530 (mod 38654705664), clock 32, endpoint 712483418 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨23695904530, 38654705664⟩, 32, [], 32⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23695904530 38654705664 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 161006 (mod 262144): B = 23741320978 (mod 38654705664), clock 32, endpoint 26438852 + 43046721 z. -/
def route501 : Chain :=
  ⟨⟨23741320978, 38654705664⟩, 32, [], 32⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23741320978 38654705664 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 161053 (mod 262144): B = 23748251410 (mod 38654705664), clock 32, endpoint 79339709 + 129140163 z. -/
def route502 : Chain :=
  ⟨⟨23748251410, 38654705664⟩, 32, [], 32⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23748251410 38654705664 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 161466 (mod 262144): B = 23809150738 (mod 38654705664), clock 32, endpoint 238629494 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨23809150738, 38654705664⟩, 32, [], 32⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23809150738 38654705664 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 161470 (mod 262144): B = 23809740562 (mod 38654705664), clock 32, endpoint 26515046 + 43046721 z. -/
def route504 : Chain :=
  ⟨⟨23809740562, 38654705664⟩, 32, [], 32⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23809740562 38654705664 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 161629 (mod 262144): B = 23833186066 (mod 38654705664), clock 32, endpoint 26541155 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨23833186066, 38654705664⟩, 32, [], 32⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23833186066 38654705664 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 161686 (mod 262144): B = 23841591058 (mod 38654705664), clock 32, endpoint 26550515 + 43046721 z. -/
def route506 : Chain :=
  ⟨⟨23841591058, 38654705664⟩, 32, [], 32⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23841591058 38654705664 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 161911 (mod 262144): B = 23874768658 (mod 38654705664), clock 32, endpoint 717861467 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨23874768658, 38654705664⟩, 32, [], 32⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23874768658 38654705664 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 161947 (mod 262144): B = 23880077074 (mod 38654705664), clock 32, endpoint 1570312097039 + 2541865828329 z. -/
def route508 : Chain :=
  ⟨⟨23880077074, 38654705664⟩, 32, [], 32⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23880077074 38654705664 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 162246 (mod 262144): B = 23924166418 (mod 38654705664), clock 32, endpoint 79927418 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨23924166418, 38654705664⟩, 32, [], 32⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23924166418 38654705664 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 162563 (mod 262144): B = 23970909970 (mod 38654705664), clock 32, endpoint 6486770000 + 10460353203 z. -/
def route510 : Chain :=
  ⟨⟨23970909970, 38654705664⟩, 32, [], 32⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23970909970 38654705664 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 162570 (mod 262144): B = 23971942162 (mod 38654705664), clock 32, endpoint 19461147986 + 31381059609 z. -/
def route511 : Chain :=
  ⟨⟨23971942162, 38654705664⟩, 32, [], 32⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23971942162 38654705664 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 162686 (mod 262144): B = 23989047058 (mod 38654705664), clock 32, endpoint 721297568 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨23989047058, 38654705664⟩, 32, [], 32⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23989047058 38654705664 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 162917 (mod 262144): B = 24023109394 (mod 38654705664), clock 32, endpoint 240773915 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨24023109394, 38654705664⟩, 32, [], 32⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24023109394 38654705664 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 163278 (mod 262144): B = 24076341010 (mod 38654705664), clock 32, endpoint 26811938 + 43046721 z. -/
def route514 : Chain :=
  ⟨⟨24076341010, 38654705664⟩, 32, [], 32⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24076341010 38654705664 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 163402 (mod 262144): B = 24094625554 (mod 38654705664), clock 32, endpoint 241490693 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨24094625554, 38654705664⟩, 32, [], 32⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24094625554 38654705664 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 163613 (mod 262144): B = 24125738770 (mod 38654705664), clock 32, endpoint 80600843 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨24125738770, 38654705664⟩, 32, [], 32⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24125738770 38654705664 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 163954 (mod 262144): B = 24176021266 (mod 38654705664), clock 32, endpoint 242306489 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨24176021266, 38654705664⟩, 32, [], 32⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24176021266 38654705664 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 163989 (mod 262144): B = 24181182226 (mod 38654705664), clock 32, endpoint 80786072 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨24181182226, 38654705664⟩, 32, [], 32⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24181182226 38654705664 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 164445 (mod 262144): B = 24248422162 (mod 38654705664), clock 32, endpoint 81010712 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨24248422162, 38654705664⟩, 32, [], 32⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24248422162 38654705664 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 164507 (mod 262144): B = 24257564434 (mod 38654705664), clock 32, endpoint 19693024760 + 31381059609 z. -/
def route520 : Chain :=
  ⟨⟨24257564434, 38654705664⟩, 32, [], 32⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24257564434 38654705664 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 164517 (mod 262144): B = 24259038994 (mod 38654705664), clock 32, endpoint 81046181 + 129140163 z. -/
def route521 : Chain :=
  ⟨⟨24259038994, 38654705664⟩, 32, [], 32⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24259038994 38654705664 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 165051 (mod 262144): B = 24337780498 (mod 38654705664), clock 32, endpoint 6586048865 + 10460353203 z. -/
def route522 : Chain :=
  ⟨⟨24337780498, 38654705664⟩, 32, [], 32⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24337780498 38654705664 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 165259 (mod 262144): B = 24368451346 (mod 38654705664), clock 32, endpoint 2198116235 + 3486784401 z. -/
def route523 : Chain :=
  ⟨⟨24368451346, 38654705664⟩, 32, [], 32⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24368451346 38654705664 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 165573 (mod 262144): B = 24414752530 (mod 38654705664), clock 32, endpoint 81566399 + 129140163 z. -/
def route524 : Chain :=
  ⟨⟨24414752530, 38654705664⟩, 32, [], 32⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24414752530 38654705664 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 165655 (mod 262144): B = 24426843922 (mod 38654705664), clock 32, endpoint 734461148 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨24426843922, 38654705664⟩, 32, [], 32⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24426843922 38654705664 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 165850 (mod 262144): B = 24455597842 (mod 38654705664), clock 32, endpoint 6617931437 + 10460353203 z. -/
def route526 : Chain :=
  ⟨⟨24455597842, 38654705664⟩, 32, [], 32⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24455597842 38654705664 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 166915 (mod 262144): B = 24612638482 (mod 38654705664), clock 32, endpoint 2220142736 + 3486784401 z. -/
def route527 : Chain :=
  ⟨⟨24612638482, 38654705664⟩, 32, [], 32⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24612638482 38654705664 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 167342 (mod 262144): B = 24675602194 (mod 38654705664), clock 32, endpoint 27479288 + 43046721 z. -/
def route528 : Chain :=
  ⟨⟨24675602194, 38654705664⟩, 32, [], 32⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24675602194 38654705664 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 167495 (mod 262144): B = 24698162962 (mod 38654705664), clock 32, endpoint 82513235 + 129140163 z. -/
def route529 : Chain :=
  ⟨⟨24698162962, 38654705664⟩, 32, [], 32⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24698162962 38654705664 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 167514 (mod 262144): B = 24700964626 (mod 38654705664), clock 32, endpoint 82522595 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨24700964626, 38654705664⟩, 32, [], 32⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24700964626 38654705664 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 167613 (mod 262144): B = 24715562770 (mod 38654705664), clock 32, endpoint 82571366 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨24715562770, 38654705664⟩, 32, [], 32⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24715562770 38654705664 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 169051 (mod 262144): B = 24927604498 (mod 38654705664), clock 32, endpoint 2248553729 + 3486784401 z. -/
def route532 : Chain :=
  ⟨⟨24927604498, 38654705664⟩, 32, [], 32⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24927604498 38654705664 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 170173 (mod 262144): B = 25093050130 (mod 38654705664), clock 32, endpoint 83832500 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨25093050130, 38654705664⟩, 32, [], 32⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25093050130 38654705664 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 171005 (mod 262144): B = 25215733522 (mod 38654705664), clock 32, endpoint 84242369 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨25215733522, 38654705664⟩, 32, [], 32⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25215733522 38654705664 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 171518 (mod 262144): B = 25291378450 (mod 38654705664), clock 32, endpoint 84495089 + 129140163 z. -/
def route535 : Chain :=
  ⟨⟨25291378450, 38654705664⟩, 32, [], 32⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25291378450 38654705664 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 171862 (mod 262144): B = 25342103314 (mod 38654705664), clock 32, endpoint 28221518 + 43046721 z. -/
def route536 : Chain :=
  ⟨⟨25342103314, 38654705664⟩, 32, [], 32⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25342103314 38654705664 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 172603 (mod 262144): B = 25451368210 (mod 38654705664), clock 32, endpoint 2295798977 + 3486784401 z. -/
def route537 : Chain :=
  ⟨⟨25451368210, 38654705664⟩, 32, [], 32⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25451368210 38654705664 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 172718 (mod 262144): B = 25468325650 (mod 38654705664), clock 32, endpoint 85086245 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨25468325650, 38654705664⟩, 32, [], 32⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25468325650 38654705664 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 172869 (mod 262144): B = 25490591506 (mod 38654705664), clock 32, endpoint 255481895 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨25490591506, 38654705664⟩, 32, [], 32⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25490591506 38654705664 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 172999 (mod 262144): B = 25509760786 (mod 38654705664), clock 32, endpoint 85224674 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨25509760786, 38654705664⟩, 32, [], 32⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25509760786 38654705664 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 173498 (mod 262144): B = 25583341330 (mod 38654705664), clock 32, endpoint 769234466 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨25583341330, 38654705664⟩, 32, [], 32⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25583341330 38654705664 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 173550 (mod 262144): B = 25591009042 (mod 38654705664), clock 32, endpoint 85496114 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨25591009042, 38654705664⟩, 32, [], 32⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25591009042 38654705664 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 174002 (mod 262144): B = 25657659154 (mod 38654705664), clock 32, endpoint 85718783 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨25657659154, 38654705664⟩, 32, [], 32⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25657659154 38654705664 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 174053 (mod 262144): B = 25665179410 (mod 38654705664), clock 32, endpoint 257231720 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨25665179410, 38654705664⟩, 32, [], 32⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25665179410 38654705664 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 174126 (mod 262144): B = 25675943698 (mod 38654705664), clock 32, endpoint 28593290 + 43046721 z. -/
def route545 : Chain :=
  ⟨⟨25675943698, 38654705664⟩, 32, [], 32⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25675943698 38654705664 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 175607 (mod 262144): B = 25894326034 (mod 38654705664), clock 32, endpoint 778585088 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨25894326034, 38654705664⟩, 32, [], 32⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25894326034 38654705664 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 175619 (mod 262144): B = 25896095506 (mod 38654705664), clock 32, endpoint 2335914875 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨25896095506, 38654705664⟩, 32, [], 32⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25896095506 38654705664 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 175658 (mod 262144): B = 25901846290 (mod 38654705664), clock 32, endpoint 86534579 + 129140163 z. -/
def route548 : Chain :=
  ⟨⟨25901846290, 38654705664⟩, 32, [], 32⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25901846290 38654705664 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 175782 (mod 262144): B = 25920130834 (mod 38654705664), clock 32, endpoint 28865222 + 43046721 z. -/
def route549 : Chain :=
  ⟨⟨25920130834, 38654705664⟩, 32, [], 32⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25920130834 38654705664 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 175883 (mod 262144): B = 25935023890 (mod 38654705664), clock 32, endpoint 779808782 + 1162261467 z. -/
def route550 : Chain :=
  ⟨⟨25935023890, 38654705664⟩, 32, [], 32⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25935023890 38654705664 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 175934 (mod 262144): B = 25942544146 (mod 38654705664), clock 32, endpoint 28890182 + 43046721 z. -/
def route551 : Chain :=
  ⟨⟨25942544146, 38654705664⟩, 32, [], 32⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25942544146 38654705664 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 176110 (mod 262144): B = 25968496402 (mod 38654705664), clock 32, endpoint 86757248 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨25968496402, 38654705664⟩, 32, [], 32⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25968496402 38654705664 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 176839 (mod 262144): B = 26075991826 (mod 38654705664), clock 32, endpoint 784047377 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨26075991826, 38654705664⟩, 32, [], 32⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26075991826 38654705664 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 176942 (mod 262144): B = 26091179794 (mod 38654705664), clock 32, endpoint 87167117 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨26091179794, 38654705664⟩, 32, [], 32⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26091179794 38654705664 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 177667 (mod 262144): B = 26198085394 (mod 38654705664), clock 32, endpoint 7089466133 + 10460353203 z. -/
def route555 : Chain :=
  ⟨⟨26198085394, 38654705664⟩, 32, [], 32⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26198085394 38654705664 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 177931 (mod 262144): B = 26237013778 (mod 38654705664), clock 32, endpoint 2366666849 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨26237013778, 38654705664⟩, 32, [], 32⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26237013778 38654705664 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 178103 (mod 262144): B = 26262376210 (mod 38654705664), clock 32, endpoint 789651542 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨26262376210, 38654705664⟩, 32, [], 32⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26262376210 38654705664 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 178310 (mod 262144): B = 26292899602 (mod 38654705664), clock 32, endpoint 87841037 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨26292899602, 38654705664⟩, 32, [], 32⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26292899602 38654705664 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 178330 (mod 262144): B = 26295848722 (mod 38654705664), clock 32, endpoint 263552663 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨26295848722, 38654705664⟩, 32, [], 32⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26295848722 38654705664 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 178373 (mod 262144): B = 26302189330 (mod 38654705664), clock 32, endpoint 263616212 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨26302189330, 38654705664⟩, 32, [], 32⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26302189330 38654705664 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 180110 (mod 262144): B = 26558320402 (mod 38654705664), clock 32, endpoint 88727771 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨26558320402, 38654705664⟩, 32, [], 32⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26558320402 38654705664 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 180309 (mod 262144): B = 26587664146 (mod 38654705664), clock 32, endpoint 266477411 + 387420489 z. -/
def route562 : Chain :=
  ⟨⟨26587664146, 38654705664⟩, 32, [], 32⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26587664146 38654705664 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 182455 (mod 262144): B = 26904104722 (mod 38654705664), clock 32, endpoint 2426840696 + 3486784401 z. -/
def route563 : Chain :=
  ⟨⟨26904104722, 38654705664⟩, 32, [], 32⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26904104722 38654705664 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 182670 (mod 262144): B = 26935807762 (mod 38654705664), clock 32, endpoint 89988905 + 129140163 z. -/
def route564 : Chain :=
  ⟨⟨26935807762, 38654705664⟩, 32, [], 32⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26935807762 38654705664 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 183502 (mod 262144): B = 27058491154 (mod 38654705664), clock 32, endpoint 90398774 + 129140163 z. -/
def route565 : Chain :=
  ⟨⟨27058491154, 38654705664⟩, 32, [], 32⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27058491154 38654705664 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 183517 (mod 262144): B = 27060702994 (mod 38654705664), clock 32, endpoint 90406163 + 129140163 z. -/
def route566 : Chain :=
  ⟨⟨27060702994, 38654705664⟩, 32, [], 32⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27060702994 38654705664 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 183783 (mod 262144): B = 27099926290 (mod 38654705664), clock 32, endpoint 90537203 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨27099926290, 38654705664⟩, 32, [], 32⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27099926290 38654705664 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 183815 (mod 262144): B = 27104644882 (mod 38654705664), clock 32, endpoint 271658900 + 387420489 z. -/
def route568 : Chain :=
  ⟨⟨27104644882, 38654705664⟩, 32, [], 32⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27104644882 38654705664 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 184026 (mod 262144): B = 27135758098 (mod 38654705664), clock 32, endpoint 90656912 + 129140163 z. -/
def route569 : Chain :=
  ⟨⟨27135758098, 38654705664⟩, 32, [], 32⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27135758098 38654705664 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 184155 (mod 262144): B = 27154779922 (mod 38654705664), clock 32, endpoint 2449452440 + 3486784401 z. -/
def route570 : Chain :=
  ⟨⟨27154779922, 38654705664⟩, 32, [], 32⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27154779922 38654705664 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 184291 (mod 262144): B = 27174833938 (mod 38654705664), clock 32, endpoint 272362376 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨27174833938, 38654705664⟩, 32, [], 32⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27174833938 38654705664 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 184421 (mod 262144): B = 27194003218 (mod 38654705664), clock 32, endpoint 90851501 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨27194003218, 38654705664⟩, 32, [], 32⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27194003218 38654705664 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 184454 (mod 262144): B = 27198869266 (mod 38654705664), clock 32, endpoint 10096418 + 14348907 z. -/
def route573 : Chain :=
  ⟨⟨27198869266, 38654705664⟩, 32, [], 32⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27198869266 38654705664 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 184638 (mod 262144): B = 27226001170 (mod 38654705664), clock 32, endpoint 90958403 + 129140163 z. -/
def route574 : Chain :=
  ⟨⟨27226001170, 38654705664⟩, 32, [], 32⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27226001170 38654705664 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 184754 (mod 262144): B = 27243106066 (mod 38654705664), clock 32, endpoint 30338516 + 43046721 z. -/
def route575 : Chain :=
  ⟨⟨27243106066, 38654705664⟩, 32, [], 32⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27243106066 38654705664 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 185271 (mod 262144): B = 27319340818 (mod 38654705664), clock 32, endpoint 273810710 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨27319340818, 38654705664⟩, 32, [], 32⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27319340818 38654705664 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 185285 (mod 262144): B = 27321405202 (mod 38654705664), clock 32, endpoint 273831401 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨27321405202, 38654705664⟩, 32, [], 32⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27321405202 38654705664 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 185670 (mod 262144): B = 27378175762 (mod 38654705664), clock 32, endpoint 30488933 + 43046721 z. -/
def route578 : Chain :=
  ⟨⟨27378175762, 38654705664⟩, 32, [], 32⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27378175762 38654705664 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 185923 (mod 262144): B = 27415482130 (mod 38654705664), clock 32, endpoint 2472968657 + 3486784401 z. -/
def route579 : Chain :=
  ⟨⟨27415482130, 38654705664⟩, 32, [], 32⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27415482130 38654705664 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 185927 (mod 262144): B = 27416071954 (mod 38654705664), clock 32, endpoint 274780208 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨27416071954, 38654705664⟩, 32, [], 32⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27416071954 38654705664 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 186509 (mod 262144): B = 27501891346 (mod 38654705664), clock 32, endpoint 30626705 + 43046721 z. -/
def route581 : Chain :=
  ⟨⟨27501891346, 38654705664⟩, 32, [], 32⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27501891346 38654705664 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 186941 (mod 262144): B = 27565592338 (mod 38654705664), clock 32, endpoint 22378581929 + 31381059609 z. -/
def route582 : Chain :=
  ⟨⟨27565592338, 38654705664⟩, 32, [], 32⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27565592338 38654705664 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 187773 (mod 262144): B = 27688275730 (mod 38654705664), clock 32, endpoint 277508396 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨27688275730, 38654705664⟩, 32, [], 32⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27688275730 38654705664 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 188869 (mod 262144): B = 27849887506 (mod 38654705664), clock 32, endpoint 93042722 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨27849887506, 38654705664⟩, 32, [], 32⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27849887506 38654705664 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 189002 (mod 262144): B = 27869499154 (mod 38654705664), clock 32, endpoint 93108242 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨27869499154, 38654705664⟩, 32, [], 32⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27869499154 38654705664 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 189298 (mod 262144): B = 27913146130 (mod 38654705664), clock 32, endpoint 839286542 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨27913146130, 38654705664⟩, 32, [], 32⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27913146130 38654705664 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 189490 (mod 262144): B = 27941457682 (mod 38654705664), clock 32, endpoint 280045937 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨27941457682, 38654705664⟩, 32, [], 32⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27941457682 38654705664 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 189795 (mod 262144): B = 27986431762 (mod 38654705664), clock 32, endpoint 280496693 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨27986431762, 38654705664⟩, 32, [], 32⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27986431762 38654705664 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 190398 (mod 262144): B = 28075347730 (mod 38654705664), clock 32, endpoint 281387864 + 387420489 z. -/
def route589 : Chain :=
  ⟨⟨28075347730, 38654705664⟩, 32, [], 32⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28075347730 38654705664 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 190770 (mod 262144): B = 28130201362 (mod 38654705664), clock 32, endpoint 281937638 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨28130201362, 38654705664⟩, 32, [], 32⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28130201362 38654705664 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 191351 (mod 262144): B = 28215873298 (mod 38654705664), clock 32, endpoint 22906499672 + 31381059609 z. -/
def route591 : Chain :=
  ⟨⟨28215873298, 38654705664⟩, 32, [], 32⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28215873298 38654705664 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 191469 (mod 262144): B = 28233273106 (mod 38654705664), clock 32, endpoint 282970685 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨28233273106, 38654705664⟩, 32, [], 32⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28233273106 38654705664 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 191767 (mod 262144): B = 28277214994 (mod 38654705664), clock 32, endpoint 850233287 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨28277214994, 38654705664⟩, 32, [], 32⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28277214994 38654705664 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 192069 (mod 262144): B = 28321746706 (mod 38654705664), clock 32, endpoint 283857419 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨28321746706, 38654705664⟩, 32, [], 32⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28321746706 38654705664 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 192446 (mod 262144): B = 28377337618 (mod 38654705664), clock 32, endpoint 31601621 + 43046721 z. -/
def route595 : Chain :=
  ⟨⟨28377337618, 38654705664⟩, 32, [], 32⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28377337618 38654705664 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 192711 (mod 262144): B = 28416413458 (mod 38654705664), clock 32, endpoint 284806226 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨28416413458, 38654705664⟩, 32, [], 32⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28416413458 38654705664 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 193339 (mod 262144): B = 28509015826 (mod 38654705664), clock 32, endpoint 2571609071 + 3486784401 z. -/
def route597 : Chain :=
  ⟨⟨28509015826, 38654705664⟩, 32, [], 32⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28509015826 38654705664 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 194187 (mod 262144): B = 28634058514 (mod 38654705664), clock 32, endpoint 860962781 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨28634058514, 38654705664⟩, 32, [], 32⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28634058514 38654705664 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 194354 (mod 262144): B = 28658683666 (mod 38654705664), clock 32, endpoint 95744801 + 129140163 z. -/
def route599 : Chain :=
  ⟨⟨28658683666, 38654705664⟩, 32, [], 32⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28658683666 38654705664 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 194430 (mod 262144): B = 28669890322 (mod 38654705664), clock 32, endpoint 95782241 + 129140163 z. -/
def route600 : Chain :=
  ⟨⟨28669890322, 38654705664⟩, 32, [], 32⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28669890322 38654705664 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 194531 (mod 262144): B = 28684783378 (mod 38654705664), clock 32, endpoint 862487966 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨28684783378, 38654705664⟩, 32, [], 32⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28684783378 38654705664 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 195237 (mod 262144): B = 28788887314 (mod 38654705664), clock 32, endpoint 288539381 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨28788887314, 38654705664⟩, 32, [], 32⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28788887314 38654705664 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 195429 (mod 262144): B = 28817198866 (mod 38654705664), clock 32, endpoint 96274379 + 129140163 z. -/
def route603 : Chain :=
  ⟨⟨28817198866, 38654705664⟩, 32, [], 32⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28817198866 38654705664 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 195511 (mod 262144): B = 28829290258 (mod 38654705664), clock 32, endpoint 866832968 + 1162261467 z. -/
def route604 : Chain :=
  ⟨⟨28829290258, 38654705664⟩, 32, [], 32⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28829290258 38654705664 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 196101 (mod 262144): B = 28916289298 (mod 38654705664), clock 32, endpoint 7825039526 + 10460353203 z. -/
def route605 : Chain :=
  ⟨⟨28916289298, 38654705664⟩, 32, [], 32⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28916289298 38654705664 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 196394 (mod 262144): B = 28959493906 (mod 38654705664), clock 32, endpoint 96749768 + 129140163 z. -/
def route606 : Chain :=
  ⟨⟨28959493906, 38654705664⟩, 32, [], 32⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28959493906 38654705664 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 196675 (mod 262144): B = 29000929042 (mod 38654705664), clock 32, endpoint 871993766 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨29000929042, 38654705664⟩, 32, [], 32⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29000929042 38654705664 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 196954 (mod 262144): B = 29042069266 (mod 38654705664), clock 32, endpoint 291076922 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨29042069266, 38654705664⟩, 32, [], 32⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29042069266 38654705664 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 197298 (mod 262144): B = 29092794130 (mod 38654705664), clock 32, endpoint 97195106 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨29092794130, 38654705664⟩, 32, [], 32⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29092794130 38654705664 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 197911 (mod 262144): B = 29183184658 (mod 38654705664), clock 32, endpoint 2632421369 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨29183184658, 38654705664⟩, 32, [], 32⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29183184658 38654705664 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 198790 (mod 262144): B = 29312798482 (mod 38654705664), clock 32, endpoint 32643371 + 43046721 z. -/
def route611 : Chain :=
  ⟨⟨29312798482, 38654705664⟩, 32, [], 32⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29312798482 38654705664 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 198874 (mod 262144): B = 29325184786 (mod 38654705664), clock 32, endpoint 881743421 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨29325184786, 38654705664⟩, 32, [], 32⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29325184786 38654705664 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 199006 (mod 262144): B = 29344648978 (mod 38654705664), clock 32, endpoint 32678840 + 43046721 z. -/
def route613 : Chain :=
  ⟨⟨29344648978, 38654705664⟩, 32, [], 32⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29344648978 38654705664 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 199438 (mod 262144): B = 29408349970 (mod 38654705664), clock 32, endpoint 23874588344 + 31381059609 z. -/
def route614 : Chain :=
  ⟨⟨29408349970, 38654705664⟩, 32, [], 32⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29408349970 38654705664 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 200029 (mod 262144): B = 29495496466 (mod 38654705664), clock 32, endpoint 98540480 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨29495496466, 38654705664⟩, 32, [], 32⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29495496466 38654705664 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 200086 (mod 262144): B = 29503901458 (mod 38654705664), clock 32, endpoint 98568560 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨29503901458, 38654705664⟩, 32, [], 32⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29503901458 38654705664 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 200218 (mod 262144): B = 29523365650 (mod 38654705664), clock 32, endpoint 295900760 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨29523365650, 38654705664⟩, 32, [], 32⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29523365650 38654705664 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 200506 (mod 262144): B = 29565832978 (mod 38654705664), clock 32, endpoint 888979178 + 1162261467 z. -/
def route618 : Chain :=
  ⟨⟨29565832978, 38654705664⟩, 32, [], 32⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29565832978 38654705664 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 201210 (mod 262144): B = 29669642002 (mod 38654705664), clock 32, endpoint 892100486 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨29669642002, 38654705664⟩, 32, [], 32⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29669642002 38654705664 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 201719 (mod 262144): B = 29744697106 (mod 38654705664), clock 32, endpoint 894357227 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨29744697106, 38654705664⟩, 32, [], 32⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29744697106 38654705664 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 202197 (mod 262144): B = 29815181074 (mod 38654705664), clock 32, endpoint 298825508 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨29815181074, 38654705664⟩, 32, [], 32⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29815181074 38654705664 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 202359 (mod 262144): B = 29839068946 (mod 38654705664), clock 32, endpoint 2691584336 + 3486784401 z. -/
def route622 : Chain :=
  ⟨⟨29839068946, 38654705664⟩, 32, [], 32⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29839068946 38654705664 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 202807 (mod 262144): B = 29905129234 (mod 38654705664), clock 32, endpoint 899181065 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨29905129234, 38654705664⟩, 32, [], 32⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29905129234 38654705664 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 203355 (mod 262144): B = 29985935122 (mod 38654705664), clock 32, endpoint 24343489406 + 31381059609 z. -/
def route624 : Chain :=
  ⟨⟨29985935122, 38654705664⟩, 32, [], 32⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29985935122 38654705664 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 203719 (mod 262144): B = 30039609106 (mod 38654705664), clock 32, endpoint 301074860 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨30039609106, 38654705664⟩, 32, [], 32⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30039609106 38654705664 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 203834 (mod 262144): B = 30056566546 (mod 38654705664), clock 32, endpoint 903734450 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨30056566546, 38654705664⟩, 32, [], 32⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30056566546 38654705664 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 203963 (mod 262144): B = 30075588370 (mod 38654705664), clock 32, endpoint 904306394 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨30075588370, 38654705664⟩, 32, [], 32⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30075588370 38654705664 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 204195 (mod 262144): B = 30109798162 (mod 38654705664), clock 32, endpoint 301778336 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨30109798162, 38654705664⟩, 32, [], 32⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30109798162 38654705664 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 204805 (mod 262144): B = 30199746322 (mod 38654705664), clock 32, endpoint 908039549 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨30199746322, 38654705664⟩, 32, [], 32⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30199746322 38654705664 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 205111 (mod 262144): B = 30244867858 (mod 38654705664), clock 32, endpoint 909396254 + 1162261467 z. -/
def route630 : Chain :=
  ⟨⟨30244867858, 38654705664⟩, 32, [], 32⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30244867858 38654705664 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 205666 (mod 262144): B = 30326705938 (mod 38654705664), clock 32, endpoint 101317439 + 129140163 z. -/
def route631 : Chain :=
  ⟨⟨30326705938, 38654705664⟩, 32, [], 32⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30326705938 38654705664 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 205837 (mod 262144): B = 30351920914 (mod 38654705664), clock 32, endpoint 101401679 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨30351920914, 38654705664⟩, 32, [], 32⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30351920914 38654705664 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 206230 (mod 262144): B = 30409871122 (mod 38654705664), clock 32, endpoint 304785848 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨30409871122, 38654705664⟩, 32, [], 32⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30409871122 38654705664 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 206450 (mod 262144): B = 30442311442 (mod 38654705664), clock 32, endpoint 2745998840 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨30442311442, 38654705664⟩, 32, [], 32⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30442311442 38654705664 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 206470 (mod 262144): B = 30445260562 (mod 38654705664), clock 32, endpoint 33904505 + 43046721 z. -/
def route635 : Chain :=
  ⟨⟨30445260562, 38654705664⟩, 32, [], 32⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30445260562 38654705664 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 206602 (mod 262144): B = 30464724754 (mod 38654705664), clock 32, endpoint 305335622 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨30464724754, 38654705664⟩, 32, [], 32⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30464724754 38654705664 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 207022 (mod 262144): B = 30526656274 (mod 38654705664), clock 32, endpoint 101985446 + 129140163 z. -/
def route637 : Chain :=
  ⟨⟨30526656274, 38654705664⟩, 32, [], 32⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30526656274 38654705664 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 207109 (mod 262144): B = 30539484946 (mod 38654705664), clock 32, endpoint 918254738 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨30539484946, 38654705664⟩, 32, [], 32⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30539484946 38654705664 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 207130 (mod 262144): B = 30542581522 (mod 38654705664), clock 32, endpoint 306115949 + 387420489 z. -/
def route639 : Chain :=
  ⟨⟨30542581522, 38654705664⟩, 32, [], 32⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30542581522 38654705664 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 207146 (mod 262144): B = 30544940818 (mod 38654705664), clock 32, endpoint 34015511 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨30544940818, 38654705664⟩, 32, [], 32⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30544940818 38654705664 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 207303 (mod 262144): B = 30568091410 (mod 38654705664), clock 32, endpoint 102123875 + 129140163 z. -/
def route641 : Chain :=
  ⟨⟨30568091410, 38654705664⟩, 32, [], 32⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30568091410 38654705664 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 207707 (mod 262144): B = 30627663634 (mod 38654705664), clock 32, endpoint 8288154677 + 10460353203 z. -/
def route642 : Chain :=
  ⟨⟨30627663634, 38654705664⟩, 32, [], 32⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30627663634 38654705664 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 207858 (mod 262144): B = 30649929490 (mod 38654705664), clock 32, endpoint 307191854 + 387420489 z. -/
def route643 : Chain :=
  ⟨⟨30649929490, 38654705664⟩, 32, [], 32⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30649929490 38654705664 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 207863 (mod 262144): B = 30650666770 (mod 38654705664), clock 32, endpoint 2764793189 + 3486784401 z. -/
def route644 : Chain :=
  ⟨⟨30650666770, 38654705664⟩, 32, [], 32⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30650666770 38654705664 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 207922 (mod 262144): B = 30659366674 (mod 38654705664), clock 32, endpoint 921859319 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨30659366674, 38654705664⟩, 32, [], 32⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30659366674 38654705664 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 208229 (mod 262144): B = 30704635666 (mod 38654705664), clock 32, endpoint 307740152 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨30704635666, 38654705664⟩, 32, [], 32⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30704635666 38654705664 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 209035 (mod 262144): B = 30823485202 (mod 38654705664), clock 32, endpoint 2780381990 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨30823485202, 38654705664⟩, 32, [], 32⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30823485202 38654705664 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 209109 (mod 262144): B = 30834396946 (mod 38654705664), clock 32, endpoint 309040697 + 387420489 z. -/
def route648 : Chain :=
  ⟨⟨30834396946, 38654705664⟩, 32, [], 32⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30834396946 38654705664 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 209415 (mod 262144): B = 30879518482 (mod 38654705664), clock 32, endpoint 103164311 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨30879518482, 38654705664⟩, 32, [], 32⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30879518482 38654705664 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 210458 (mod 262144): B = 31033315090 (mod 38654705664), clock 32, endpoint 933103118 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨31033315090, 38654705664⟩, 32, [], 32⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31033315090 38654705664 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 210634 (mod 262144): B = 31059267346 (mod 38654705664), clock 32, endpoint 8404951007 + 10460353203 z. -/
def route651 : Chain :=
  ⟨⟨31059267346, 38654705664⟩, 32, [], 32⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31059267346 38654705664 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 210774 (mod 262144): B = 31079911186 (mod 38654705664), clock 32, endpoint 34611266 + 43046721 z. -/
def route652 : Chain :=
  ⟨⟨31079911186, 38654705664⟩, 32, [], 32⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31079911186 38654705664 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 211207 (mod 262144): B = 31143759634 (mod 38654705664), clock 32, endpoint 312141314 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨31143759634, 38654705664⟩, 32, [], 32⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31143759634 38654705664 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 211774 (mod 262144): B = 31227367186 (mod 38654705664), clock 32, endpoint 104326427 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨31227367186, 38654705664⟩, 32, [], 32⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31227367186 38654705664 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 211882 (mod 262144): B = 31243292434 (mod 38654705664), clock 32, endpoint 313138892 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨31243292434, 38654705664⟩, 32, [], 32⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31243292434 38654705664 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 212298 (mod 262144): B = 31304634130 (mod 38654705664), clock 32, endpoint 104584565 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨31304634130, 38654705664⟩, 32, [], 32⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31304634130 38654705664 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 212437 (mod 262144): B = 31325130514 (mod 38654705664), clock 32, endpoint 941877362 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨31325130514, 38654705664⟩, 32, [], 32⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31325130514 38654705664 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 212526 (mod 262144): B = 31338254098 (mod 38654705664), clock 32, endpoint 104696885 + 129140163 z. -/
def route658 : Chain :=
  ⟨⟨31338254098, 38654705664⟩, 32, [], 32⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31338254098 38654705664 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 212615 (mod 262144): B = 31351377682 (mod 38654705664), clock 32, endpoint 314222186 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨31351377682, 38654705664⟩, 32, [], 32⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31351377682 38654705664 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 213162 (mod 262144): B = 31432036114 (mod 38654705664), clock 32, endpoint 315030593 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨31432036114, 38654705664⟩, 32, [], 32⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31432036114 38654705664 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 213373 (mod 262144): B = 31463149330 (mod 38654705664), clock 32, endpoint 105114143 + 129140163 z. -/
def route661 : Chain :=
  ⟨⟨31463149330, 38654705664⟩, 32, [], 32⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31463149330 38654705664 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 213914 (mod 262144): B = 31542923026 (mod 38654705664), clock 32, endpoint 2845277705 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨31542923026, 38654705664⟩, 32, [], 32⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31542923026 38654705664 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 214258 (mod 262144): B = 31593647890 (mod 38654705664), clock 32, endpoint 105550121 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨31593647890, 38654705664⟩, 32, [], 32⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31593647890 38654705664 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 214970 (mod 262144): B = 31698636562 (mod 38654705664), clock 32, endpoint 317702621 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨31698636562, 38654705664⟩, 32, [], 32⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31698636562 38654705664 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 215141 (mod 262144): B = 31723851538 (mod 38654705664), clock 32, endpoint 317955341 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨31723851538, 38654705664⟩, 32, [], 32⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31723851538 38654705664 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 215166 (mod 262144): B = 31727537938 (mod 38654705664), clock 32, endpoint 105997430 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨31727537938, 38654705664⟩, 32, [], 32⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31727537938 38654705664 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 215386 (mod 262144): B = 31759978258 (mod 38654705664), clock 32, endpoint 954952274 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨31759978258, 38654705664⟩, 32, [], 32⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31759978258 38654705664 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 215893 (mod 262144): B = 31834738450 (mod 38654705664), clock 32, endpoint 2871600437 + 3486784401 z. -/
def route668 : Chain :=
  ⟨⟨31834738450, 38654705664⟩, 32, [], 32⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31834738450 38654705664 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 216302 (mod 262144): B = 31895047954 (mod 38654705664), clock 32, endpoint 106557059 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨31895047954, 38654705664⟩, 32, [], 32⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31895047954 38654705664 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 216579 (mod 262144): B = 31935893266 (mod 38654705664), clock 32, endpoint 960241646 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨31935893266, 38654705664⟩, 32, [], 32⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31935893266 38654705664 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 216746 (mod 262144): B = 31960518418 (mod 38654705664), clock 32, endpoint 106775786 + 129140163 z. -/
def route671 : Chain :=
  ⟨⟨31960518418, 38654705664⟩, 32, [], 32⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31960518418 38654705664 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 217082 (mod 262144): B = 32010063634 (mod 38654705664), clock 32, endpoint 320823929 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨32010063634, 38654705664⟩, 32, [], 32⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32010063634 38654705664 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 218182 (mod 262144): B = 32172265234 (mod 38654705664), clock 32, endpoint 11942579 + 14348907 z. -/
def route673 : Chain :=
  ⟨⟨32172265234, 38654705664⟩, 32, [], 32⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32172265234 38654705664 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 218706 (mod 262144): B = 32249532178 (mod 38654705664), clock 32, endpoint 107741342 + 129140163 z. -/
def route674 : Chain :=
  ⟨⟨32249532178, 38654705664⟩, 32, [], 32⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32249532178 38654705664 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 218725 (mod 262144): B = 32252333842 (mod 38654705664), clock 32, endpoint 107750702 + 129140163 z. -/
def route675 : Chain :=
  ⟨⟨32252333842, 38654705664⟩, 32, [], 32⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32252333842 38654705664 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 218891 (mod 262144): B = 32276811538 (mod 38654705664), clock 32, endpoint 970492304 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨32276811538, 38654705664⟩, 32, [], 32⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32276811538 38654705664 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 219590 (mod 262144): B = 32379883282 (mod 38654705664), clock 32, endpoint 36058943 + 43046721 z. -/
def route677 : Chain :=
  ⟨⟨32379883282, 38654705664⟩, 32, [], 32⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32379883282 38654705664 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 219690 (mod 262144): B = 32394628882 (mod 38654705664), clock 32, endpoint 108226091 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨32394628882, 38654705664⟩, 32, [], 32⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32394628882 38654705664 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 219762 (mod 262144): B = 32405245714 (mod 38654705664), clock 32, endpoint 108261560 + 129140163 z. -/
def route679 : Chain :=
  ⟨⟨32405245714, 38654705664⟩, 32, [], 32⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32405245714 38654705664 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 219927 (mod 262144): B = 32429575954 (mod 38654705664), clock 32, endpoint 325028531 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨32429575954, 38654705664⟩, 32, [], 32⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32429575954 38654705664 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 220195 (mod 262144): B = 32469094162 (mod 38654705664), clock 32, endpoint 108474869 + 129140163 z. -/
def route681 : Chain :=
  ⟨⟨32469094162, 38654705664⟩, 32, [], 32⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32469094162 38654705664 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 220765 (mod 262144): B = 32553144082 (mod 38654705664), clock 32, endpoint 108755669 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨32553144082, 38654705664⟩, 32, [], 32⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32553144082 38654705664 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 221114 (mod 262144): B = 32604606226 (mod 38654705664), clock 32, endpoint 980348366 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨32604606226, 38654705664⟩, 32, [], 32⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32604606226 38654705664 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 224099 (mod 262144): B = 33044762386 (mod 38654705664), clock 32, endpoint 331194296 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨33044762386, 38654705664⟩, 32, [], 32⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33044762386 38654705664 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 225014 (mod 262144): B = 33179684626 (mod 38654705664), clock 32, endpoint 36949619 + 43046721 z. -/
def route685 : Chain :=
  ⟨⟨33179684626, 38654705664⟩, 32, [], 32⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33179684626 38654705664 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 225150 (mod 262144): B = 33199738642 (mod 38654705664), clock 32, endpoint 332747561 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨33199738642, 38654705664⟩, 32, [], 32⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33199738642 38654705664 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 225470 (mod 262144): B = 33246924562 (mod 38654705664), clock 32, endpoint 37024499 + 43046721 z. -/
def route687 : Chain :=
  ⟨⟨33246924562, 38654705664⟩, 32, [], 32⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33246924562 38654705664 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 225735 (mod 262144): B = 33286000402 (mod 38654705664), clock 32, endpoint 333612128 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨33286000402, 38654705664⟩, 32, [], 32⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33286000402 38654705664 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 226071 (mod 262144): B = 33335545618 (mod 38654705664), clock 32, endpoint 1002326096 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨33335545618, 38654705664⟩, 32, [], 32⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33335545618 38654705664 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 226359 (mod 262144): B = 33378012946 (mod 38654705664), clock 32, endpoint 3010808981 + 3486784401 z. -/
def route690 : Chain :=
  ⟨⟨33378012946, 38654705664⟩, 32, [], 32⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33378012946 38654705664 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 227226 (mod 262144): B = 33505857298 (mod 38654705664), clock 32, endpoint 111938555 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨33505857298, 38654705664⟩, 32, [], 32⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33505857298 38654705664 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 227559 (mod 262144): B = 33554960146 (mod 38654705664), clock 32, endpoint 37367534 + 43046721 z. -/
def route692 : Chain :=
  ⟨⟨33554960146, 38654705664⟩, 32, [], 32⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33554960146 38654705664 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 228357 (mod 262144): B = 33672630034 (mod 38654705664), clock 32, endpoint 3037384433 + 3486784401 z. -/
def route693 : Chain :=
  ⟨⟨33672630034, 38654705664⟩, 32, [], 32⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33672630034 38654705664 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 228407 (mod 262144): B = 33680002834 (mod 38654705664), clock 32, endpoint 9114148451 + 10460353203 z. -/
def route694 : Chain :=
  ⟨⟨33680002834, 38654705664⟩, 32, [], 32⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33680002834 38654705664 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 228618 (mod 262144): B = 33711116050 (mod 38654705664), clock 32, endpoint 337872890 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨33711116050, 38654705664⟩, 32, [], 32⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33711116050 38654705664 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 228734 (mod 262144): B = 33728220946 (mod 38654705664), clock 32, endpoint 112681442 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨33728220946, 38654705664⟩, 32, [], 32⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33728220946 38654705664 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 228810 (mod 262144): B = 33739427602 (mod 38654705664), clock 32, endpoint 112718882 + 129140163 z. -/
def route697 : Chain :=
  ⟨⟨33739427602, 38654705664⟩, 32, [], 32⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33739427602 38654705664 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 228862 (mod 262144): B = 33747095314 (mod 38654705664), clock 32, endpoint 37581500 + 43046721 z. -/
def route698 : Chain :=
  ⟨⟨33747095314, 38654705664⟩, 32, [], 32⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33747095314 38654705664 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 229205 (mod 262144): B = 33797672722 (mod 38654705664), clock 32, endpoint 112913471 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨33797672722, 38654705664⟩, 32, [], 32⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33797672722 38654705664 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 229879 (mod 262144): B = 33897058066 (mod 38654705664), clock 32, endpoint 339736511 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨33897058066, 38654705664⟩, 32, [], 32⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33897058066 38654705664 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 230037 (mod 262144): B = 33920356114 (mod 38654705664), clock 32, endpoint 113323340 + 129140163 z. -/
def route701 : Chain :=
  ⟨⟨33920356114, 38654705664⟩, 32, [], 32⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33920356114 38654705664 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 230314 (mod 262144): B = 33961201426 (mod 38654705664), clock 32, endpoint 1021138184 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨33961201426, 38654705664⟩, 32, [], 32⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33961201426 38654705664 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 230374 (mod 262144): B = 33970048786 (mod 38654705664), clock 32, endpoint 12609929 + 14348907 z. -/
def route703 : Chain :=
  ⟨⟨33970048786, 38654705664⟩, 32, [], 32⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33970048786 38654705664 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 230546 (mod 262144): B = 33995411218 (mod 38654705664), clock 32, endpoint 113574089 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨33995411218, 38654705664⟩, 32, [], 32⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33995411218 38654705664 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 230821 (mod 262144): B = 34035961618 (mod 38654705664), clock 32, endpoint 3070158167 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨34035961618, 38654705664⟩, 32, [], 32⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34035961618 38654705664 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 230859 (mod 262144): B = 34041564946 (mod 38654705664), clock 32, endpoint 341184845 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨34041564946, 38654705664⟩, 32, [], 32⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34041564946 38654705664 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 230973 (mod 262144): B = 34058374930 (mod 38654705664), clock 32, endpoint 341353325 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨34058374930, 38654705664⟩, 32, [], 32⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34058374930 38654705664 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 231066 (mod 262144): B = 34072088338 (mod 38654705664), clock 32, endpoint 1024472306 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨34072088338, 38654705664⟩, 32, [], 32⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34072088338 38654705664 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 231230 (mod 262144): B = 34096271122 (mod 38654705664), clock 32, endpoint 113911049 + 129140163 z. -/
def route709 : Chain :=
  ⟨⟨34096271122, 38654705664⟩, 32, [], 32⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34096271122 38654705664 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 231517 (mod 262144): B = 34138590994 (mod 38654705664), clock 32, endpoint 38017478 + 43046721 z. -/
def route710 : Chain :=
  ⟨⟨34138590994, 38654705664⟩, 32, [], 32⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34138590994 38654705664 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 231574 (mod 262144): B = 34146995986 (mod 38654705664), clock 32, endpoint 38026838 + 43046721 z. -/
def route711 : Chain :=
  ⟨⟨34146995986, 38654705664⟩, 32, [], 32⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34146995986 38654705664 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 231611 (mod 262144): B = 34152451858 (mod 38654705664), clock 32, endpoint 27725993759 + 31381059609 z. -/
def route712 : Chain :=
  ⟨⟨34152451858, 38654705664⟩, 32, [], 32⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34152451858 38654705664 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 231813 (mod 262144): B = 34182237970 (mod 38654705664), clock 32, endpoint 1027784261 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨34182237970, 38654705664⟩, 32, [], 32⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34182237970 38654705664 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 232562 (mod 262144): B = 34292682514 (mod 38654705664), clock 32, endpoint 343701695 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨34292682514, 38654705664⟩, 32, [], 32⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34292682514 38654705664 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 232690 (mod 262144): B = 34311556882 (mod 38654705664), clock 32, endpoint 343890866 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨34311556882, 38654705664⟩, 32, [], 32⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34311556882 38654705664 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 233045 (mod 262144): B = 34363903762 (mod 38654705664), clock 32, endpoint 1033246550 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨34363903762, 38654705664⟩, 32, [], 32⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34363903762 38654705664 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 233262 (mod 262144): B = 34395901714 (mod 38654705664), clock 32, endpoint 114912074 + 129140163 z. -/
def route717 : Chain :=
  ⟨⟨34395901714, 38654705664⟩, 32, [], 32⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34395901714 38654705664 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 233347 (mod 262144): B = 34408435474 (mod 38654705664), clock 32, endpoint 344861840 + 387420489 z. -/
def route718 : Chain :=
  ⟨⟨34408435474, 38654705664⟩, 32, [], 32⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34408435474 38654705664 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 234238 (mod 262144): B = 34539818770 (mod 38654705664), clock 32, endpoint 115392881 + 129140163 z. -/
def route719 : Chain :=
  ⟨⟨34539818770, 38654705664⟩, 32, [], 32⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34539818770 38654705664 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 234810 (mod 262144): B = 34624163602 (mod 38654705664), clock 32, endpoint 1041071987 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨34624163602, 38654705664⟩, 32, [], 32⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34624163602 38654705664 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 235005 (mod 262144): B = 34652917522 (mod 38654705664), clock 32, endpoint 9377428988 + 10460353203 z. -/
def route721 : Chain :=
  ⟨⟨34652917522, 38654705664⟩, 32, [], 32⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34652917522 38654705664 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 235383 (mod 262144): B = 34708655890 (mod 38654705664), clock 32, endpoint 347870828 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨34708655890, 38654705664⟩, 32, [], 32⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34708655890 38654705664 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 235518 (mod 262144): B = 34728562450 (mod 38654705664), clock 32, endpoint 1044211034 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨34728562450, 38654705664⟩, 32, [], 32⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34728562450 38654705664 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 235982 (mod 262144): B = 34796982034 (mod 38654705664), clock 32, endpoint 116252030 + 129140163 z. -/
def route724 : Chain :=
  ⟨⟨34796982034, 38654705664⟩, 32, [], 32⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34796982034 38654705664 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 236023 (mod 262144): B = 34803027730 (mod 38654705664), clock 32, endpoint 1046450036 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨34803027730, 38654705664⟩, 32, [], 32⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34803027730 38654705664 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 236253 (mod 262144): B = 34836942610 (mod 38654705664), clock 32, endpoint 349156595 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨34836942610, 38654705664⟩, 32, [], 32⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34836942610 38654705664 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 236550 (mod 262144): B = 34880737042 (mod 38654705664), clock 32, endpoint 38843948 + 43046721 z. -/
def route727 : Chain :=
  ⟨⟨34880737042, 38654705664⟩, 32, [], 32⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34880737042 38654705664 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 236669 (mod 262144): B = 34898284306 (mod 38654705664), clock 32, endpoint 116590466 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨34898284306, 38654705664⟩, 32, [], 32⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34898284306 38654705664 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 236939 (mod 262144): B = 34938097426 (mod 38654705664), clock 32, endpoint 3151533845 + 3486784401 z. -/
def route729 : Chain :=
  ⟨⟨34938097426, 38654705664⟩, 32, [], 32⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34938097426 38654705664 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 237533 (mod 262144): B = 35025686290 (mod 38654705664), clock 32, endpoint 351048296 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨35025686290, 38654705664⟩, 32, [], 32⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35025686290 38654705664 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 238629 (mod 262144): B = 35187298066 (mod 38654705664), clock 32, endpoint 117556022 + 129140163 z. -/
def route731 : Chain :=
  ⟨⟨35187298066, 38654705664⟩, 32, [], 32⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35187298066 38654705664 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 238661 (mod 262144): B = 35192016658 (mod 38654705664), clock 32, endpoint 3174438215 + 3486784401 z. -/
def route732 : Chain :=
  ⟨⟨35192016658, 38654705664⟩, 32, [], 32⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35192016658 38654705664 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 239159 (mod 262144): B = 35265449746 (mod 38654705664), clock 32, endpoint 3181062125 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨35265449746, 38654705664⟩, 32, [], 32⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35265449746 38654705664 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 239474 (mod 262144): B = 35311898386 (mod 38654705664), clock 32, endpoint 353916884 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨35311898386, 38654705664⟩, 32, [], 32⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35311898386 38654705664 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 239822 (mod 262144): B = 35363213074 (mod 38654705664), clock 32, endpoint 118143731 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨35363213074, 38654705664⟩, 32, [], 32⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35363213074 38654705664 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 239934 (mod 262144): B = 35379728146 (mod 38654705664), clock 32, endpoint 354596717 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨35379728146, 38654705664⟩, 32, [], 32⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35379728146 38654705664 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 241117 (mod 262144): B = 35554168594 (mod 38654705664), clock 32, endpoint 118781687 + 129140163 z. -/
def route737 : Chain :=
  ⟨⟨35554168594, 38654705664⟩, 32, [], 32⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35554168594 38654705664 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 241645 (mod 262144): B = 35632025362 (mod 38654705664), clock 32, endpoint 119041796 + 129140163 z. -/
def route738 : Chain :=
  ⟨⟨35632025362, 38654705664⟩, 32, [], 32⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35632025362 38654705664 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 241738 (mod 262144): B = 35645738770 (mod 38654705664), clock 32, endpoint 357262832 + 387420489 z. -/
def route739 : Chain :=
  ⟨⟨35645738770, 38654705664⟩, 32, [], 32⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35645738770 38654705664 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 241943 (mod 262144): B = 35675967250 (mod 38654705664), clock 32, endpoint 357565799 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨35675967250, 38654705664⟩, 32, [], 32⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35675967250 38654705664 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 241982 (mod 262144): B = 35681718034 (mod 38654705664), clock 32, endpoint 39735938 + 43046721 z. -/
def route741 : Chain :=
  ⟨⟨35681718034, 38654705664⟩, 32, [], 32⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35681718034 38654705664 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 242154 (mod 262144): B = 35707080466 (mod 38654705664), clock 32, endpoint 119292545 + 129140163 z. -/
def route742 : Chain :=
  ⟨⟨35707080466, 38654705664⟩, 32, [], 32⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35707080466 38654705664 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 242866 (mod 262144): B = 35812069138 (mod 38654705664), clock 32, endpoint 3230369039 + 3486784401 z. -/
def route743 : Chain :=
  ⟨⟨35812069138, 38654705664⟩, 32, [], 32⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35812069138 38654705664 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 243470 (mod 262144): B = 35901132562 (mod 38654705664), clock 32, endpoint 359822540 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨35901132562, 38654705664⟩, 32, [], 32⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35901132562 38654705664 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 243515 (mod 262144): B = 35907768082 (mod 38654705664), clock 32, endpoint 3239001398 + 3486784401 z. -/
def route745 : Chain :=
  ⟨⟨35907768082, 38654705664⟩, 32, [], 32⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35907768082 38654705664 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 243658 (mod 262144): B = 35928854290 (mod 38654705664), clock 32, endpoint 1080301151 + 1162261467 z. -/
def route746 : Chain :=
  ⟨⟨35928854290, 38654705664⟩, 32, [], 32⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35928854290 38654705664 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 244014 (mod 262144): B = 35981348626 (mod 38654705664), clock 32, endpoint 40069613 + 43046721 z. -/
def route747 : Chain :=
  ⟨⟨35981348626, 38654705664⟩, 32, [], 32⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35981348626 38654705664 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 244038 (mod 262144): B = 35984887570 (mod 38654705664), clock 32, endpoint 40073555 + 43046721 z. -/
def route748 : Chain :=
  ⟨⟨35984887570, 38654705664⟩, 32, [], 32⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35984887570 38654705664 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 244061 (mod 262144): B = 35988279058 (mod 38654705664), clock 32, endpoint 120231992 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨35988279058, 38654705664⟩, 32, [], 32⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35988279058 38654705664 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 244133 (mod 262144): B = 35998895890 (mod 38654705664), clock 32, endpoint 120267461 + 129140163 z. -/
def route750 : Chain :=
  ⟨⟨35998895890, 38654705664⟩, 32, [], 32⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35998895890 38654705664 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 246142 (mod 262144): B = 36295134994 (mod 38654705664), clock 32, endpoint 363771467 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨36295134994, 38654705664⟩, 32, [], 32⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36295134994 38654705664 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 246938 (mod 262144): B = 36412509970 (mod 38654705664), clock 32, endpoint 364947869 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨36412509970, 38654705664⟩, 32, [], 32⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36412509970 38654705664 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 247579 (mod 262144): B = 36507029266 (mod 38654705664), clock 32, endpoint 9879170312 + 10460353203 z. -/
def route753 : Chain :=
  ⟨⟨36507029266, 38654705664⟩, 32, [], 32⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36507029266 38654705664 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 247610 (mod 262144): B = 36511600402 (mod 38654705664), clock 32, endpoint 1097823035 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨36511600402, 38654705664⟩, 32, [], 32⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36511600402 38654705664 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 247973 (mod 262144): B = 36565126930 (mod 38654705664), clock 32, endpoint 1099432460 + 1162261467 z. -/
def route755 : Chain :=
  ⟨⟨36565126930, 38654705664⟩, 32, [], 32⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36565126930 38654705664 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 248387 (mod 262144): B = 36626173714 (mod 38654705664), clock 32, endpoint 1101268001 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨36626173714, 38654705664⟩, 32, [], 32⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36626173714 38654705664 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 248917 (mod 262144): B = 36704325394 (mod 38654705664), clock 32, endpoint 367872617 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨36704325394, 38654705664⟩, 32, [], 32⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36704325394 38654705664 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 250482 (mod 262144): B = 36935094034 (mod 38654705664), clock 32, endpoint 370185518 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨36935094034, 38654705664⟩, 32, [], 32⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36935094034 38654705664 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 250574 (mod 262144): B = 36948659986 (mod 38654705664), clock 32, endpoint 41146832 + 43046721 z. -/
def route759 : Chain :=
  ⟨⟨36948659986, 38654705664⟩, 32, [], 32⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36948659986 38654705664 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 250750 (mod 262144): B = 36974612242 (mod 38654705664), clock 32, endpoint 123527198 + 129140163 z. -/
def route760 : Chain :=
  ⟨⟨36974612242, 38654705664⟩, 32, [], 32⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36974612242 38654705664 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 251031 (mod 262144): B = 37016047378 (mod 38654705664), clock 32, endpoint 123665627 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨37016047378, 38654705664⟩, 32, [], 32⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37016047378 38654705664 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 251163 (mod 262144): B = 37035511570 (mod 38654705664), clock 32, endpoint 30066548861 + 31381059609 z. -/
def route762 : Chain :=
  ⟨⟨37035511570, 38654705664⟩, 32, [], 32⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37035511570 38654705664 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 251717 (mod 262144): B = 37117202194 (mod 38654705664), clock 32, endpoint 1116032141 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨37117202194, 38654705664⟩, 32, [], 32⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37117202194 38654705664 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 251895 (mod 262144): B = 37143449362 (mod 38654705664), clock 32, endpoint 372273779 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨37143449362, 38654705664⟩, 32, [], 32⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37143449362 38654705664 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 252215 (mod 262144): B = 37190635282 (mod 38654705664), clock 32, endpoint 1118240111 + 1162261467 z. -/
def route765 : Chain :=
  ⟨⟨37190635282, 38654705664⟩, 32, [], 32⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37190635282 38654705664 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 252989 (mod 262144): B = 37304766226 (mod 38654705664), clock 32, endpoint 373890593 + 387420489 z. -/
def route766 : Chain :=
  ⟨⟨37304766226, 38654705664⟩, 32, [], 32⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37304766226 38654705664 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 253062 (mod 262144): B = 37315530514 (mod 38654705664), clock 32, endpoint 41555387 + 43046721 z. -/
def route767 : Chain :=
  ⟨⟨37315530514, 38654705664⟩, 32, [], 32⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37315530514 38654705664 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 253181 (mod 262144): B = 37333077778 (mod 38654705664), clock 32, endpoint 124724783 + 129140163 z. -/
def route768 : Chain :=
  ⟨⟨37333077778, 38654705664⟩, 32, [], 32⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37333077778 38654705664 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 253893 (mod 262144): B = 37438066450 (mod 38654705664), clock 32, endpoint 375226607 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨37438066450, 38654705664⟩, 32, [], 32⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37438066450 38654705664 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 254091 (mod 262144): B = 37467262738 (mod 38654705664), clock 32, endpoint 10139019176 + 10460353203 z. -/
def route770 : Chain :=
  ⟨⟨37467262738, 38654705664⟩, 32, [], 32⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37467262738 38654705664 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 254213 (mod 262144): B = 37485252370 (mod 38654705664), clock 32, endpoint 1127098595 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨37485252370, 38654705664⟩, 32, [], 32⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37485252370 38654705664 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 254343 (mod 262144): B = 37504421650 (mod 38654705664), clock 32, endpoint 10149074759 + 10460353203 z. -/
def route772 : Chain :=
  ⟨⟨37504421650, 38654705664⟩, 32, [], 32⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37504421650 38654705664 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 254685 (mod 262144): B = 37554851602 (mod 38654705664), clock 32, endpoint 1129191293 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨37554851602, 38654705664⟩, 32, [], 32⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37554851602 38654705664 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 254949 (mod 262144): B = 37593779986 (mod 38654705664), clock 32, endpoint 376787261 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨37593779986, 38654705664⟩, 32, [], 32⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37593779986 38654705664 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 256558 (mod 262144): B = 37831036690 (mod 38654705664), clock 32, endpoint 126388397 + 129140163 z. -/
def route775 : Chain :=
  ⟨⟨37831036690, 38654705664⟩, 32, [], 32⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37831036690 38654705664 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 257061 (mod 262144): B = 37905207058 (mod 38654705664), clock 32, endpoint 379908569 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨37905207058, 38654705664⟩, 32, [], 32⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37905207058 38654705664 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 257399 (mod 262144): B = 37955047186 (mod 38654705664), clock 32, endpoint 380408096 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨37955047186, 38654705664⟩, 32, [], 32⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37955047186 38654705664 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 257946 (mod 262144): B = 38035705618 (mod 38654705664), clock 32, endpoint 381216503 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨38035705618, 38654705664⟩, 32, [], 32⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38035705618 38654705664 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 258443 (mod 262144): B = 38108991250 (mod 38654705664), clock 32, endpoint 3437559128 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨38108991250, 38654705664⟩, 32, [], 32⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38108991250 38654705664 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 258565 (mod 262144): B = 38126980882 (mod 38654705664), clock 32, endpoint 3439181855 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨38126980882, 38654705664⟩, 32, [], 32⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38126980882 38654705664 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 259454 (mod 262144): B = 38258069266 (mod 38654705664), clock 32, endpoint 383445164 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨38258069266, 38654705664⟩, 32, [], 32⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38258069266 38654705664 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 259925 (mod 262144): B = 38327521042 (mod 38654705664), clock 32, endpoint 384141251 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨38327521042, 38654705664⟩, 32, [], 32⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38327521042 38654705664 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 260170 (mod 262144): B = 38363647762 (mod 38654705664), clock 32, endpoint 1153510004 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨38363647762, 38654705664⟩, 32, [], 32⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38363647762 38654705664 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 260702 (mod 262144): B = 38442094354 (mod 38654705664), clock 32, endpoint 128429858 + 129140163 z. -/
def route784 : Chain :=
  ⟨⟨38442094354, 38654705664⟩, 32, [], 32⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38442094354 38654705664 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 261530 (mod 262144): B = 38564187922 (mod 38654705664), clock 32, endpoint 128837756 + 129140163 z. -/
def route785 : Chain :=
  ⟨⟨38564187922, 38654705664⟩, 32, [], 32⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38564187922 38654705664 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 261562 (mod 262144): B = 38568906514 (mod 38654705664), clock 32, endpoint 3479045033 + 3486784401 z. -/
def route786 : Chain :=
  ⟨⟨38568906514, 38654705664⟩, 32, [], 32⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38568906514 38654705664 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 261642 (mod 262144): B = 38580702994 (mod 38654705664), clock 32, endpoint 386678792 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨38580702994, 38654705664⟩, 32, [], 32⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38580702994 38654705664 :=
  path (face J) hinv route787 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Depth18
