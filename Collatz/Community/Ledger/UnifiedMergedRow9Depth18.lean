import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9) depth 18: 916 merged classes

Row (2,7) is `B = 241426 + 294912 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(through UnifiedMergedRow9Depth17 n-ad8a2e85c0); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 217, 295, 327, 1081, 1364, 1821, 2539, 2669, 3073, 3159, 3501, 3557, 3719, 3801, 4285, 4625, 4965, 5157, 5271, 5277, 5813, 6127, 6340, 6509, 6639, 6663, 6885, 7063, 7225, 7275, 7740, 8043, 8135, 8319, 8471, 8533, 8847, 9527, 9979, 11449, 11604, 12001, 12089, 12093, 12125, 12427, 12484, 12623, 13639, 14091, 14433, 14463, 14684, 14917, 15407, 16977, 17164, 17597, 17781, 17988, 18009, 19076, 19588, 19589, 19612, 19727, 19967, 20075, 21055, 21084, 21437, 21567, 21591, 21593, 21775, 22381, 22516, 22757, 23461, 24020, 24132, 24441, 24495, 24647, 24907, 24961, 25181, 25735, 25828, 26111, 26172, 26567, 26588, 27357, 27677, 27807, 28151, 28356, 28413, 28901, 28996, 29340, 29431, 30151, 30335, 30525, 30603, 30647, 30860, 30863, 30975, 31001, 31388, 32029, 32645, 33015, 33148, 33389, 34821, 35877, 35900, 35975, 36364, 36391, 36973, 37309, 37372, 37476, 37777, 37948, 38308, 38439, 38948, 39455, 39516, 40025, 40271, 40287, 40927, 40931, 42348, 42597, 42781, 43100, 43132, 43531, 43793, 44327, 44359, 44481, 45451, 45583, 46305, 46317, 46583, 46795, 46971, 47001, 47083, 47220, 47439, 47787, 47833, 47844, 47943, 48317, 48391, 48565, 49081, 49749, 49823, 50199, 50411, 50772, 50940, 51229, 51257, 51281, 51293, 51901, 52243, 52461, 52561, 52751, 52876, 53039, 53371, 53707, 53988, 54013, 55372, 55405, 55805, 55967, 56028, 56119, 56276, 56444, 56533, 56545, 56997, 57035, 57213, 57437, 57537, 58255, 58341, 58745, 58757, 58852, 58875, 59363, 59549, 59585, 59707, 60491, 60687, 60831, 61521, 61547, 61847, 61963, 62263, 62679, 62849, 62991, 63319, 63659, 63908, 64345, 64373, 64901, 65283, 65693, 65887, 65988, 66375, 67228, 67260, 67452, 67691, 67967, 68164, 68709, 69085, 69349, 69372, 69612, 69845, 70143, 70241, 70333, 71185, 71204, 71591, 71684, 71803, 72204, 72215, 72289, 72956, 73183, 73663, 73803, 73935, 74183, 74460, 74477, 74681, 74853, 75143, 75652, 75959, 76172, 76549, 77123, 77607, 77631, 77643, 78359, 78639, 78649, 79196, 79453, 80249, 80335, 80647, 81113, 81244, 81387, 81508, 82469, 82769, 83223, 83393, 83487, 84153, 84717, 85597, 85892, 86917, 87093, 87132, 87164, 87381, 87871, 88111, 88279, 88613, 88788, 89052, 89669, 90580, 90695, 90748, 91089, 91100, 91101, 91588, 91660, 91788, 92189, 92559, 92689, 92701, 92860, 93061, 93515, 93521, 93567, 94187, 94548, 94652, 95001, 95556, 95575, 95629, 96084, 96185, 96869, 97133, 97245, 97333, 97535, 98020, 98039, 98497, 98565, 98689, 98941, 99999, 100143, 100153, 100565, 101060, 101228, 101469, 101539, 102109, 102309, 102373, 102799, 103013, 103039, 103207, 103351, 103524, 103541, 103636, 103697, 103716, 104143, 104149, 104373, 104523, 104709, 105503, 105508, 105695, 105879, 106713, 107463, 107487, 108107, 108139, 108933, 109180, 109573, 109685, 110219, 110589, 110969, 111161, 111421, 112061, 112084, 113092, 113159, 113249, 113493, 114443, 114895, 114951, 115071, 115460, 115755, 116497, 116988, 117060, 117439, 117451, 118457, 118564, 118607, 118885, 118919, 119039, 119477, 119637, 120196, 120203, 120333, 120412, 120455, 120543, 120899, 120957, 121339, 121925, 122175, 122391, 122415, 122581, 123387, 123409, 123548, 123595, 123885, 123961, 124124, 124389, 125291, 125367, 125412, 125995, 126108, 126484, 126539, 126593, 126837, 126940, 126993, 127012, 127101, 127391, 127895, 128007, 128011, 128068, 128087, 128345, 128991, 129249, 129389, 129701, 129879, 130009, 130047, 130108, 130873, 131965, 132668, 133063, 133500, 133515, 134225, 134457, 134647, 135364, 135659, 136375, 136455, 136548, 137021, 137167, 137343, 137657, 138411, 138527, 139101, 140259, 140868, 141277, 141615, 141653, 141803, 142804, 142847, 142849, 142935, 144317, 144523, 144797, 145121, 145233, 145611, 146012, 146277, 146443, 146521, 146565, 146916, 147307, 147780, 147797, 148741, 148765, 148895, 149004, 149347, 149436, 149759, 149783, 150027, 150097, 150268, 151265, 151364, 151383, 151503, 151717, 151781, 152699, 152887, 153343, 153451, 153717, 153964, 154447, 154564, 154621, 154695, 155851, 155943, 156229, 156241, 156359, 156543, 156655, 157223, 157732, 157924, 158596, 159005, 159227, 159449, 159711, 159903, 160575, 160807, 160919, 161251, 161369, 161901, 162524, 162725, 163669, 163693, 163705, 164235, 164303, 164692, 164701, 164961, 165859, 166607, 167175, 167300, 167661, 167819, 167951, 168267, 168332, 168385, 168669, 169197, 169279, 169604, 169937, 170667, 170724, 171133, 171287, 171583, 171604, 172165, 172175, 172471, 172703, 172791, 172871, 173941, 174173, 174351, 174375, 174932, 175503, 175868, 176133, 176195, 176637, 176749, 176829, 177153, 177636, 177733, 177881, 178299, 178388, 178621, 178679, 179237, 179577, 179615, 181109, 181220, 181637, 182103, 182251, 182295, 182401, 183199, 183260, 184003, 184249, 185143, 185197, 185799, 186085, 186205, 186251, 187719, 187855, 187905, 188207, 188573, 189063, 189519, 189903, 190081, 190173, 190571, 190852, 191061, 191349, 191375, 191489, 191589, 191677, 191700, 191713, 192017, 192337, 192532, 192831, 193309, 193316, 193468, 193669, 194012, 194059, 194308, 195019, 195095, 195295, 195540, 195975, 196287, 196325, 196689, 196955, 197155, 197305, 197483, 197500, 197519, 197637, 198159, 198525, 198748, 198821, 199164, 199303, 199481, 199505, 199597, 200028, 200125, 200245, 200523, 201124, 201156, 201181, 201263, 202007, 202293, 202759, 203103, 203135, 203612, 203713, 203759, 204140, 204231, 204971, 205591, 206556, 206628, 208453, 208477, 208607, 208645, 208911, 208939, 209595, 209661, 209745, 210468, 210571, 211412, 211493, 212447, 213711, 213981, 214035, 214212, 214369, 215484, 215547, 215619, 215676, 215917, 215941, 215989, 216071, 216191, 216388, 216708, 217180, 217444, 217687, 218367, 218687, 219423, 219556, 219911, 220029, 220879, 220893, 220907, 221007, 221060, 221445, 221535, 222420, 223039, 223417, 224209, 224477, 225495, 225893, 226004, 226137, 226299, 226340, 226421, 226475, 226817, 226913, 226959, 226997, 227311, 227339, 227375, 227677, 228319, 228357, 228604, 228815, 229020, 229077, 229561, 230353, 230361, 230524, 230845, 230999, 231037, 231119, 231183, 231709, 231812, 231941, 232501, 232577, 233035, 233519, 233539, 233745, 233791, 234023, 234827, 234839, 235115, 235141, 235348, 235617, 235783, 236121, 236373, 237348, 237665, 237805, 237967, 238415, 238795, 238915, 239029, 239327, 239351, 239803, 240065, 240260, 240268, 240324, 240331, 240413, 240423, 240932, 240951, 241209, 241403, 241492, 241815, 242239, 242303, 242411, 242717, 242911, 243044, 243253, 243837, 243925, 243927, 243929, 244436, 244459, 244717, 244836, 245023, 245519, 246244, 246412, 246468, 246791, 246815, 247036, 247883, 248045, 248223, 248447, 248508, 248580, 249025, 249433, 250375, 250559, 250711, 250749, 251501, 251577, 252124, 252487, 252939, 253007, 254329, 254333, 254724, 255535, 255761, 255803, 256331, 256703, 256711, 257195, 257387, 257721, 258116, 258319, 258855, 259255, 259364, 259719, 260095, 260441, 260460, 260623, 260748, 260855, 261189, 261343, 261473, 261569, 261679, 261719, 261905 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 33, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 916/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from mali's
largest paid row-9 class `n = 2 (mod 4)`; the 232 further
depth-18 minimal classes n = 70, 822, 1154, 3010, 3298, 3850, 4058, 5526, 7434, 8322, 9782, 10374, 10826, 13250, 13314, 14010, 14998, 15746, 18458, 19042, 19446, 21002, 22146, 22630, 23478, 24634, 24950, 26022, 26682, 26886, 27030, 29410, 29686, 30050, 31030, 32390, 32582, 32906, 34374, 35554, 40090, 40266, 40550, 41782, 42754, 42762, 45926, 47430, 49302, 51866, 51898, 53786, 54278, 55482, 55878, 56282, 56742, 57570, 59254, 61514, 63074, 63418, 63450, 63562, 63714, 64002, 64666, 65414, 66050, 67458, 67642, 68502, 71962, 75782, 76234, 79586, 80002, 81162, 81334, 82486, 82490, 85090, 86598, 86790, 87370, 87738, 89858, 93494, 94538, 96474, 96538, 97026, 98358, 99062, 99590, 100470, 102390, 102474, 104502, 104778, 104962, 106502, 106978, 107266, 110086, 111258, 112482, 113674, 115094, 115722, 118210, 118262, 119770, 122182, 124406, 124442, 125058, 127002, 127546, 127754, 128150, 129410, 129990, 131546, 135098, 135494, 138102, 138114, 138378, 139334, 140162, 140426, 140598, 144950, 146278, 146310, 146650, 146786, 147766, 148418, 148422, 152290, 153846, 154262, 155206, 155834, 156682, 157026, 158006, 159170, 160406, 164214, 164854, 165302, 165850, 166214, 166458, 166690, 167606, 169798, 170202, 170358, 171530, 171910, 173702, 175110, 179074, 181386, 182422, 182690, 186594, 188230, 188566, 188854, 190054, 190902, 192374, 193354, 194106, 195842, 197878, 198518, 199434, 201654, 204438, 206010, 210074, 210882, 213526, 213658, 214390, 214710, 216586, 216838, 219894, 220938, 226402, 227382, 227810, 228486, 228938, 229302, 229318, 229562, 229730, 229814, 229958, 231426, 234882, 236930, 238854, 239946, 241782, 242070, 242434, 244998, 245350, 245602, 247286, 248738, 249862, 251746, 253002, 253158, 254918, 255490, 255498, 257986, 258266, 259354, 261686, 261818 (mod 262144) are largest subclasses
and were excluded. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow9Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 217 (mod 262144): B = 64237330 (mod 77309411328), clock 33, endpoint 321914 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨64237330, 77309411328⟩, 33, [], 33⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64237330 77309411328 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 295 (mod 262144): B = 87240466 (mod 77309411328), clock 33, endpoint 145730 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨87240466, 77309411328⟩, 33, [], 33⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87240466 77309411328 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 327 (mod 262144): B = 96677650 (mod 77309411328), clock 33, endpoint 4360331 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨96677650, 77309411328⟩, 33, [], 33⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96677650 77309411328 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1081 (mod 262144): B = 319041298 (mod 77309411328), clock 33, endpoint 4796435 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨319041298, 77309411328⟩, 33, [], 33⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319041298 77309411328 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1364 (mod 262144): B = 402501394 (mod 77309411328), clock 33, endpoint 2017055 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨402501394, 77309411328⟩, 33, [], 33⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402501394 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1821 (mod 262144): B = 537276178 (mod 77309411328), clock 33, endpoint 24232061 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨537276178, 77309411328⟩, 33, [], 33⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537276178 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2539 (mod 262144): B = 749022994 (mod 77309411328), clock 33, endpoint 3753578 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨749022994, 77309411328⟩, 33, [], 33⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749022994 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2669 (mod 262144): B = 787361554 (mod 77309411328), clock 33, endpoint 1315235 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨787361554, 77309411328⟩, 33, [], 33⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787361554 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3073 (mod 262144): B = 906506002 (mod 77309411328), clock 33, endpoint 122654837 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨906506002, 77309411328⟩, 33, [], 33⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906506002 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3159 (mod 262144): B = 931868434 (mod 77309411328), clock 33, endpoint 1556624 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨931868434, 77309411328⟩, 33, [], 33⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931868434 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3501 (mod 262144): B = 1032728338 (mod 77309411328), clock 33, endpoint 1725104 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨1032728338, 77309411328⟩, 33, [], 33⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032728338 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3557 (mod 262144): B = 1049243410 (mod 77309411328), clock 33, endpoint 5258072 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨1049243410, 77309411328⟩, 33, [], 33⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049243410 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3719 (mod 262144): B = 1097019154 (mod 77309411328), clock 33, endpoint 49477412 + 3486784401 z. -/
def route12 : Chain :=
  ⟨⟨1097019154, 77309411328⟩, 33, [], 33⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1097019154 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3801 (mod 262144): B = 1121201938 (mod 77309411328), clock 33, endpoint 1872893 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨1121201938, 77309411328⟩, 33, [], 33⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121201938 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4285 (mod 262144): B = 1263939346 (mod 77309411328), clock 33, endpoint 57005795 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨1263939346, 77309411328⟩, 33, [], 33⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263939346 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4625 (mod 262144): B = 1364209426 (mod 77309411328), clock 33, endpoint 20509382 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨1364209426, 77309411328⟩, 33, [], 33⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1364209426 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4965 (mod 262144): B = 1464479506 (mod 77309411328), clock 33, endpoint 7338944 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨1464479506, 77309411328⟩, 33, [], 33⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464479506 77309411328 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5157 (mod 262144): B = 1521102610 (mod 77309411328), clock 33, endpoint 2540900 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨1521102610, 77309411328⟩, 33, [], 33⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521102610 77309411328 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5271 (mod 262144): B = 1554722578 (mod 77309411328), clock 33, endpoint 2597060 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨1554722578, 77309411328⟩, 33, [], 33⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1554722578 77309411328 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5277 (mod 262144): B = 1556492050 (mod 77309411328), clock 33, endpoint 23400137 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨1556492050, 77309411328⟩, 33, [], 33⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556492050 77309411328 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5813 (mod 262144): B = 1714564882 (mod 77309411328), clock 33, endpoint 25776587 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨1714564882, 77309411328⟩, 33, [], 33⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714564882 77309411328 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 6127 (mod 262144): B = 1807167250 (mod 77309411328), clock 33, endpoint 27168761 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨1807167250, 77309411328⟩, 33, [], 33⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807167250 77309411328 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6340 (mod 262144): B = 1869983506 (mod 77309411328), clock 33, endpoint 9371045 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨1869983506, 77309411328⟩, 33, [], 33⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869983506 77309411328 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6509 (mod 262144): B = 1919823634 (mod 77309411328), clock 33, endpoint 28862426 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨1919823634, 77309411328⟩, 33, [], 33⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1919823634 77309411328 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6639 (mod 262144): B = 1958162194 (mod 77309411328), clock 33, endpoint 88316408 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨1958162194, 77309411328⟩, 33, [], 33⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958162194 77309411328 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6663 (mod 262144): B = 1965240082 (mod 77309411328), clock 33, endpoint 9848405 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨1965240082, 77309411328⟩, 33, [], 33⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965240082 77309411328 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6885 (mod 262144): B = 2030710546 (mod 77309411328), clock 33, endpoint 274765385 + 10460353203 z. -/
def route26 : Chain :=
  ⟨⟨2030710546, 77309411328⟩, 33, [], 33⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2030710546 77309411328 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7063 (mod 262144): B = 2083204882 (mod 77309411328), clock 33, endpoint 10439561 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨2083204882, 77309411328⟩, 33, [], 33⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083204882 77309411328 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7225 (mod 262144): B = 2130980626 (mod 77309411328), clock 33, endpoint 96110813 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨2130980626, 77309411328⟩, 33, [], 33⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2130980626 77309411328 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7275 (mod 262144): B = 2145726226 (mod 77309411328), clock 33, endpoint 32258621 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨2145726226, 77309411328⟩, 33, [], 33⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2145726226 77309411328 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7740 (mod 262144): B = 2282860306 (mod 77309411328), clock 33, endpoint 3813365 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨2282860306, 77309411328⟩, 33, [], 33⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2282860306 77309411328 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 8043 (mod 262144): B = 2372218642 (mod 77309411328), clock 33, endpoint 11887895 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨2372218642, 77309411328⟩, 33, [], 33⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372218642 77309411328 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 8135 (mod 262144): B = 2399350546 (mod 77309411328), clock 33, endpoint 4007954 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨2399350546, 77309411328⟩, 33, [], 33⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2399350546 77309411328 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8319 (mod 262144): B = 2453614354 (mod 77309411328), clock 33, endpoint 12295793 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨2453614354, 77309411328⟩, 33, [], 33⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2453614354 77309411328 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8471 (mod 262144): B = 2498440978 (mod 77309411328), clock 33, endpoint 12520433 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨2498440978, 77309411328⟩, 33, [], 33⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2498440978 77309411328 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8533 (mod 262144): B = 2516725522 (mod 77309411328), clock 33, endpoint 12612062 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨2516725522, 77309411328⟩, 33, [], 33⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2516725522 77309411328 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8847 (mod 262144): B = 2609327890 (mod 77309411328), clock 33, endpoint 13076120 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨2609327890, 77309411328⟩, 33, [], 33⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2609327890 77309411328 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9527 (mod 262144): B = 2809868050 (mod 77309411328), clock 33, endpoint 14081087 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨2809868050, 77309411328⟩, 33, [], 33⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809868050 77309411328 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 9979 (mod 262144): B = 2943168274 (mod 77309411328), clock 33, endpoint 14749094 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨2943168274, 77309411328⟩, 33, [], 33⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2943168274 77309411328 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 11449 (mod 262144): B = 3376688914 (mod 77309411328), clock 33, endpoint 16921595 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨3376688914, 77309411328⟩, 33, [], 33⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3376688914 77309411328 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 11604 (mod 262144): B = 3422400274 (mod 77309411328), clock 33, endpoint 51452003 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨3422400274, 77309411328⟩, 33, [], 33⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3422400274 77309411328 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 12001 (mod 262144): B = 3539480338 (mod 77309411328), clock 33, endpoint 17737391 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨3539480338, 77309411328⟩, 33, [], 33⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3539480338 77309411328 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 12089 (mod 262144): B = 3565432594 (mod 77309411328), clock 33, endpoint 53602337 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨3565432594, 77309411328⟩, 33, [], 33⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3565432594 77309411328 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 12093 (mod 262144): B = 3566612242 (mod 77309411328), clock 33, endpoint 5957786 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨3566612242, 77309411328⟩, 33, [], 33⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3566612242 77309411328 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 12125 (mod 262144): B = 3576049426 (mod 77309411328), clock 33, endpoint 161285843 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨3576049426, 77309411328⟩, 33, [], 33⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576049426 77309411328 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 12427 (mod 262144): B = 3665112850 (mod 77309411328), clock 33, endpoint 495908264 + 10460353203 z. -/
def route45 : Chain :=
  ⟨⟨3665112850, 77309411328⟩, 33, [], 33⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665112850 77309411328 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 12484 (mod 262144): B = 3681922834 (mod 77309411328), clock 33, endpoint 55353638 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨3681922834, 77309411328⟩, 33, [], 33⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3681922834 77309411328 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 12623 (mod 262144): B = 3722915602 (mod 77309411328), clock 33, endpoint 167909753 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨3722915602, 77309411328⟩, 33, [], 33⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722915602 77309411328 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 13639 (mod 262144): B = 4022546194 (mod 77309411328), clock 33, endpoint 6719393 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨4022546194, 77309411328⟩, 33, [], 33⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4022546194 77309411328 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 14091 (mod 262144): B = 4155846418 (mod 77309411328), clock 33, endpoint 6942062 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨4155846418, 77309411328⟩, 33, [], 33⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4155846418 77309411328 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 14433 (mod 262144): B = 4256706322 (mod 77309411328), clock 33, endpoint 63994871 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨4256706322, 77309411328⟩, 33, [], 33⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256706322 77309411328 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 14463 (mod 262144): B = 4265553682 (mod 77309411328), clock 33, endpoint 64127882 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨4265553682, 77309411328⟩, 33, [], 33⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265553682 77309411328 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 14684 (mod 262144): B = 4330729234 (mod 77309411328), clock 33, endpoint 21702575 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨4330729234, 77309411328⟩, 33, [], 33⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4330729234 77309411328 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 14917 (mod 262144): B = 4399443730 (mod 77309411328), clock 33, endpoint 22046924 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨4399443730, 77309411328⟩, 33, [], 33⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4399443730 77309411328 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 15407 (mod 262144): B = 4543950610 (mod 77309411328), clock 33, endpoint 22771091 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨4543950610, 77309411328⟩, 33, [], 33⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4543950610 77309411328 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 16977 (mod 262144): B = 5006962450 (mod 77309411328), clock 33, endpoint 25091381 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨5006962450, 77309411328⟩, 33, [], 33⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5006962450 77309411328 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 17164 (mod 262144): B = 5062110994 (mod 77309411328), clock 33, endpoint 8455916 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨5062110994, 77309411328⟩, 33, [], 33⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5062110994 77309411328 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 17597 (mod 262144): B = 5189807890 (mod 77309411328), clock 33, endpoint 8669225 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨5189807890, 77309411328⟩, 33, [], 33⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5189807890 77309411328 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 17781 (mod 262144): B = 5244071698 (mod 77309411328), clock 33, endpoint 26279606 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨5244071698, 77309411328⟩, 33, [], 33⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5244071698 77309411328 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 17988 (mod 262144): B = 5305118482 (mod 77309411328), clock 33, endpoint 79756589 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨5305118482, 77309411328⟩, 33, [], 33⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5305118482 77309411328 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 18009 (mod 262144): B = 5311311634 (mod 77309411328), clock 33, endpoint 26616566 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨5311311634, 77309411328⟩, 33, [], 33⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5311311634 77309411328 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 19076 (mod 262144): B = 5625982738 (mod 77309411328), clock 33, endpoint 84580427 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨5625982738, 77309411328⟩, 33, [], 33⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5625982738 77309411328 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 19588 (mod 262144): B = 5776977682 (mod 77309411328), clock 33, endpoint 260551406 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨5776977682, 77309411328⟩, 33, [], 33⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5776977682 77309411328 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 19589 (mod 262144): B = 5777272594 (mod 77309411328), clock 33, endpoint 260564708 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨5777272594, 77309411328⟩, 33, [], 33⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777272594 77309411328 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 19612 (mod 262144): B = 5784055570 (mod 77309411328), clock 33, endpoint 28985627 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨5784055570, 77309411328⟩, 33, [], 33⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5784055570 77309411328 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 19727 (mod 262144): B = 5817970450 (mod 77309411328), clock 33, endpoint 262400249 + 3486784401 z. -/
def route65 : Chain :=
  ⟨⟨5817970450, 77309411328⟩, 33, [], 33⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5817970450 77309411328 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 19967 (mod 262144): B = 5888749330 (mod 77309411328), clock 33, endpoint 88530833 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨5888749330, 77309411328⟩, 33, [], 33⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5888749330 77309411328 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 20075 (mod 262144): B = 5920599826 (mod 77309411328), clock 33, endpoint 89009669 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨5920599826, 77309411328⟩, 33, [], 33⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5920599826 77309411328 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 21055 (mod 262144): B = 6209613586 (mod 77309411328), clock 33, endpoint 93354671 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨6209613586, 77309411328⟩, 33, [], 33⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209613586 77309411328 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 21084 (mod 262144): B = 6218166034 (mod 77309411328), clock 33, endpoint 10387028 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨6218166034, 77309411328⟩, 33, [], 33⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6218166034 77309411328 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 21437 (mod 262144): B = 6322269970 (mod 77309411328), clock 33, endpoint 95048336 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨6322269970, 77309411328⟩, 33, [], 33⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6322269970 77309411328 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 21567 (mod 262144): B = 6360608530 (mod 77309411328), clock 33, endpoint 286874138 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨6360608530, 77309411328⟩, 33, [], 33⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6360608530 77309411328 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 21591 (mod 262144): B = 6367686418 (mod 77309411328), clock 33, endpoint 31910375 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨6367686418, 77309411328⟩, 33, [], 33⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6367686418 77309411328 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 21593 (mod 262144): B = 6368276242 (mod 77309411328), clock 33, endpoint 10637777 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨6368276242, 77309411328⟩, 33, [], 33⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6368276242 77309411328 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 21775 (mod 262144): B = 6421950226 (mod 77309411328), clock 33, endpoint 868922255 + 10460353203 z. -/
def route74 : Chain :=
  ⟨⟨6421950226, 77309411328⟩, 33, [], 33⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6421950226 77309411328 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 22381 (mod 262144): B = 6600666898 (mod 77309411328), clock 33, endpoint 33077909 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨6600666898, 77309411328⟩, 33, [], 33⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6600666898 77309411328 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 22516 (mod 262144): B = 6640480018 (mod 77309411328), clock 33, endpoint 11092475 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨6640480018, 77309411328⟩, 33, [], 33⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6640480018 77309411328 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 22757 (mod 262144): B = 6711553810 (mod 77309411328), clock 33, endpoint 33633596 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨6711553810, 77309411328⟩, 33, [], 33⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6711553810 77309411328 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 23461 (mod 262144): B = 6919171858 (mod 77309411328), clock 33, endpoint 34674032 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨6919171858, 77309411328⟩, 33, [], 33⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6919171858 77309411328 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 24020 (mod 262144): B = 7084027666 (mod 77309411328), clock 33, endpoint 106500521 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨7084027666, 77309411328⟩, 33, [], 33⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7084027666 77309411328 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 24132 (mod 262144): B = 7117057810 (mod 77309411328), clock 33, endpoint 320991275 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨7117057810, 77309411328⟩, 33, [], 33⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7117057810 77309411328 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 24441 (mod 262144): B = 7208185618 (mod 77309411328), clock 33, endpoint 36122366 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨7208185618, 77309411328⟩, 33, [], 33⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7208185618 77309411328 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 24495 (mod 262144): B = 7224110866 (mod 77309411328), clock 33, endpoint 12067391 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨7224110866, 77309411328⟩, 33, [], 33⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7224110866 77309411328 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 24647 (mod 262144): B = 7268937490 (mod 77309411328), clock 33, endpoint 12142271 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨7268937490, 77309411328⟩, 33, [], 33⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7268937490 77309411328 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 24907 (mod 262144): B = 7345614610 (mod 77309411328), clock 33, endpoint 36811064 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨7345614610, 77309411328⟩, 33, [], 33⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7345614610 77309411328 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 24961 (mod 262144): B = 7361539858 (mod 77309411328), clock 33, endpoint 332017823 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨7361539858, 77309411328⟩, 33, [], 33⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7361539858 77309411328 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 25181 (mod 262144): B = 7426420498 (mod 77309411328), clock 33, endpoint 111648017 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨7426420498, 77309411328⟩, 33, [], 33⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7426420498 77309411328 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 25735 (mod 262144): B = 7589801746 (mod 77309411328), clock 33, endpoint 38034758 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨7589801746, 77309411328⟩, 33, [], 33⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7589801746 77309411328 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 25828 (mod 262144): B = 7617228562 (mod 77309411328), clock 33, endpoint 1030649447 + 10460353203 z. -/
def route88 : Chain :=
  ⟨⟨7617228562, 77309411328⟩, 33, [], 33⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7617228562 77309411328 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 26111 (mod 262144): B = 7700688658 (mod 77309411328), clock 33, endpoint 347314007 + 3486784401 z. -/
def route89 : Chain :=
  ⟨⟨7700688658, 77309411328⟩, 33, [], 33⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7700688658 77309411328 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 26172 (mod 262144): B = 7718678290 (mod 77309411328), clock 33, endpoint 38680598 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨7718678290, 77309411328⟩, 33, [], 33⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7718678290 77309411328 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 26567 (mod 262144): B = 7835168530 (mod 77309411328), clock 33, endpoint 39264365 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨7835168530, 77309411328⟩, 33, [], 33⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7835168530 77309411328 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 26588 (mod 262144): B = 7841361682 (mod 77309411328), clock 33, endpoint 13098467 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨7841361682, 77309411328⟩, 33, [], 33⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7841361682 77309411328 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 27357 (mod 262144): B = 8068149010 (mod 77309411328), clock 33, endpoint 40431899 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨8068149010, 77309411328⟩, 33, [], 33⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068149010 77309411328 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 27677 (mod 262144): B = 8162520850 (mod 77309411328), clock 33, endpoint 122714471 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨8162520850, 77309411328⟩, 33, [], 33⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8162520850 77309411328 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 27807 (mod 262144): B = 8200859410 (mod 77309411328), clock 33, endpoint 1109617643 + 10460353203 z. -/
def route95 : Chain :=
  ⟨⟨8200859410, 77309411328⟩, 33, [], 33⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8200859410 77309411328 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 28151 (mod 262144): B = 8302309138 (mod 77309411328), clock 33, endpoint 41605346 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨8302309138, 77309411328⟩, 33, [], 33⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8302309138 77309411328 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 28356 (mod 262144): B = 8362766098 (mod 77309411328), clock 33, endpoint 41908313 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨8362766098, 77309411328⟩, 33, [], 33⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8362766098 77309411328 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 28413 (mod 262144): B = 8379576082 (mod 77309411328), clock 33, endpoint 41992553 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨8379576082, 77309411328⟩, 33, [], 33⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379576082 77309411328 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 28901 (mod 262144): B = 8523493138 (mod 77309411328), clock 33, endpoint 128141291 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨8523493138, 77309411328⟩, 33, [], 33⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8523493138 77309411328 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 28996 (mod 262144): B = 8551509778 (mod 77309411328), clock 33, endpoint 128562491 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨8551509778, 77309411328⟩, 33, [], 33⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8551509778 77309411328 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 29340 (mod 262144): B = 8652959506 (mod 77309411328), clock 33, endpoint 43362560 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨8652959506, 77309411328⟩, 33, [], 33⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8652959506 77309411328 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 29431 (mod 262144): B = 8679796498 (mod 77309411328), clock 33, endpoint 43497047 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨8679796498, 77309411328⟩, 33, [], 33⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8679796498 77309411328 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 30151 (mod 262144): B = 8892133138 (mod 77309411328), clock 33, endpoint 14853710 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨8892133138, 77309411328⟩, 33, [], 33⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8892133138 77309411328 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 30335 (mod 262144): B = 8946396946 (mod 77309411328), clock 33, endpoint 44833061 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨8946396946, 77309411328⟩, 33, [], 33⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8946396946 77309411328 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 30525 (mod 262144): B = 9002430226 (mod 77309411328), clock 33, endpoint 45113861 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨9002430226, 77309411328⟩, 33, [], 33⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9002430226 77309411328 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 30603 (mod 262144): B = 9025433362 (mod 77309411328), clock 33, endpoint 15076379 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨9025433362, 77309411328⟩, 33, [], 33⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9025433362 77309411328 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 30647 (mod 262144): B = 9038409490 (mod 77309411328), clock 33, endpoint 135882488 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨9038409490, 77309411328⟩, 33, [], 33⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9038409490 77309411328 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 30860 (mod 262144): B = 9101225746 (mod 77309411328), clock 33, endpoint 1689221 + 14348907 z. -/
def route108 : Chain :=
  ⟨⟨9101225746, 77309411328⟩, 33, [], 33⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9101225746 77309411328 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 30863 (mod 262144): B = 9102110482 (mod 77309411328), clock 33, endpoint 45613388 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨9102110482, 77309411328⟩, 33, [], 33⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9102110482 77309411328 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 30975 (mod 262144): B = 9135140626 (mod 77309411328), clock 33, endpoint 137336735 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨9135140626, 77309411328⟩, 33, [], 33⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9135140626 77309411328 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 31001 (mod 262144): B = 9142808338 (mod 77309411328), clock 33, endpoint 5090816 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨9142808338, 77309411328⟩, 33, [], 33⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9142808338 77309411328 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 31388 (mod 262144): B = 9256939282 (mod 77309411328), clock 33, endpoint 5154365 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨9256939282, 77309411328⟩, 33, [], 33⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9256939282 77309411328 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 32029 (mod 262144): B = 9445977874 (mod 77309411328), clock 33, endpoint 426029483 + 3486784401 z. -/
def route113 : Chain :=
  ⟨⟨9445977874, 77309411328⟩, 33, [], 33⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9445977874 77309411328 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 32645 (mod 262144): B = 9627643666 (mod 77309411328), clock 33, endpoint 144740972 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨9627643666, 77309411328⟩, 33, [], 33⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9627643666 77309411328 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 33015 (mod 262144): B = 9736761106 (mod 77309411328), clock 33, endpoint 16264604 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨9736761106, 77309411328⟩, 33, [], 33⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9736761106 77309411328 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 33148 (mod 262144): B = 9775984402 (mod 77309411328), clock 33, endpoint 16330124 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨9775984402, 77309411328⟩, 33, [], 33⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9775984402 77309411328 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 33389 (mod 262144): B = 9847058194 (mod 77309411328), clock 33, endpoint 49346543 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨9847058194, 77309411328⟩, 33, [], 33⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9847058194 77309411328 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 34821 (mod 262144): B = 10269372178 (mod 77309411328), clock 33, endpoint 51462884 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨10269372178, 77309411328⟩, 33, [], 33⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10269372178 77309411328 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 35877 (mod 262144): B = 10580799250 (mod 77309411328), clock 33, endpoint 53023538 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨10580799250, 77309411328⟩, 33, [], 33⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10580799250 77309411328 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 35900 (mod 262144): B = 10587582226 (mod 77309411328), clock 33, endpoint 53057531 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨10587582226, 77309411328⟩, 33, [], 33⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10587582226 77309411328 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 35975 (mod 262144): B = 10609700626 (mod 77309411328), clock 33, endpoint 159505112 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨10609700626, 77309411328⟩, 33, [], 33⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10609700626 77309411328 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 36364 (mod 262144): B = 10724421394 (mod 77309411328), clock 33, endpoint 5971475 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨10724421394, 77309411328⟩, 33, [], 33⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10724421394 77309411328 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 36391 (mod 262144): B = 10732384018 (mod 77309411328), clock 33, endpoint 53783174 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨10732384018, 77309411328⟩, 33, [], 33⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10732384018 77309411328 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 36973 (mod 262144): B = 10904022802 (mod 77309411328), clock 33, endpoint 18214436 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨10904022802, 77309411328⟩, 33, [], 33⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10904022802 77309411328 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 37309 (mod 262144): B = 11003113234 (mod 77309411328), clock 33, endpoint 55139879 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨11003113234, 77309411328⟩, 33, [], 33⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11003113234 77309411328 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 37372 (mod 262144): B = 11021692690 (mod 77309411328), clock 33, endpoint 18410996 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨11021692690, 77309411328⟩, 33, [], 33⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11021692690 77309411328 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 37476 (mod 262144): B = 11052363538 (mod 77309411328), clock 33, endpoint 4486321586 + 31381059609 z. -/
def route127 : Chain :=
  ⟨⟨11052363538, 77309411328⟩, 33, [], 33⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11052363538 77309411328 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 37777 (mod 262144): B = 11141132050 (mod 77309411328), clock 33, endpoint 6203504 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨11141132050, 77309411328⟩, 33, [], 33⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11141132050 77309411328 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 37948 (mod 262144): B = 11191562002 (mod 77309411328), clock 33, endpoint 6231584 + 43046721 z. -/
def route129 : Chain :=
  ⟨⟨11191562002, 77309411328⟩, 33, [], 33⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11191562002 77309411328 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 38308 (mod 262144): B = 11297730322 (mod 77309411328), clock 33, endpoint 56616293 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨11297730322, 77309411328⟩, 33, [], 33⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11297730322 77309411328 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 38439 (mod 262144): B = 11336363794 (mod 77309411328), clock 33, endpoint 170429690 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨11336363794, 77309411328⟩, 33, [], 33⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11336363794 77309411328 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 38948 (mod 262144): B = 11486474002 (mod 77309411328), clock 33, endpoint 172686431 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨11486474002, 77309411328⟩, 33, [], 33⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11486474002 77309411328 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 39455 (mod 262144): B = 11635994386 (mod 77309411328), clock 33, endpoint 4723226174 + 31381059609 z. -/
def route133 : Chain :=
  ⟨⟨11635994386, 77309411328⟩, 33, [], 33⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11635994386 77309411328 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 39516 (mod 262144): B = 11653984018 (mod 77309411328), clock 33, endpoint 58401587 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨11653984018, 77309411328⟩, 33, [], 33⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11653984018 77309411328 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 40025 (mod 262144): B = 11804094226 (mod 77309411328), clock 33, endpoint 59153834 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨11804094226, 77309411328⟩, 33, [], 33⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11804094226 77309411328 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 40271 (mod 262144): B = 11876642578 (mod 77309411328), clock 33, endpoint 535656545 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨11876642578, 77309411328⟩, 33, [], 33⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11876642578 77309411328 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 40287 (mod 262144): B = 11881361170 (mod 77309411328), clock 33, endpoint 59541041 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨11881361170, 77309411328⟩, 33, [], 33⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11881361170 77309411328 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 40927 (mod 262144): B = 12070104850 (mod 77309411328), clock 33, endpoint 181460675 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨12070104850, 77309411328⟩, 33, [], 33⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12070104850 77309411328 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 40931 (mod 262144): B = 12071284498 (mod 77309411328), clock 33, endpoint 20164268 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨12071284498, 77309411328⟩, 33, [], 33⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12071284498 77309411328 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 42348 (mod 262144): B = 12489174802 (mod 77309411328), clock 33, endpoint 20862326 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨12489174802, 77309411328⟩, 33, [], 33⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12489174802 77309411328 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 42597 (mod 262144): B = 12562607890 (mod 77309411328), clock 33, endpoint 188864912 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨12562607890, 77309411328⟩, 33, [], 33⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12562607890 77309411328 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 42781 (mod 262144): B = 12616871698 (mod 77309411328), clock 33, endpoint 189680708 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨12616871698, 77309411328⟩, 33, [], 33⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12616871698 77309411328 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 43100 (mod 262144): B = 12710948626 (mod 77309411328), clock 33, endpoint 21232784 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨12710948626, 77309411328⟩, 33, [], 33⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12710948626 77309411328 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 43132 (mod 262144): B = 12720385810 (mod 77309411328), clock 33, endpoint 573710789 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨12720385810, 77309411328⟩, 33, [], 33⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12720385810 77309411328 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 43531 (mod 262144): B = 12838055698 (mod 77309411328), clock 33, endpoint 64335323 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨12838055698, 77309411328⟩, 33, [], 33⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12838055698 77309411328 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 43793 (mod 262144): B = 12915322642 (mod 77309411328), clock 33, endpoint 64722530 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨12915322642, 77309411328⟩, 33, [], 33⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12915322642 77309411328 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 44327 (mod 262144): B = 13072805650 (mod 77309411328), clock 33, endpoint 21837242 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨13072805650, 77309411328⟩, 33, [], 33⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13072805650 77309411328 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 44359 (mod 262144): B = 13082242834 (mod 77309411328), clock 33, endpoint 65559017 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨13082242834, 77309411328⟩, 33, [], 33⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13082242834 77309411328 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 44481 (mod 262144): B = 13118222098 (mod 77309411328), clock 33, endpoint 1774961606 + 10460353203 z. -/
def route149 : Chain :=
  ⟨⟨13118222098, 77309411328⟩, 33, [], 33⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13118222098 77309411328 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 45451 (mod 262144): B = 13404286738 (mod 77309411328), clock 33, endpoint 201518624 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨13404286738, 77309411328⟩, 33, [], 33⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13404286738 77309411328 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 45583 (mod 262144): B = 13443215122 (mod 77309411328), clock 33, endpoint 202103867 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨13443215122, 77309411328⟩, 33, [], 33⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13443215122 77309411328 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 46305 (mod 262144): B = 13656141586 (mod 77309411328), clock 33, endpoint 68434994 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨13656141586, 77309411328⟩, 33, [], 33⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13656141586 77309411328 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 46317 (mod 262144): B = 13659680530 (mod 77309411328), clock 33, endpoint 205358186 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨13659680530, 77309411328⟩, 33, [], 33⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13659680530 77309411328 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 46583 (mod 262144): B = 13738127122 (mod 77309411328), clock 33, endpoint 206537546 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨13738127122, 77309411328⟩, 33, [], 33⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13738127122 77309411328 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 46795 (mod 262144): B = 13800648466 (mod 77309411328), clock 33, endpoint 69159161 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨13800648466, 77309411328⟩, 33, [], 33⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13800648466 77309411328 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 46971 (mod 262144): B = 13852552978 (mod 77309411328), clock 33, endpoint 69419270 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨13852552978, 77309411328⟩, 33, [], 33⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13852552978 77309411328 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 47001 (mod 262144): B = 13861400338 (mod 77309411328), clock 33, endpoint 23154536 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨13861400338, 77309411328⟩, 33, [], 33⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13861400338 77309411328 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 47083 (mod 262144): B = 13885583122 (mod 77309411328), clock 33, endpoint 208754381 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨13885583122, 77309411328⟩, 33, [], 33⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13885583122 77309411328 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 47220 (mod 262144): B = 13925986066 (mod 77309411328), clock 33, endpoint 7754141 + 43046721 z. -/
def route159 : Chain :=
  ⟨⟨13925986066, 77309411328⟩, 33, [], 33⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13925986066 77309411328 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 47439 (mod 262144): B = 13990571794 (mod 77309411328), clock 33, endpoint 630998306 + 3486784401 z. -/
def route160 : Chain :=
  ⟨⟨13990571794, 77309411328⟩, 33, [], 33⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13990571794 77309411328 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 47787 (mod 262144): B = 14093201170 (mod 77309411328), clock 33, endpoint 211875689 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨14093201170, 77309411328⟩, 33, [], 33⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14093201170 77309411328 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 47833 (mod 262144): B = 14106767122 (mod 77309411328), clock 33, endpoint 23564405 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨14106767122, 77309411328⟩, 33, [], 33⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14106767122 77309411328 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 47844 (mod 262144): B = 14110011154 (mod 77309411328), clock 33, endpoint 212128409 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨14110011154, 77309411328⟩, 33, [], 33⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14110011154 77309411328 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 47943 (mod 262144): B = 14139207442 (mod 77309411328), clock 33, endpoint 23618594 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨14139207442, 77309411328⟩, 33, [], 33⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14139207442 77309411328 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 48317 (mod 262144): B = 14249504530 (mod 77309411328), clock 33, endpoint 71408513 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨14249504530, 77309411328⟩, 33, [], 33⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14249504530 77309411328 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 48391 (mod 262144): B = 14271328018 (mod 77309411328), clock 33, endpoint 214553630 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨14271328018, 77309411328⟩, 33, [], 33⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14271328018 77309411328 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 48565 (mod 262144): B = 14322642706 (mod 77309411328), clock 33, endpoint 645975263 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨14322642706, 77309411328⟩, 33, [], 33⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14322642706 77309411328 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 49081 (mod 262144): B = 14474817298 (mod 77309411328), clock 33, endpoint 217612865 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨14474817298, 77309411328⟩, 33, [], 33⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14474817298 77309411328 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 49749 (mod 262144): B = 14671818514 (mod 77309411328), clock 33, endpoint 73524854 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨14671818514, 77309411328⟩, 33, [], 33⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14671818514 77309411328 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 49823 (mod 262144): B = 14693642002 (mod 77309411328), clock 33, endpoint 220902653 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨14693642002, 77309411328⟩, 33, [], 33⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14693642002 77309411328 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 50199 (mod 262144): B = 14804528914 (mod 77309411328), clock 33, endpoint 2003127428 + 10460353203 z. -/
def route171 : Chain :=
  ⟨⟨14804528914, 77309411328⟩, 33, [], 33⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14804528914 77309411328 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 50411 (mod 262144): B = 14867050258 (mod 77309411328), clock 33, endpoint 223509653 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨14867050258, 77309411328⟩, 33, [], 33⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14867050258 77309411328 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 50772 (mod 262144): B = 14973513490 (mod 77309411328), clock 33, endpoint 75036737 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨14973513490, 77309411328⟩, 33, [], 33⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14973513490 77309411328 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 50940 (mod 262144): B = 15023058706 (mod 77309411328), clock 33, endpoint 25095008 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨15023058706, 77309411328⟩, 33, [], 33⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15023058706 77309411328 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 51229 (mod 262144): B = 15108288274 (mod 77309411328), clock 33, endpoint 681409199 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨15108288274, 77309411328⟩, 33, [], 33⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15108288274 77309411328 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 51257 (mod 262144): B = 15116545810 (mod 77309411328), clock 33, endpoint 75753515 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨15116545810, 77309411328⟩, 33, [], 33⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15116545810 77309411328 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 51281 (mod 262144): B = 15123623698 (mod 77309411328), clock 33, endpoint 75788984 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨15123623698, 77309411328⟩, 33, [], 33⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15123623698 77309411328 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 51293 (mod 262144): B = 15127162642 (mod 77309411328), clock 33, endpoint 227420156 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨15127162642, 77309411328⟩, 33, [], 33⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15127162642 77309411328 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 51901 (mod 262144): B = 15306469138 (mod 77309411328), clock 33, endpoint 25568426 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨15306469138, 77309411328⟩, 33, [], 33⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15306469138 77309411328 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 52243 (mod 262144): B = 15407329042 (mod 77309411328), clock 33, endpoint 25736906 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨15407329042, 77309411328⟩, 33, [], 33⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15407329042 77309411328 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 52461 (mod 262144): B = 15471619858 (mod 77309411328), clock 33, endpoint 697796066 + 3486784401 z. -/
def route181 : Chain :=
  ⟨⟨15471619858, 77309411328⟩, 33, [], 33⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15471619858 77309411328 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 52561 (mod 262144): B = 15501111058 (mod 77309411328), clock 33, endpoint 699126167 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨15501111058, 77309411328⟩, 33, [], 33⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15501111058 77309411328 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 52751 (mod 262144): B = 15557144338 (mod 77309411328), clock 33, endpoint 77961485 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨15557144338, 77309411328⟩, 33, [], 33⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15557144338 77309411328 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 52876 (mod 262144): B = 15594008338 (mod 77309411328), clock 33, endpoint 8682914 + 43046721 z. -/
def route184 : Chain :=
  ⟨⟨15594008338, 77309411328⟩, 33, [], 33⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15594008338 77309411328 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 53039 (mod 262144): B = 15642078994 (mod 77309411328), clock 33, endpoint 235161353 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨15642078994, 77309411328⟩, 33, [], 33⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15642078994 77309411328 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 53371 (mod 262144): B = 15739989778 (mod 77309411328), clock 33, endpoint 26292593 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨15739989778, 77309411328⟩, 33, [], 33⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15739989778 77309411328 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 53707 (mod 262144): B = 15839080210 (mod 77309411328), clock 33, endpoint 79374350 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨15839080210, 77309411328⟩, 33, [], 33⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15839080210 77309411328 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 53988 (mod 262144): B = 15921950482 (mod 77309411328), clock 33, endpoint 718106735 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨15921950482, 77309411328⟩, 33, [], 33⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15921950482 77309411328 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 54013 (mod 262144): B = 15929323282 (mod 77309411328), clock 33, endpoint 26608862 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨15929323282, 77309411328⟩, 33, [], 33⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15929323282 77309411328 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 55372 (mod 262144): B = 16330108690 (mod 77309411328), clock 33, endpoint 9092783 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨16330108690, 77309411328⟩, 33, [], 33⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16330108690 77309411328 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 55405 (mod 262144): B = 16339840786 (mod 77309411328), clock 33, endpoint 81883811 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨16339840786, 77309411328⟩, 33, [], 33⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16339840786 77309411328 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 55805 (mod 262144): B = 16457805586 (mod 77309411328), clock 33, endpoint 82474967 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨16457805586, 77309411328⟩, 33, [], 33⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16457805586 77309411328 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 55967 (mod 262144): B = 16505581330 (mod 77309411328), clock 33, endpoint 744429467 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨16505581330, 77309411328⟩, 33, [], 33⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16505581330 77309411328 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 56028 (mod 262144): B = 16523570962 (mod 77309411328), clock 33, endpoint 82804538 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨16523570962, 77309411328⟩, 33, [], 33⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16523570962 77309411328 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 56119 (mod 262144): B = 16550407954 (mod 77309411328), clock 33, endpoint 82939025 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨16550407954, 77309411328⟩, 33, [], 33⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16550407954 77309411328 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 56276 (mod 262144): B = 16596709138 (mod 77309411328), clock 33, endpoint 83171054 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨16596709138, 77309411328⟩, 33, [], 33⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16596709138 77309411328 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 56444 (mod 262144): B = 16646254354 (mod 77309411328), clock 33, endpoint 27806447 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨16646254354, 77309411328⟩, 33, [], 33⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16646254354 77309411328 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 56533 (mod 262144): B = 16672501522 (mod 77309411328), clock 33, endpoint 751957850 + 3486784401 z. -/
def route198 : Chain :=
  ⟨⟨16672501522, 77309411328⟩, 33, [], 33⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16672501522 77309411328 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 56545 (mod 262144): B = 16676040466 (mod 77309411328), clock 33, endpoint 250705820 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨16676040466, 77309411328⟩, 33, [], 33⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16676040466 77309411328 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 56997 (mod 262144): B = 16809340690 (mod 77309411328), clock 33, endpoint 252709841 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨16809340690, 77309411328⟩, 33, [], 33⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16809340690 77309411328 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 57035 (mod 262144): B = 16820547346 (mod 77309411328), clock 33, endpoint 252878321 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨16820547346, 77309411328⟩, 33, [], 33⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16820547346 77309411328 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 57213 (mod 262144): B = 16873041682 (mod 77309411328), clock 33, endpoint 84555839 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨16873041682, 77309411328⟩, 33, [], 33⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16873041682 77309411328 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 57437 (mod 262144): B = 16939101970 (mod 77309411328), clock 33, endpoint 763981976 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨16939101970, 77309411328⟩, 33, [], 33⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16939101970 77309411328 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 57537 (mod 262144): B = 16968593170 (mod 77309411328), clock 33, endpoint 765312077 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨16968593170, 77309411328⟩, 33, [], 33⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16968593170 77309411328 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 58255 (mod 262144): B = 17180339986 (mod 77309411328), clock 33, endpoint 86095802 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨17180339986, 77309411328⟩, 33, [], 33⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17180339986 77309411328 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 58341 (mod 262144): B = 17205702418 (mod 77309411328), clock 33, endpoint 6984054920 + 31381059609 z. -/
def route206 : Chain :=
  ⟨⟨17205702418, 77309411328⟩, 33, [], 33⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17205702418 77309411328 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 58745 (mod 262144): B = 17324846866 (mod 77309411328), clock 33, endpoint 86819969 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨17324846866, 77309411328⟩, 33, [], 33⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17324846866 77309411328 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 58757 (mod 262144): B = 17328385810 (mod 77309411328), clock 33, endpoint 260513111 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨17328385810, 77309411328⟩, 33, [], 33⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17328385810 77309411328 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 58852 (mod 262144): B = 17356402450 (mod 77309411328), clock 33, endpoint 260934311 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨17356402450, 77309411328⟩, 33, [], 33⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17356402450 77309411328 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 58875 (mod 262144): B = 17363185426 (mod 77309411328), clock 33, endpoint 29004032 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨17363185426, 77309411328⟩, 33, [], 33⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17363185426 77309411328 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 59363 (mod 262144): B = 17507102482 (mod 77309411328), clock 33, endpoint 87733307 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨17507102482, 77309411328⟩, 33, [], 33⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17507102482 77309411328 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 59549 (mod 262144): B = 17561956114 (mod 77309411328), clock 33, endpoint 88008194 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨17561956114, 77309411328⟩, 33, [], 33⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17561956114 77309411328 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 59585 (mod 262144): B = 17572572946 (mod 77309411328), clock 33, endpoint 2377657739 + 10460353203 z. -/
def route213 : Chain :=
  ⟨⟨17572572946, 77309411328⟩, 33, [], 33⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17572572946 77309411328 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 59707 (mod 262144): B = 17608552210 (mod 77309411328), clock 33, endpoint 29413901 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨17608552210, 77309411328⟩, 33, [], 33⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17608552210 77309411328 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 60491 (mod 262144): B = 17839763218 (mod 77309411328), clock 33, endpoint 804603314 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨17839763218, 77309411328⟩, 33, [], 33⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17839763218 77309411328 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 60687 (mod 262144): B = 17897565970 (mod 77309411328), clock 33, endpoint 269070104 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨17897565970, 77309411328⟩, 33, [], 33⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17897565970 77309411328 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 60831 (mod 262144): B = 17940033298 (mod 77309411328), clock 33, endpoint 269708555 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨17940033298, 77309411328⟩, 33, [], 33⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17940033298 77309411328 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 61521 (mod 262144): B = 18143522578 (mod 77309411328), clock 33, endpoint 272767790 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨18143522578, 77309411328⟩, 33, [], 33⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18143522578 77309411328 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 61547 (mod 262144): B = 18151190290 (mod 77309411328), clock 33, endpoint 90961022 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨18151190290, 77309411328⟩, 33, [], 33⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18151190290 77309411328 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 61847 (mod 262144): B = 18239663890 (mod 77309411328), clock 33, endpoint 7403755529 + 31381059609 z. -/
def route220 : Chain :=
  ⟨⟨18239663890, 77309411328⟩, 33, [], 33⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18239663890 77309411328 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 61963 (mod 262144): B = 18273873682 (mod 77309411328), clock 33, endpoint 274727477 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨18273873682, 77309411328⟩, 33, [], 33⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18273873682 77309411328 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 62263 (mod 262144): B = 18362347282 (mod 77309411328), clock 33, endpoint 276057578 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨18362347282, 77309411328⟩, 33, [], 33⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18362347282 77309411328 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 62679 (mod 262144): B = 18485030674 (mod 77309411328), clock 33, endpoint 92633996 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨18485030674, 77309411328⟩, 33, [], 33⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18485030674 77309411328 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 62849 (mod 262144): B = 18535165714 (mod 77309411328), clock 33, endpoint 2507901392 + 10460353203 z. -/
def route224 : Chain :=
  ⟨⟨18535165714, 77309411328⟩, 33, [], 33⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18535165714 77309411328 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 62991 (mod 262144): B = 18577043218 (mod 77309411328), clock 33, endpoint 279285293 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨18577043218, 77309411328⟩, 33, [], 33⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18577043218 77309411328 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 63319 (mod 262144): B = 18673774354 (mod 77309411328), clock 33, endpoint 280739540 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨18673774354, 77309411328⟩, 33, [], 33⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18673774354 77309411328 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 63659 (mod 262144): B = 18774044434 (mod 77309411328), clock 33, endpoint 94082330 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨18774044434, 77309411328⟩, 33, [], 33⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18774044434 77309411328 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 63908 (mod 262144): B = 18847477522 (mod 77309411328), clock 33, endpoint 31483442 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨18847477522, 77309411328⟩, 33, [], 33⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18847477522 77309411328 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 64345 (mod 262144): B = 18976354066 (mod 77309411328), clock 33, endpoint 31698722 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨18976354066, 77309411328⟩, 33, [], 33⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18976354066 77309411328 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 64373 (mod 262144): B = 18984611602 (mod 77309411328), clock 33, endpoint 856237898 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨18984611602, 77309411328⟩, 33, [], 33⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18984611602 77309411328 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 64901 (mod 262144): B = 19140325138 (mod 77309411328), clock 33, endpoint 863260841 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨19140325138, 77309411328⟩, 33, [], 33⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19140325138 77309411328 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 65283 (mod 262144): B = 19252981522 (mod 77309411328), clock 33, endpoint 32160809 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨19252981522, 77309411328⟩, 33, [], 33⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19252981522 77309411328 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 65693 (mod 262144): B = 19373895442 (mod 77309411328), clock 33, endpoint 291265085 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨19373895442, 77309411328⟩, 33, [], 33⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19373895442 77309411328 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 65887 (mod 262144): B = 19431108370 (mod 77309411328), clock 33, endpoint 32458358 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨19431108370, 77309411328⟩, 33, [], 33⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19431108370 77309411328 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 65988 (mod 262144): B = 19460894482 (mod 77309411328), clock 33, endpoint 292573019 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨19460894482, 77309411328⟩, 33, [], 33⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19460894482 77309411328 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 66375 (mod 262144): B = 19575025426 (mod 77309411328), clock 33, endpoint 98096285 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨19575025426, 77309411328⟩, 33, [], 33⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19575025426 77309411328 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 67228 (mod 262144): B = 19826585362 (mod 77309411328), clock 33, endpoint 33118976 + 129140163 z. -/
def route237 : Chain :=
  ⟨⟨19826585362, 77309411328⟩, 33, [], 33⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19826585362 77309411328 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 67260 (mod 262144): B = 19836022546 (mod 77309411328), clock 33, endpoint 99404219 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨19836022546, 77309411328⟩, 33, [], 33⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19836022546 77309411328 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 67452 (mod 262144): B = 19892645650 (mod 77309411328), clock 33, endpoint 33229325 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨19892645650, 77309411328⟩, 33, [], 33⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19892645650 77309411328 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 67691 (mod 262144): B = 19963129618 (mod 77309411328), clock 33, endpoint 300123569 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨19963129618, 77309411328⟩, 33, [], 33⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19963129618 77309411328 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 67967 (mod 262144): B = 20044525330 (mod 77309411328), clock 33, endpoint 301347263 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨20044525330, 77309411328⟩, 33, [], 33⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20044525330 77309411328 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 68164 (mod 262144): B = 20102622994 (mod 77309411328), clock 33, endpoint 100740233 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨20102622994, 77309411328⟩, 33, [], 33⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20102622994 77309411328 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 68709 (mod 262144): B = 20263350034 (mod 77309411328), clock 33, endpoint 304637051 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨20263350034, 77309411328⟩, 33, [], 33⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20263350034 77309411328 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 69085 (mod 262144): B = 20374236946 (mod 77309411328), clock 33, endpoint 2756737010 + 10460353203 z. -/
def route244 : Chain :=
  ⟨⟨20374236946, 77309411328⟩, 33, [], 33⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20374236946 77309411328 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 69349 (mod 262144): B = 20452093714 (mod 77309411328), clock 33, endpoint 922423808 + 3486784401 z. -/
def route245 : Chain :=
  ⟨⟨20452093714, 77309411328⟩, 33, [], 33⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20452093714 77309411328 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 69372 (mod 262144): B = 20458876690 (mod 77309411328), clock 33, endpoint 102525527 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨20458876690, 77309411328⟩, 33, [], 33⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20458876690 77309411328 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 69612 (mod 262144): B = 20529655570 (mod 77309411328), clock 33, endpoint 11431136 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨20529655570, 77309411328⟩, 33, [], 33⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20529655570 77309411328 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 69845 (mod 262144): B = 20598370066 (mod 77309411328), clock 33, endpoint 34408190 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨20598370066, 77309411328⟩, 33, [], 33⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20598370066 77309411328 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 70143 (mod 262144): B = 20686253842 (mod 77309411328), clock 33, endpoint 103664981 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨20686253842, 77309411328⟩, 33, [], 33⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20686253842 77309411328 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 70241 (mod 262144): B = 20715155218 (mod 77309411328), clock 33, endpoint 311429441 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨20715155218, 77309411328⟩, 33, [], 33⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20715155218 77309411328 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 70333 (mod 262144): B = 20742287122 (mod 77309411328), clock 33, endpoint 103945781 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨20742287122, 77309411328⟩, 33, [], 33⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20742287122 77309411328 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 71185 (mod 262144): B = 20993552146 (mod 77309411328), clock 33, endpoint 105204944 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨20993552146, 77309411328⟩, 33, [], 33⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20993552146 77309411328 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 71204 (mod 262144): B = 20999155474 (mod 77309411328), clock 33, endpoint 105233024 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨20999155474, 77309411328⟩, 33, [], 33⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20999155474 77309411328 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 71591 (mod 262144): B = 21113286418 (mod 77309411328), clock 33, endpoint 11756108 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨21113286418, 77309411328⟩, 33, [], 33⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21113286418 77309411328 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 71684 (mod 262144): B = 21140713234 (mod 77309411328), clock 33, endpoint 317827235 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨21140713234, 77309411328⟩, 33, [], 33⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21140713234 77309411328 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 71803 (mod 262144): B = 21175807762 (mod 77309411328), clock 33, endpoint 106118282 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨21175807762, 77309411328⟩, 33, [], 33⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21175807762 77309411328 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 72204 (mod 262144): B = 21294067474 (mod 77309411328), clock 33, endpoint 35570306 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨21294067474, 77309411328⟩, 33, [], 33⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21294067474 77309411328 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 72215 (mod 262144): B = 21297311506 (mod 77309411328), clock 33, endpoint 320181518 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨21297311506, 77309411328⟩, 33, [], 33⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21297311506 77309411328 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 72289 (mod 262144): B = 21319134994 (mod 77309411328), clock 33, endpoint 961528826 + 3486784401 z. -/
def route259 : Chain :=
  ⟨⟨21319134994, 77309411328⟩, 33, [], 33⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21319134994 77309411328 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 72956 (mod 262144): B = 21515841298 (mod 77309411328), clock 33, endpoint 35940764 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨21515841298, 77309411328⟩, 33, [], 33⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21515841298 77309411328 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 73183 (mod 262144): B = 21582786322 (mod 77309411328), clock 33, endpoint 108157772 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨21582786322, 77309411328⟩, 33, [], 33⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21582786322 77309411328 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 73663 (mod 262144): B = 21724344082 (mod 77309411328), clock 33, endpoint 326601479 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨21724344082, 77309411328⟩, 33, [], 33⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21724344082 77309411328 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 73803 (mod 262144): B = 21765631762 (mod 77309411328), clock 33, endpoint 36358022 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨21765631762, 77309411328⟩, 33, [], 33⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21765631762 77309411328 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 73935 (mod 262144): B = 21804560146 (mod 77309411328), clock 33, endpoint 983422316 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨21804560146, 77309411328⟩, 33, [], 33⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21804560146 77309411328 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 74183 (mod 262144): B = 21877698322 (mod 77309411328), clock 33, endpoint 36545222 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨21877698322, 77309411328⟩, 33, [], 33⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21877698322 77309411328 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 74460 (mod 262144): B = 21959388946 (mod 77309411328), clock 33, endpoint 330135122 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨21959388946, 77309411328⟩, 33, [], 33⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21959388946 77309411328 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 74477 (mod 262144): B = 21964402450 (mod 77309411328), clock 33, endpoint 110070164 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨21964402450, 77309411328⟩, 33, [], 33⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21964402450 77309411328 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 74681 (mod 262144): B = 22024564498 (mod 77309411328), clock 33, endpoint 331114961 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨22024564498, 77309411328⟩, 33, [], 33⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22024564498 77309411328 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 74853 (mod 262144): B = 22075289362 (mod 77309411328), clock 33, endpoint 995632661 + 3486784401 z. -/
def route269 : Chain :=
  ⟨⟨22075289362, 77309411328⟩, 33, [], 33⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22075289362 77309411328 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 75143 (mod 262144): B = 22160813842 (mod 77309411328), clock 33, endpoint 111054440 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨22160813842, 77309411328⟩, 33, [], 33⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22160813842 77309411328 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 75652 (mod 262144): B = 22310924050 (mod 77309411328), clock 33, endpoint 111806687 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨22310924050, 77309411328⟩, 33, [], 33⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22310924050 77309411328 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 75959 (mod 262144): B = 22401462034 (mod 77309411328), clock 33, endpoint 336781199 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨22401462034, 77309411328⟩, 33, [], 33⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22401462034 77309411328 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 76172 (mod 262144): B = 22464278290 (mod 77309411328), clock 33, endpoint 12508355 + 43046721 z. -/
def route273 : Chain :=
  ⟨⟨22464278290, 77309411328⟩, 33, [], 33⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22464278290 77309411328 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 76549 (mod 262144): B = 22575460114 (mod 77309411328), clock 33, endpoint 3054573605 + 10460353203 z. -/
def route274 : Chain :=
  ⟨⟨22575460114, 77309411328⟩, 33, [], 33⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22575460114 77309411328 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 77123 (mod 262144): B = 22744739602 (mod 77309411328), clock 33, endpoint 37993556 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨22744739602, 77309411328⟩, 33, [], 33⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22744739602 77309411328 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 77607 (mod 262144): B = 22887477010 (mod 77309411328), clock 33, endpoint 114695966 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨22887477010, 77309411328⟩, 33, [], 33⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22887477010 77309411328 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 77631 (mod 262144): B = 22894554898 (mod 77309411328), clock 33, endpoint 114731435 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨22894554898, 77309411328⟩, 33, [], 33⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22894554898 77309411328 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 77643 (mod 262144): B = 22898093842 (mod 77309411328), clock 33, endpoint 344247509 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨22898093842, 77309411328⟩, 33, [], 33⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22898093842 77309411328 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 78359 (mod 262144): B = 23109250834 (mod 77309411328), clock 33, endpoint 1042266062 + 3486784401 z. -/
def route279 : Chain :=
  ⟨⟨23109250834, 77309411328⟩, 33, [], 33⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23109250834 77309411328 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 78639 (mod 262144): B = 23191826194 (mod 77309411328), clock 33, endpoint 348663449 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨23191826194, 77309411328⟩, 33, [], 33⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23191826194 77309411328 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 78649 (mod 262144): B = 23194775314 (mod 77309411328), clock 33, endpoint 116235929 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨23194775314, 77309411328⟩, 33, [], 33⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23194775314 77309411328 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 79196 (mod 262144): B = 23356092178 (mod 77309411328), clock 33, endpoint 117044336 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨23356092178, 77309411328⟩, 33, [], 33⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23356092178 77309411328 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 79453 (mod 262144): B = 23431884562 (mod 77309411328), clock 33, endpoint 117424154 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨23431884562, 77309411328⟩, 33, [], 33⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23431884562 77309411328 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 80249 (mod 262144): B = 23666634514 (mod 77309411328), clock 33, endpoint 39533519 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨23666634514, 77309411328⟩, 33, [], 33⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23666634514 77309411328 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 80335 (mod 262144): B = 23691996946 (mod 77309411328), clock 33, endpoint 1068548888 + 3486784401 z. -/
def route285 : Chain :=
  ⟨⟨23691996946, 77309411328⟩, 33, [], 33⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23691996946 77309411328 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 80647 (mod 262144): B = 23784009490 (mod 77309411328), clock 33, endpoint 119188757 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨23784009490, 77309411328⟩, 33, [], 33⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23784009490 77309411328 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 81113 (mod 262144): B = 23921438482 (mod 77309411328), clock 33, endpoint 119877455 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨23921438482, 77309411328⟩, 33, [], 33⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23921438482 77309411328 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 81244 (mod 262144): B = 23960071954 (mod 77309411328), clock 33, endpoint 360213176 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨23960071954, 77309411328⟩, 33, [], 33⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23960071954 77309411328 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 81387 (mod 262144): B = 24002244370 (mod 77309411328), clock 33, endpoint 360847190 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨24002244370, 77309411328⟩, 33, [], 33⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24002244370 77309411328 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 81508 (mod 262144): B = 24037928722 (mod 77309411328), clock 33, endpoint 120461222 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨24037928722, 77309411328⟩, 33, [], 33⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24037928722 77309411328 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 82469 (mod 262144): B = 24321339154 (mod 77309411328), clock 33, endpoint 121881476 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨24321339154, 77309411328⟩, 33, [], 33⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24321339154 77309411328 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 82769 (mod 262144): B = 24409812754 (mod 77309411328), clock 33, endpoint 1100923589 + 3486784401 z. -/
def route292 : Chain :=
  ⟨⟨24409812754, 77309411328⟩, 33, [], 33⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24409812754 77309411328 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 83223 (mod 262144): B = 24543702802 (mod 77309411328), clock 33, endpoint 368987420 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨24543702802, 77309411328⟩, 33, [], 33⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24543702802 77309411328 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 83393 (mod 262144): B = 24593837842 (mod 77309411328), clock 33, endpoint 369741143 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨24593837842, 77309411328⟩, 33, [], 33⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24593837842 77309411328 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 83487 (mod 262144): B = 24621559570 (mod 77309411328), clock 33, endpoint 123385970 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨24621559570, 77309411328⟩, 33, [], 33⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24621559570 77309411328 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 84153 (mod 262144): B = 24817970962 (mod 77309411328), clock 33, endpoint 124370246 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨24817970962, 77309411328⟩, 33, [], 33⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24817970962 77309411328 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 84717 (mod 262144): B = 24984301330 (mod 77309411328), clock 33, endpoint 375611330 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨24984301330, 77309411328⟩, 33, [], 33⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24984301330 77309411328 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 85597 (mod 262144): B = 25243823890 (mod 77309411328), clock 33, endpoint 379512965 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨25243823890, 77309411328⟩, 33, [], 33⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25243823890 77309411328 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 85892 (mod 262144): B = 25330822930 (mod 77309411328), clock 33, endpoint 380820899 + 1162261467 z. -/
def route299 : Chain :=
  ⟨⟨25330822930, 77309411328⟩, 33, [], 33⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25330822930 77309411328 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 86917 (mod 262144): B = 25633107730 (mod 77309411328), clock 33, endpoint 128455139 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨25633107730, 77309411328⟩, 33, [], 33⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25633107730 77309411328 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 87093 (mod 262144): B = 25685012242 (mod 77309411328), clock 33, endpoint 128715248 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨25685012242, 77309411328⟩, 33, [], 33⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25685012242 77309411328 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 87132 (mod 262144): B = 25696513810 (mod 77309411328), clock 33, endpoint 42924296 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨25696513810, 77309411328⟩, 33, [], 33⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25696513810 77309411328 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 87164 (mod 262144): B = 25705950994 (mod 77309411328), clock 33, endpoint 128820179 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨25705950994, 77309411328⟩, 33, [], 33⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25705950994 77309411328 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 87381 (mod 262144): B = 25769946898 (mod 77309411328), clock 33, endpoint 387422642 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨25769946898, 77309411328⟩, 33, [], 33⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25769946898 77309411328 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 87871 (mod 262144): B = 25914453778 (mod 77309411328), clock 33, endpoint 389595143 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨25914453778, 77309411328⟩, 33, [], 33⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25914453778 77309411328 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 88111 (mod 262144): B = 25985232658 (mod 77309411328), clock 33, endpoint 130219742 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨25985232658, 77309411328⟩, 33, [], 33⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25985232658 77309411328 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 88279 (mod 262144): B = 26034777874 (mod 77309411328), clock 33, endpoint 43489343 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨26034777874, 77309411328⟩, 33, [], 33⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26034777874 77309411328 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 88613 (mod 262144): B = 26133278482 (mod 77309411328), clock 33, endpoint 392884931 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨26133278482, 77309411328⟩, 33, [], 33⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26133278482 77309411328 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 88788 (mod 262144): B = 26184888082 (mod 77309411328), clock 33, endpoint 43740092 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨26184888082, 77309411328⟩, 33, [], 33⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26184888082 77309411328 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 89052 (mod 262144): B = 26262744850 (mod 77309411328), clock 33, endpoint 131610440 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨26262744850, 77309411328⟩, 33, [], 33⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26262744850 77309411328 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 89669 (mod 262144): B = 26444705554 (mod 77309411328), clock 33, endpoint 397566893 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨26444705554, 77309411328⟩, 33, [], 33⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26444705554 77309411328 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 90580 (mod 262144): B = 26713370386 (mod 77309411328), clock 33, endpoint 133868657 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨26713370386, 77309411328⟩, 33, [], 33⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26713370386 77309411328 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 90695 (mod 262144): B = 26747285266 (mod 77309411328), clock 33, endpoint 44679539 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨26747285266, 77309411328⟩, 33, [], 33⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26747285266 77309411328 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 90748 (mod 262144): B = 26762915602 (mod 77309411328), clock 33, endpoint 44705648 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨26762915602, 77309411328⟩, 33, [], 33⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26762915602 77309411328 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 91089 (mod 262144): B = 26863480594 (mod 77309411328), clock 33, endpoint 134620904 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨26863480594, 77309411328⟩, 33, [], 33⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26863480594 77309411328 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 91100 (mod 262144): B = 26866724626 (mod 77309411328), clock 33, endpoint 14959685 + 43046721 z. -/
def route316 : Chain :=
  ⟨⟨26866724626, 77309411328⟩, 33, [], 33⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26866724626 77309411328 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 91101 (mod 262144): B = 26867019538 (mod 77309411328), clock 33, endpoint 403915916 + 1162261467 z. -/
def route317 : Chain :=
  ⟨⟨26867019538, 77309411328⟩, 33, [], 33⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26867019538 77309411328 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 91588 (mod 262144): B = 27010641682 (mod 77309411328), clock 33, endpoint 406075115 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨27010641682, 77309411328⟩, 33, [], 33⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27010641682 77309411328 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 91660 (mod 262144): B = 27031875346 (mod 77309411328), clock 33, endpoint 45154928 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨27031875346, 77309411328⟩, 33, [], 33⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27031875346 77309411328 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 91788 (mod 262144): B = 27069624082 (mod 77309411328), clock 33, endpoint 15072662 + 43046721 z. -/
def route320 : Chain :=
  ⟨⟨27069624082, 77309411328⟩, 33, [], 33⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27069624082 77309411328 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 92189 (mod 262144): B = 27187883794 (mod 77309411328), clock 33, endpoint 408739754 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨27187883794, 77309411328⟩, 33, [], 33⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27187883794 77309411328 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 92559 (mod 262144): B = 27297001234 (mod 77309411328), clock 33, endpoint 136793405 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨27297001234, 77309411328⟩, 33, [], 33⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27297001234 77309411328 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 92689 (mod 262144): B = 27335339794 (mod 77309411328), clock 33, endpoint 45661844 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨27335339794, 77309411328⟩, 33, [], 33⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27335339794 77309411328 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 92701 (mod 262144): B = 27338878738 (mod 77309411328), clock 33, endpoint 1233029387 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨27338878738, 77309411328⟩, 33, [], 33⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27338878738 77309411328 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 92860 (mod 262144): B = 27385769746 (mod 77309411328), clock 33, endpoint 45746084 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨27385769746, 77309411328⟩, 33, [], 33⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27385769746 77309411328 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 93061 (mod 262144): B = 27445047058 (mod 77309411328), clock 33, endpoint 412605920 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨27445047058, 77309411328⟩, 33, [], 33⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27445047058 77309411328 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 93515 (mod 262144): B = 27578937106 (mod 77309411328), clock 33, endpoint 138206270 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨27578937106, 77309411328⟩, 33, [], 33⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27578937106 77309411328 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 93521 (mod 262144): B = 27580706578 (mod 77309411328), clock 33, endpoint 414645410 + 1162261467 z. -/
def route328 : Chain :=
  ⟨⟨27580706578, 77309411328⟩, 33, [], 33⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27580706578 77309411328 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 93567 (mod 262144): B = 27594272530 (mod 77309411328), clock 33, endpoint 414849359 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨27594272530, 77309411328⟩, 33, [], 33⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27594272530 77309411328 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 94187 (mod 262144): B = 27777117970 (mod 77309411328), clock 33, endpoint 417598238 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨27777117970, 77309411328⟩, 33, [], 33⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27777117970 77309411328 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 94548 (mod 262144): B = 27883581202 (mod 77309411328), clock 33, endpoint 419198795 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨27883581202, 77309411328⟩, 33, [], 33⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27883581202 77309411328 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 94652 (mod 262144): B = 27914252050 (mod 77309411328), clock 33, endpoint 139886633 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨27914252050, 77309411328⟩, 33, [], 33⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27914252050 77309411328 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 95001 (mod 262144): B = 28017176338 (mod 77309411328), clock 33, endpoint 15600269 + 43046721 z. -/
def route333 : Chain :=
  ⟨⟨28017176338, 77309411328⟩, 33, [], 33⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28017176338 77309411328 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 95556 (mod 262144): B = 28180852498 (mod 77309411328), clock 33, endpoint 141222647 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨28180852498, 77309411328⟩, 33, [], 33⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28180852498 77309411328 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 95575 (mod 262144): B = 28186455826 (mod 77309411328), clock 33, endpoint 141250727 + 387420489 z. -/
def route335 : Chain :=
  ⟨⟨28186455826, 77309411328⟩, 33, [], 33⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28186455826 77309411328 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 95629 (mod 262144): B = 28202381074 (mod 77309411328), clock 33, endpoint 47110178 + 129140163 z. -/
def route336 : Chain :=
  ⟨⟨28202381074, 77309411328⟩, 33, [], 33⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28202381074 77309411328 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 96084 (mod 262144): B = 28336566034 (mod 77309411328), clock 33, endpoint 142002974 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨28336566034, 77309411328⟩, 33, [], 33⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28336566034 77309411328 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 96185 (mod 262144): B = 28366352146 (mod 77309411328), clock 33, endpoint 426456722 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨28366352146, 77309411328⟩, 33, [], 33⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28366352146 77309411328 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 96869 (mod 262144): B = 28568071954 (mod 77309411328), clock 33, endpoint 143163119 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨28568071954, 77309411328⟩, 33, [], 33⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28568071954 77309411328 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 97133 (mod 262144): B = 28645928722 (mod 77309411328), clock 33, endpoint 430659848 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨28645928722, 77309411328⟩, 33, [], 33⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28645928722 77309411328 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 97245 (mod 262144): B = 28678958866 (mod 77309411328), clock 33, endpoint 1293469256 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨28678958866, 77309411328⟩, 33, [], 33⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28678958866 77309411328 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 97333 (mod 262144): B = 28704911122 (mod 77309411328), clock 33, endpoint 431546582 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨28704911122, 77309411328⟩, 33, [], 33⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28704911122 77309411328 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 97535 (mod 262144): B = 28764483346 (mod 77309411328), clock 33, endpoint 144147395 + 387420489 z. -/
def route343 : Chain :=
  ⟨⟨28764483346, 77309411328⟩, 33, [], 33⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28764483346 77309411328 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 98020 (mod 262144): B = 28907515666 (mod 77309411328), clock 33, endpoint 144864173 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨28907515666, 77309411328⟩, 33, [], 33⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28907515666 77309411328 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 98039 (mod 262144): B = 28913118994 (mod 77309411328), clock 33, endpoint 144892253 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨28913118994, 77309411328⟩, 33, [], 33⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28913118994 77309411328 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 98497 (mod 262144): B = 29048188690 (mod 77309411328), clock 33, endpoint 436707380 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨29048188690, 77309411328⟩, 33, [], 33⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29048188690 77309411328 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 98565 (mod 262144): B = 29068242706 (mod 77309411328), clock 33, endpoint 437008871 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨29068242706, 77309411328⟩, 33, [], 33⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29068242706 77309411328 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 98689 (mod 262144): B = 29104811794 (mod 77309411328), clock 33, endpoint 3938027807 + 10460353203 z. -/
def route348 : Chain :=
  ⟨⟨29104811794, 77309411328⟩, 33, [], 33⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29104811794 77309411328 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 98941 (mod 262144): B = 29179129618 (mod 77309411328), clock 33, endpoint 3948083390 + 10460353203 z. -/
def route349 : Chain :=
  ⟨⟨29179129618, 77309411328⟩, 33, [], 33⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29179129618 77309411328 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 99999 (mod 262144): B = 29491146514 (mod 77309411328), clock 33, endpoint 147788921 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨29491146514, 77309411328⟩, 33, [], 33⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29491146514 77309411328 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 100143 (mod 262144): B = 29533613842 (mod 77309411328), clock 33, endpoint 444005210 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨29533613842, 77309411328⟩, 33, [], 33⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29533613842 77309411328 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 100153 (mod 262144): B = 29536562962 (mod 77309411328), clock 33, endpoint 49338839 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨29536562962, 77309411328⟩, 33, [], 33⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29536562962 77309411328 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 100565 (mod 262144): B = 29658066706 (mod 77309411328), clock 33, endpoint 148625408 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨29658066706, 77309411328⟩, 33, [], 33⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29658066706 77309411328 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 101060 (mod 262144): B = 29804048146 (mod 77309411328), clock 33, endpoint 149356964 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨29804048146, 77309411328⟩, 33, [], 33⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29804048146 77309411328 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 101228 (mod 262144): B = 29853593362 (mod 77309411328), clock 33, endpoint 49868417 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨29853593362, 77309411328⟩, 33, [], 33⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29853593362 77309411328 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 101469 (mod 262144): B = 29924667154 (mod 77309411328), clock 33, endpoint 149961422 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨29924667154, 77309411328⟩, 33, [], 33⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29924667154 77309411328 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 101539 (mod 262144): B = 29945310994 (mod 77309411328), clock 33, endpoint 150064874 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨29945310994, 77309411328⟩, 33, [], 33⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29945310994 77309411328 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 102109 (mod 262144): B = 30113410834 (mod 77309411328), clock 33, endpoint 452721818 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨30113410834, 77309411328⟩, 33, [], 33⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30113410834 77309411328 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 102309 (mod 262144): B = 30172393234 (mod 77309411328), clock 33, endpoint 453608552 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨30172393234, 77309411328⟩, 33, [], 33⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30172393234 77309411328 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 102373 (mod 262144): B = 30191267602 (mod 77309411328), clock 33, endpoint 151297436 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨30191267602, 77309411328⟩, 33, [], 33⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30191267602 77309411328 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 102799 (mod 262144): B = 30316900114 (mod 77309411328), clock 33, endpoint 455781053 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨30316900114, 77309411328⟩, 33, [], 33⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30316900114 77309411328 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 103013 (mod 262144): B = 30380011282 (mod 77309411328), clock 33, endpoint 456729860 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨30380011282, 77309411328⟩, 33, [], 33⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30380011282 77309411328 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 103039 (mod 262144): B = 30387678994 (mod 77309411328), clock 33, endpoint 152281712 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨30387678994, 77309411328⟩, 33, [], 33⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30387678994 77309411328 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 103207 (mod 262144): B = 30437224210 (mod 77309411328), clock 33, endpoint 50843333 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨30437224210, 77309411328⟩, 33, [], 33⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30437224210 77309411328 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 103351 (mod 262144): B = 30479691538 (mod 77309411328), clock 33, endpoint 37116503741 + 94143178827 z. -/
def route365 : Chain :=
  ⟨⟨30479691538, 77309411328⟩, 33, [], 33⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30479691538 77309411328 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 103524 (mod 262144): B = 30530711314 (mod 77309411328), clock 33, endpoint 152998490 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨30530711314, 77309411328⟩, 33, [], 33⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30530711314 77309411328 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 103541 (mod 262144): B = 30535724818 (mod 77309411328), clock 33, endpoint 459070841 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨30535724818, 77309411328⟩, 33, [], 33⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30535724818 77309411328 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 103636 (mod 262144): B = 30563741458 (mod 77309411328), clock 33, endpoint 459492041 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨30563741458, 77309411328⟩, 33, [], 33⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30563741458 77309411328 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 103697 (mod 262144): B = 30581731090 (mod 77309411328), clock 33, endpoint 51084722 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨30581731090, 77309411328⟩, 33, [], 33⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30581731090 77309411328 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 103716 (mod 262144): B = 30587334418 (mod 77309411328), clock 33, endpoint 51094082 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨30587334418, 77309411328⟩, 33, [], 33⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30587334418 77309411328 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 104143 (mod 262144): B = 30713261842 (mod 77309411328), clock 33, endpoint 1385219738 + 3486784401 z. -/
def route371 : Chain :=
  ⟨⟨30713261842, 77309411328⟩, 33, [], 33⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30713261842 77309411328 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 104149 (mod 262144): B = 30715031314 (mod 77309411328), clock 33, endpoint 51307391 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨30715031314, 77309411328⟩, 33, [], 33⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30715031314 77309411328 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 104373 (mod 262144): B = 30781091602 (mod 77309411328), clock 33, endpoint 1388278973 + 3486784401 z. -/
def route373 : Chain :=
  ⟨⟨30781091602, 77309411328⟩, 33, [], 33⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30781091602 77309411328 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 104523 (mod 262144): B = 30825328402 (mod 77309411328), clock 33, endpoint 154474904 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨30825328402, 77309411328⟩, 33, [], 33⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30825328402 77309411328 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 104709 (mod 262144): B = 30880182034 (mod 77309411328), clock 33, endpoint 1392748121 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨30880182034, 77309411328⟩, 33, [], 33⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30880182034 77309411328 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 105503 (mod 262144): B = 31114342162 (mod 77309411328), clock 33, endpoint 155923238 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨31114342162, 77309411328⟩, 33, [], 33⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31114342162 77309411328 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 105508 (mod 262144): B = 31115816722 (mod 77309411328), clock 33, endpoint 155930627 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨31115816722, 77309411328⟩, 33, [], 33⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31115816722 77309411328 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 105695 (mod 262144): B = 31170965266 (mod 77309411328), clock 33, endpoint 52068998 + 129140163 z. -/
def route378 : Chain :=
  ⟨⟨31170965266, 77309411328⟩, 33, [], 33⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31170965266 77309411328 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 105879 (mod 262144): B = 31225229074 (mod 77309411328), clock 33, endpoint 156478925 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨31225229074, 77309411328⟩, 33, [], 33⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31225229074 77309411328 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 106713 (mod 262144): B = 31471185682 (mod 77309411328), clock 33, endpoint 52570496 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨31471185682, 77309411328⟩, 33, [], 33⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31471185682 77309411328 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 107463 (mod 262144): B = 31692369682 (mod 77309411328), clock 33, endpoint 158819906 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨31692369682, 77309411328⟩, 33, [], 33⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31692369682 77309411328 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 107487 (mod 262144): B = 31699447570 (mod 77309411328), clock 33, endpoint 158855375 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨31699447570, 77309411328⟩, 33, [], 33⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31699447570 77309411328 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 108107 (mod 262144): B = 31882293010 (mod 77309411328), clock 33, endpoint 53257223 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨31882293010, 77309411328⟩, 33, [], 33⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31882293010 77309411328 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 108139 (mod 262144): B = 31891730194 (mod 77309411328), clock 33, endpoint 1438370642 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨31891730194, 77309411328⟩, 33, [], 33⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31891730194 77309411328 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 108933 (mod 262144): B = 32125890322 (mod 77309411328), clock 33, endpoint 160992407 + 387420489 z. -/
def route385 : Chain :=
  ⟨⟨32125890322, 77309411328⟩, 33, [], 33⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32125890322 77309411328 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 109180 (mod 262144): B = 32198733586 (mod 77309411328), clock 33, endpoint 161357447 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨32198733586, 77309411328⟩, 33, [], 33⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32198733586 77309411328 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 109573 (mod 262144): B = 32314634002 (mod 77309411328), clock 33, endpoint 485814773 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨32314634002, 77309411328⟩, 33, [], 33⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32314634002 77309411328 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 109685 (mod 262144): B = 32347664146 (mod 77309411328), clock 33, endpoint 1458934031 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨32347664146, 77309411328⟩, 33, [], 33⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32347664146 77309411328 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 110219 (mod 262144): B = 32505147154 (mod 77309411328), clock 33, endpoint 54297659 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨32505147154, 77309411328⟩, 33, [], 33⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32505147154 77309411328 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 110589 (mod 262144): B = 32614264594 (mod 77309411328), clock 33, endpoint 13238623415 + 31381059609 z. -/
def route390 : Chain :=
  ⟨⟨32614264594, 77309411328⟩, 33, [], 33⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32614264594 77309411328 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 110969 (mod 262144): B = 32726331154 (mod 77309411328), clock 33, endpoint 164001395 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨32726331154, 77309411328⟩, 33, [], 33⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32726331154 77309411328 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 111161 (mod 262144): B = 32782954258 (mod 77309411328), clock 33, endpoint 54761717 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨32782954258, 77309411328⟩, 33, [], 33⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32782954258 77309411328 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 111421 (mod 262144): B = 32859631378 (mod 77309411328), clock 33, endpoint 164669402 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨32859631378, 77309411328⟩, 33, [], 33⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32859631378 77309411328 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 112061 (mod 262144): B = 33048375058 (mod 77309411328), clock 33, endpoint 496845758 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨33048375058, 77309411328⟩, 33, [], 33⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33048375058 77309411328 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 112084 (mod 262144): B = 33055158034 (mod 77309411328), clock 33, endpoint 55216415 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨33055158034, 77309411328⟩, 33, [], 33⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33055158034 77309411328 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 113092 (mod 262144): B = 33352429330 (mod 77309411328), clock 33, endpoint 501416876 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨33352429330, 77309411328⟩, 33, [], 33⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33352429330 77309411328 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 113159 (mod 262144): B = 33372188434 (mod 77309411328), clock 33, endpoint 55745993 + 129140163 z. -/
def route397 : Chain :=
  ⟨⟨33372188434, 77309411328⟩, 33, [], 33⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33372188434 77309411328 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 113249 (mod 262144): B = 33398730514 (mod 77309411328), clock 33, endpoint 502112963 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨33398730514, 77309411328⟩, 33, [], 33⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33398730514 77309411328 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 113493 (mod 262144): B = 33470689042 (mod 77309411328), clock 33, endpoint 503194781 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨33470689042, 77309411328⟩, 33, [], 33⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33470689042 77309411328 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 114443 (mod 262144): B = 33750855442 (mod 77309411328), clock 33, endpoint 56378531 + 129140163 z. -/
def route400 : Chain :=
  ⟨⟨33750855442, 77309411328⟩, 33, [], 33⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33750855442 77309411328 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 114895 (mod 262144): B = 33884155666 (mod 77309411328), clock 33, endpoint 509410793 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨33884155666, 77309411328⟩, 33, [], 33⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33884155666 77309411328 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 114951 (mod 262144): B = 33900670738 (mod 77309411328), clock 33, endpoint 169886360 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨33900670738, 77309411328⟩, 33, [], 33⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33900670738 77309411328 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 115071 (mod 262144): B = 33936060178 (mod 77309411328), clock 33, endpoint 510191120 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨33936060178, 77309411328⟩, 33, [], 33⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33936060178 77309411328 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 115460 (mod 262144): B = 34050780946 (mod 77309411328), clock 33, endpoint 170638607 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨34050780946, 77309411328⟩, 33, [], 33⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34050780946 77309411328 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 115755 (mod 262144): B = 34137779986 (mod 77309411328), clock 33, endpoint 171074585 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨34137779986, 77309411328⟩, 33, [], 33⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34137779986 77309411328 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 116497 (mod 262144): B = 34356604690 (mod 77309411328), clock 33, endpoint 172171181 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨34356604690, 77309411328⟩, 33, [], 33⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34356604690 77309411328 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 116988 (mod 262144): B = 34501406482 (mod 77309411328), clock 33, endpoint 57632276 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨34501406482, 77309411328⟩, 33, [], 33⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34501406482 77309411328 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 117060 (mod 262144): B = 34522640146 (mod 77309411328), clock 33, endpoint 57667745 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨34522640146, 77309411328⟩, 33, [], 33⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34522640146 77309411328 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 117439 (mod 262144): B = 34634411794 (mod 77309411328), clock 33, endpoint 173563355 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨34634411794, 77309411328⟩, 33, [], 33⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34634411794 77309411328 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 117451 (mod 262144): B = 34637950738 (mod 77309411328), clock 33, endpoint 520743269 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨34637950738, 77309411328⟩, 33, [], 33⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34637950738 77309411328 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 118457 (mod 262144): B = 34934632210 (mod 77309411328), clock 33, endpoint 175067849 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨34934632210, 77309411328⟩, 33, [], 33⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34934632210 77309411328 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 118564 (mod 262144): B = 34966187794 (mod 77309411328), clock 33, endpoint 525677951 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨34966187794, 77309411328⟩, 33, [], 33⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34966187794 77309411328 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 118607 (mod 262144): B = 34978869010 (mod 77309411328), clock 33, endpoint 1577605790 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨34978869010, 77309411328⟩, 33, [], 33⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34978869010 77309411328 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 118885 (mod 262144): B = 35060854546 (mod 77309411328), clock 33, endpoint 175700387 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨35060854546, 77309411328⟩, 33, [], 33⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35060854546 77309411328 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 118919 (mod 262144): B = 35070881554 (mod 77309411328), clock 33, endpoint 527251904 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨35070881554, 77309411328⟩, 33, [], 33⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35070881554 77309411328 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 119039 (mod 262144): B = 35106270994 (mod 77309411328), clock 33, endpoint 58642661 + 129140163 z. -/
def route416 : Chain :=
  ⟨⟨35106270994, 77309411328⟩, 33, [], 33⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35106270994 77309411328 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 119477 (mod 262144): B = 35235442450 (mod 77309411328), clock 33, endpoint 1589177684 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨35235442450, 77309411328⟩, 33, [], 33⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35235442450 77309411328 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 119637 (mod 262144): B = 35282628370 (mod 77309411328), clock 33, endpoint 1591305851 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨35282628370, 77309411328⟩, 33, [], 33⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35282628370 77309411328 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 120196 (mod 262144): B = 35447484178 (mod 77309411328), clock 33, endpoint 532913708 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨35447484178, 77309411328⟩, 33, [], 33⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35447484178 77309411328 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 120203 (mod 262144): B = 35449548562 (mod 77309411328), clock 33, endpoint 1598834234 + 3486784401 z. -/
def route420 : Chain :=
  ⟨⟨35449548562, 77309411328⟩, 33, [], 33⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35449548562 77309411328 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 120333 (mod 262144): B = 35487887122 (mod 77309411328), clock 33, endpoint 19760042 + 43046721 z. -/
def route421 : Chain :=
  ⟨⟨35487887122, 77309411328⟩, 33, [], 33⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35487887122 77309411328 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 120412 (mod 262144): B = 35511185170 (mod 77309411328), clock 33, endpoint 177957128 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨35511185170, 77309411328⟩, 33, [], 33⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35511185170 77309411328 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 120455 (mod 262144): B = 35523866386 (mod 77309411328), clock 33, endpoint 178020677 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨35523866386, 77309411328⟩, 33, [], 33⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35523866386 77309411328 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 120543 (mod 262144): B = 35549818642 (mod 77309411328), clock 33, endpoint 534452195 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨35549818642, 77309411328⟩, 33, [], 33⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35549818642 77309411328 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 120899 (mod 262144): B = 35654807314 (mod 77309411328), clock 33, endpoint 19852985 + 43046721 z. -/
def route425 : Chain :=
  ⟨⟨35654807314, 77309411328⟩, 33, [], 33⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35654807314 77309411328 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 120957 (mod 262144): B = 35671912210 (mod 77309411328), clock 33, endpoint 536287736 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨35671912210, 77309411328⟩, 33, [], 33⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35671912210 77309411328 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 121339 (mod 262144): B = 35784568594 (mod 77309411328), clock 33, endpoint 179327135 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨35784568594, 77309411328⟩, 33, [], 33⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35784568594 77309411328 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 121925 (mod 262144): B = 35957387026 (mod 77309411328), clock 33, endpoint 180193178 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨35957387026, 77309411328⟩, 33, [], 33⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35957387026 77309411328 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 122175 (mod 262144): B = 36031115026 (mod 77309411328), clock 33, endpoint 541687952 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨36031115026, 77309411328⟩, 33, [], 33⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36031115026 77309411328 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 122391 (mod 262144): B = 36094816018 (mod 77309411328), clock 33, endpoint 180881876 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨36094816018, 77309411328⟩, 33, [], 33⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36094816018 77309411328 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 122415 (mod 262144): B = 36101893906 (mod 77309411328), clock 33, endpoint 180917345 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨36101893906, 77309411328⟩, 33, [], 33⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36101893906 77309411328 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 122581 (mod 262144): B = 36150849298 (mod 77309411328), clock 33, endpoint 181162676 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨36150849298, 77309411328⟩, 33, [], 33⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36150849298 77309411328 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 123387 (mod 262144): B = 36388548370 (mod 77309411328), clock 33, endpoint 20261540 + 43046721 z. -/
def route433 : Chain :=
  ⟨⟨36388548370, 77309411328⟩, 33, [], 33⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36388548370 77309411328 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 123409 (mod 262144): B = 36395036434 (mod 77309411328), clock 33, endpoint 182386370 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨36395036434, 77309411328⟩, 33, [], 33⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36395036434 77309411328 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 123548 (mod 262144): B = 36436029202 (mod 77309411328), clock 33, endpoint 60863933 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨36436029202, 77309411328⟩, 33, [], 33⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36436029202 77309411328 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 123595 (mod 262144): B = 36449890066 (mod 77309411328), clock 33, endpoint 1643951315 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨36449890066, 77309411328⟩, 33, [], 33⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36449890066 77309411328 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 123885 (mod 262144): B = 36535414546 (mod 77309411328), clock 33, endpoint 183089846 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨36535414546, 77309411328⟩, 33, [], 33⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36535414546 77309411328 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 123961 (mod 262144): B = 36557827858 (mod 77309411328), clock 33, endpoint 183202166 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨36557827858, 77309411328⟩, 33, [], 33⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36557827858 77309411328 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 124124 (mod 262144): B = 36605898514 (mod 77309411328), clock 33, endpoint 20382563 + 43046721 z. -/
def route439 : Chain :=
  ⟨⟨36605898514, 77309411328⟩, 33, [], 33⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36605898514 77309411328 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 124389 (mod 262144): B = 36684050194 (mod 77309411328), clock 33, endpoint 183834704 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨36684050194, 77309411328⟩, 33, [], 33⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36684050194 77309411328 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 125291 (mod 262144): B = 36950060818 (mod 77309411328), clock 33, endpoint 4999529567 + 10460353203 z. -/
def route441 : Chain :=
  ⟨⟨36950060818, 77309411328⟩, 33, [], 33⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36950060818 77309411328 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 125367 (mod 262144): B = 36972474130 (mod 77309411328), clock 33, endpoint 555840245 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨36972474130, 77309411328⟩, 33, [], 33⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36972474130 77309411328 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 125412 (mod 262144): B = 36985745170 (mod 77309411328), clock 33, endpoint 185346587 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨36985745170, 77309411328⟩, 33, [], 33⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36985745170 77309411328 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 125995 (mod 262144): B = 37157678866 (mod 77309411328), clock 33, endpoint 558624593 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨37157678866, 77309411328⟩, 33, [], 33⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37157678866 77309411328 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 126108 (mod 262144): B = 37191003922 (mod 77309411328), clock 33, endpoint 62125067 + 129140163 z. -/
def route445 : Chain :=
  ⟨⟨37191003922, 77309411328⟩, 33, [], 33⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37191003922 77309411328 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 126484 (mod 262144): B = 37301890834 (mod 77309411328), clock 33, endpoint 62310296 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨37301890834, 77309411328⟩, 33, [], 33⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37301890834 77309411328 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 126539 (mod 262144): B = 37318110994 (mod 77309411328), clock 33, endpoint 187012172 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨37318110994, 77309411328⟩, 33, [], 33⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37318110994 77309411328 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 126593 (mod 262144): B = 37334036242 (mod 77309411328), clock 33, endpoint 5051483372 + 10460353203 z. -/
def route448 : Chain :=
  ⟨⟨37334036242, 77309411328⟩, 33, [], 33⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37334036242 77309411328 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 126837 (mod 262144): B = 37405994770 (mod 77309411328), clock 33, endpoint 562357748 + 1162261467 z. -/
def route449 : Chain :=
  ⟨⟨37405994770, 77309411328⟩, 33, [], 33⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37405994770 77309411328 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 126940 (mod 262144): B = 37436370706 (mod 77309411328), clock 33, endpoint 62534936 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨37436370706, 77309411328⟩, 33, [], 33⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37436370706 77309411328 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 126993 (mod 262144): B = 37452001042 (mod 77309411328), clock 33, endpoint 62561045 + 129140163 z. -/
def route451 : Chain :=
  ⟨⟨37452001042, 77309411328⟩, 33, [], 33⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37452001042 77309411328 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 127012 (mod 262144): B = 37457604370 (mod 77309411328), clock 33, endpoint 62570405 + 129140163 z. -/
def route452 : Chain :=
  ⟨⟨37457604370, 77309411328⟩, 33, [], 33⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37457604370 77309411328 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 127101 (mod 262144): B = 37483851538 (mod 77309411328), clock 33, endpoint 1690584716 + 3486784401 z. -/
def route453 : Chain :=
  ⟨⟨37483851538, 77309411328⟩, 33, [], 33⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37483851538 77309411328 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 127391 (mod 262144): B = 37569376018 (mod 77309411328), clock 33, endpoint 188271335 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨37569376018, 77309411328⟩, 33, [], 33⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37569376018 77309411328 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 127895 (mod 262144): B = 37718011666 (mod 77309411328), clock 33, endpoint 189016193 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨37718011666, 77309411328⟩, 33, [], 33⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37718011666 77309411328 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 128007 (mod 262144): B = 37751041810 (mod 77309411328), clock 33, endpoint 567545150 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨37751041810, 77309411328⟩, 33, [], 33⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37751041810 77309411328 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 128011 (mod 262144): B = 37752221458 (mod 77309411328), clock 33, endpoint 63062543 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨37752221458, 77309411328⟩, 33, [], 33⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37752221458 77309411328 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 128068 (mod 262144): B = 37769031442 (mod 77309411328), clock 33, endpoint 63090623 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨37769031442, 77309411328⟩, 33, [], 33⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37769031442 77309411328 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 128087 (mod 262144): B = 37774634770 (mod 77309411328), clock 33, endpoint 63099983 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨37774634770, 77309411328⟩, 33, [], 33⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37774634770 77309411328 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 128345 (mod 262144): B = 37850722066 (mod 77309411328), clock 33, endpoint 5121393581 + 10460353203 z. -/
def route460 : Chain :=
  ⟨⟨37850722066, 77309411328⟩, 33, [], 33⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37850722066 77309411328 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 128991 (mod 262144): B = 38041235218 (mod 77309411328), clock 33, endpoint 63545321 + 129140163 z. -/
def route461 : Chain :=
  ⟨⟨38041235218, 77309411328⟩, 33, [], 33⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38041235218 77309411328 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 129249 (mod 262144): B = 38117322514 (mod 77309411328), clock 33, endpoint 5157465959 + 10460353203 z. -/
def route462 : Chain :=
  ⟨⟨38117322514, 77309411328⟩, 33, [], 33⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38117322514 77309411328 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 129389 (mod 262144): B = 38158610194 (mod 77309411328), clock 33, endpoint 191224163 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨38158610194, 77309411328⟩, 33, [], 33⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38158610194 77309411328 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 129701 (mod 262144): B = 38250622738 (mod 77309411328), clock 33, endpoint 46579519334 + 94143178827 z. -/
def route464 : Chain :=
  ⟨⟨38250622738, 77309411328⟩, 33, [], 33⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38250622738 77309411328 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 129879 (mod 262144): B = 38303117074 (mod 77309411328), clock 33, endpoint 191948330 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨38303117074, 77309411328⟩, 33, [], 33⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38303117074 77309411328 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 130009 (mod 262144): B = 38341455634 (mod 77309411328), clock 33, endpoint 64046819 + 129140163 z. -/
def route466 : Chain :=
  ⟨⟨38341455634, 77309411328⟩, 33, [], 33⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38341455634 77309411328 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 130047 (mod 262144): B = 38352662290 (mod 77309411328), clock 33, endpoint 64065539 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨38352662290, 77309411328⟩, 33, [], 33⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38352662290 77309411328 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 130108 (mod 262144): B = 38370651922 (mod 77309411328), clock 33, endpoint 64095590 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨38370651922, 77309411328⟩, 33, [], 33⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38370651922 77309411328 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 130873 (mod 262144): B = 38596259602 (mod 77309411328), clock 33, endpoint 193417355 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨38596259602, 77309411328⟩, 33, [], 33⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38596259602 77309411328 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 131965 (mod 262144): B = 38918303506 (mod 77309411328), clock 33, endpoint 585093638 + 1162261467 z. -/
def route470 : Chain :=
  ⟨⟨38918303506, 77309411328⟩, 33, [], 33⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38918303506 77309411328 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 132668 (mod 262144): B = 39125626642 (mod 77309411328), clock 33, endpoint 65356724 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨39125626642, 77309411328⟩, 33, [], 33⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39125626642 77309411328 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 133063 (mod 262144): B = 39242116882 (mod 77309411328), clock 33, endpoint 65551313 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨39242116882, 77309411328⟩, 33, [], 33⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39242116882 77309411328 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 133500 (mod 262144): B = 39370993426 (mod 77309411328), clock 33, endpoint 65766593 + 129140163 z. -/
def route473 : Chain :=
  ⟨⟨39370993426, 77309411328⟩, 33, [], 33⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39370993426 77309411328 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 133515 (mod 262144): B = 39375417106 (mod 77309411328), clock 33, endpoint 65773982 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨39375417106, 77309411328⟩, 33, [], 33⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39375417106 77309411328 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 134225 (mod 262144): B = 39584804626 (mod 77309411328), clock 33, endpoint 5356023689 + 10460353203 z. -/
def route475 : Chain :=
  ⟨⟨39584804626, 77309411328⟩, 33, [], 33⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39584804626 77309411328 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 134457 (mod 262144): B = 39653224210 (mod 77309411328), clock 33, endpoint 66238040 + 129140163 z. -/
def route476 : Chain :=
  ⟨⟨39653224210, 77309411328⟩, 33, [], 33⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39653224210 77309411328 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 134647 (mod 262144): B = 39709257490 (mod 77309411328), clock 33, endpoint 66331640 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨39709257490, 77309411328⟩, 33, [], 33⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39709257490 77309411328 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 135364 (mod 262144): B = 39920709394 (mod 77309411328), clock 33, endpoint 200054567 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨39920709394, 77309411328⟩, 33, [], 33⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39920709394 77309411328 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 135659 (mod 262144): B = 40007708434 (mod 77309411328), clock 33, endpoint 200490545 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨40007708434, 77309411328⟩, 33, [], 33⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40007708434 77309411328 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 136375 (mod 262144): B = 40218865426 (mod 77309411328), clock 33, endpoint 604646147 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨40218865426, 77309411328⟩, 33, [], 33⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40218865426 77309411328 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 136455 (mod 262144): B = 40242458386 (mod 77309411328), clock 33, endpoint 67222316 + 129140163 z. -/
def route481 : Chain :=
  ⟨⟨40242458386, 77309411328⟩, 33, [], 33⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40242458386 77309411328 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 136548 (mod 262144): B = 40269885202 (mod 77309411328), clock 33, endpoint 201804392 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨40269885202, 77309411328⟩, 33, [], 33⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40269885202 77309411328 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 137021 (mod 262144): B = 40409378578 (mod 77309411328), clock 33, endpoint 67501145 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨40409378578, 77309411328⟩, 33, [], 33⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40409378578 77309411328 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 137167 (mod 262144): B = 40452435730 (mod 77309411328), clock 33, endpoint 202719206 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨40452435730, 77309411328⟩, 33, [], 33⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40452435730 77309411328 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 137343 (mod 262144): B = 40504340242 (mod 77309411328), clock 33, endpoint 202979315 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨40504340242, 77309411328⟩, 33, [], 33⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40504340242 77309411328 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 137657 (mod 262144): B = 40596942610 (mod 77309411328), clock 33, endpoint 203443373 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨40596942610, 77309411328⟩, 33, [], 33⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40596942610 77309411328 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 138411 (mod 262144): B = 40819306258 (mod 77309411328), clock 33, endpoint 613673111 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨40819306258, 77309411328⟩, 33, [], 33⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40819306258 77309411328 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 138527 (mod 262144): B = 40853516050 (mod 77309411328), clock 33, endpoint 204729140 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨40853516050, 77309411328⟩, 33, [], 33⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40853516050 77309411328 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 139101 (mod 262144): B = 41022795538 (mod 77309411328), clock 33, endpoint 616732346 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨41022795538, 77309411328⟩, 33, [], 33⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41022795538 77309411328 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 140259 (mod 262144): B = 41364303634 (mod 77309411328), clock 33, endpoint 207288848 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨41364303634, 77309411328⟩, 33, [], 33⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41364303634 77309411328 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 140868 (mod 262144): B = 41543905042 (mod 77309411328), clock 33, endpoint 208188884 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨41543905042, 77309411328⟩, 33, [], 33⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41543905042 77309411328 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 141277 (mod 262144): B = 41664524050 (mod 77309411328), clock 33, endpoint 208793342 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨41664524050, 77309411328⟩, 33, [], 33⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41664524050 77309411328 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 141615 (mod 262144): B = 41764204306 (mod 77309411328), clock 33, endpoint 209292869 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨41764204306, 77309411328⟩, 33, [], 33⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41764204306 77309411328 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 141653 (mod 262144): B = 41775410962 (mod 77309411328), clock 33, endpoint 209349029 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨41775410962, 77309411328⟩, 33, [], 33⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41775410962 77309411328 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 141803 (mod 262144): B = 41819647762 (mod 77309411328), clock 33, endpoint 628712138 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨41819647762, 77309411328⟩, 33, [], 33⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41819647762 77309411328 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 142804 (mod 262144): B = 42114854674 (mod 77309411328), clock 33, endpoint 211050083 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨42114854674, 77309411328⟩, 33, [], 33⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42114854674 77309411328 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 142847 (mod 262144): B = 42127535890 (mod 77309411328), clock 33, endpoint 211113632 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨42127535890, 77309411328⟩, 33, [], 33⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42127535890 77309411328 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 142849 (mod 262144): B = 42128125714 (mod 77309411328), clock 33, endpoint 1900049285 + 3486784401 z. -/
def route498 : Chain :=
  ⟨⟨42128125714, 77309411328⟩, 33, [], 33⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42128125714 77309411328 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 142935 (mod 262144): B = 42153488146 (mod 77309411328), clock 33, endpoint 633731060 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨42153488146, 77309411328⟩, 33, [], 33⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42153488146 77309411328 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 144317 (mod 262144): B = 42561056530 (mod 77309411328), clock 33, endpoint 213286133 + 387420489 z. -/
def route500 : Chain :=
  ⟨⟨42561056530, 77309411328⟩, 33, [], 33⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42561056530 77309411328 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 144523 (mod 262144): B = 42621808402 (mod 77309411328), clock 33, endpoint 71196860 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨42621808402, 77309411328⟩, 33, [], 33⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42621808402 77309411328 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 144797 (mod 262144): B = 42702614290 (mod 77309411328), clock 33, endpoint 641986562 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨42702614290, 77309411328⟩, 33, [], 33⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42702614290 77309411328 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 145121 (mod 262144): B = 42798165778 (mod 77309411328), clock 33, endpoint 214474358 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨42798165778, 77309411328⟩, 33, [], 33⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42798165778 77309411328 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 145233 (mod 262144): B = 42831195922 (mod 77309411328), clock 33, endpoint 643919645 + 1162261467 z. -/
def route504 : Chain :=
  ⟨⟨42831195922, 77309411328⟩, 33, [], 33⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42831195922 77309411328 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 145611 (mod 262144): B = 42942672658 (mod 77309411328), clock 33, endpoint 215198525 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨42942672658, 77309411328⟩, 33, [], 33⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42942672658 77309411328 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 146012 (mod 262144): B = 43060932370 (mod 77309411328), clock 33, endpoint 71930387 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨43060932370, 77309411328⟩, 33, [], 33⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43060932370 77309411328 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 146277 (mod 262144): B = 43139084050 (mod 77309411328), clock 33, endpoint 216182801 + 387420489 z. -/
def route507 : Chain :=
  ⟨⟨43139084050, 77309411328⟩, 33, [], 33⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43139084050 77309411328 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 146443 (mod 262144): B = 43188039442 (mod 77309411328), clock 33, endpoint 216428132 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨43188039442, 77309411328⟩, 33, [], 33⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43188039442 77309411328 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 146521 (mod 262144): B = 43211042578 (mod 77309411328), clock 33, endpoint 72181136 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨43211042578, 77309411328⟩, 33, [], 33⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43211042578 77309411328 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 146565 (mod 262144): B = 43224018706 (mod 77309411328), clock 33, endpoint 649825301 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨43224018706, 77309411328⟩, 33, [], 33⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43224018706 77309411328 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 146916 (mod 262144): B = 43327532818 (mod 77309411328), clock 33, endpoint 72375725 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨43327532818, 77309411328⟩, 33, [], 33⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43327532818 77309411328 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 147307 (mod 262144): B = 43442843410 (mod 77309411328), clock 33, endpoint 653115089 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨43442843410, 77309411328⟩, 33, [], 33⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43442843410 77309411328 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 147780 (mod 262144): B = 43582336786 (mod 77309411328), clock 33, endpoint 218404073 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨43582336786, 77309411328⟩, 33, [], 33⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43582336786 77309411328 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 147797 (mod 262144): B = 43587350290 (mod 77309411328), clock 33, endpoint 655287590 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨43587350290, 77309411328⟩, 33, [], 33⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43587350290 77309411328 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 148741 (mod 262144): B = 43865747218 (mod 77309411328), clock 33, endpoint 219824327 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨43865747218, 77309411328⟩, 33, [], 33⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43865747218 77309411328 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 148765 (mod 262144): B = 43872825106 (mod 77309411328), clock 33, endpoint 219859796 + 387420489 z. -/
def route516 : Chain :=
  ⟨⟨43872825106, 77309411328⟩, 33, [], 33⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43872825106 77309411328 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 148895 (mod 262144): B = 43911163666 (mod 77309411328), clock 33, endpoint 73350641 + 129140163 z. -/
def route517 : Chain :=
  ⟨⟨43911163666, 77309411328⟩, 33, [], 33⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43911163666 77309411328 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 149004 (mod 262144): B = 43943309074 (mod 77309411328), clock 33, endpoint 24468113 + 43046721 z. -/
def route518 : Chain :=
  ⟨⟨43943309074, 77309411328⟩, 33, [], 33⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43943309074 77309411328 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 149347 (mod 262144): B = 44044463890 (mod 77309411328), clock 33, endpoint 73573310 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨44044463890, 77309411328⟩, 33, [], 33⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44044463890 77309411328 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 149436 (mod 262144): B = 44070711058 (mod 77309411328), clock 33, endpoint 17888968361 + 31381059609 z. -/
def route520 : Chain :=
  ⟨⟨44070711058, 77309411328⟩, 33, [], 33⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44070711058 77309411328 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 149759 (mod 262144): B = 44165967634 (mod 77309411328), clock 33, endpoint 221328821 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨44165967634, 77309411328⟩, 33, [], 33⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44165967634 77309411328 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 149783 (mod 262144): B = 44173045522 (mod 77309411328), clock 33, endpoint 221364290 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨44173045522, 77309411328⟩, 33, [], 33⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44173045522 77309411328 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 150027 (mod 262144): B = 44245004050 (mod 77309411328), clock 33, endpoint 73908299 + 129140163 z. -/
def route523 : Chain :=
  ⟨⟨44245004050, 77309411328⟩, 33, [], 33⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44245004050 77309411328 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 150097 (mod 262144): B = 44265647890 (mod 77309411328), clock 33, endpoint 221828348 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨44265647890, 77309411328⟩, 33, [], 33⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44265647890 77309411328 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 150268 (mod 262144): B = 44316077842 (mod 77309411328), clock 33, endpoint 222081068 + 387420489 z. -/
def route525 : Chain :=
  ⟨⟨44316077842, 77309411328⟩, 33, [], 33⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44316077842 77309411328 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 151265 (mod 262144): B = 44610105106 (mod 77309411328), clock 33, endpoint 670663577 + 1162261467 z. -/
def route526 : Chain :=
  ⟨⟨44610105106, 77309411328⟩, 33, [], 33⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44610105106 77309411328 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 151364 (mod 262144): B = 44639301394 (mod 77309411328), clock 33, endpoint 74566946 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨44639301394, 77309411328⟩, 33, [], 33⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44639301394 77309411328 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 151383 (mod 262144): B = 44644904722 (mod 77309411328), clock 33, endpoint 74576306 + 129140163 z. -/
def route528 : Chain :=
  ⟨⟨44644904722, 77309411328⟩, 33, [], 33⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44644904722 77309411328 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 151503 (mod 262144): B = 44680294162 (mod 77309411328), clock 33, endpoint 671718791 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨44680294162, 77309411328⟩, 33, [], 33⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44680294162 77309411328 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 151717 (mod 262144): B = 44743405330 (mod 77309411328), clock 33, endpoint 672667598 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨44743405330, 77309411328⟩, 33, [], 33⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44743405330 77309411328 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 151781 (mod 262144): B = 44762279698 (mod 77309411328), clock 33, endpoint 224317118 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨44762279698, 77309411328⟩, 33, [], 33⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44762279698 77309411328 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 152699 (mod 262144): B = 45033008914 (mod 77309411328), clock 33, endpoint 225673823 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨45033008914, 77309411328⟩, 33, [], 33⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45033008914 77309411328 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 152887 (mod 262144): B = 45088452370 (mod 77309411328), clock 33, endpoint 677855000 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨45088452370, 77309411328⟩, 33, [], 33⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45088452370 77309411328 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 153343 (mod 262144): B = 45222932242 (mod 77309411328), clock 33, endpoint 75541862 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨45222932242, 77309411328⟩, 33, [], 33⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45222932242 77309411328 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 153451 (mod 262144): B = 45254782738 (mod 77309411328), clock 33, endpoint 2041066775 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨45254782738, 77309411328⟩, 33, [], 33⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45254782738 77309411328 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 153717 (mod 262144): B = 45333229330 (mod 77309411328), clock 33, endpoint 227178317 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨45333229330, 77309411328⟩, 33, [], 33⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45333229330 77309411328 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 153964 (mod 262144): B = 45406072594 (mod 77309411328), clock 33, endpoint 227543357 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨45406072594, 77309411328⟩, 33, [], 33⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45406072594 77309411328 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 154447 (mod 262144): B = 45548515090 (mod 77309411328), clock 33, endpoint 2054314595 + 3486784401 z. -/
def route538 : Chain :=
  ⟨⟨45548515090, 77309411328⟩, 33, [], 33⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45548515090 77309411328 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 154564 (mod 262144): B = 45583019794 (mod 77309411328), clock 33, endpoint 228430091 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨45583019794, 77309411328⟩, 33, [], 33⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45583019794 77309411328 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 154621 (mod 262144): B = 45599829778 (mod 77309411328), clock 33, endpoint 228514331 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨45599829778, 77309411328⟩, 33, [], 33⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45599829778 77309411328 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 154695 (mod 262144): B = 45621653266 (mod 77309411328), clock 33, endpoint 6172839758 + 10460353203 z. -/
def route541 : Chain :=
  ⟨⟨45621653266, 77309411328⟩, 33, [], 33⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45621653266 77309411328 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 155851 (mod 262144): B = 45962571538 (mod 77309411328), clock 33, endpoint 690996413 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨45962571538, 77309411328⟩, 33, [], 33⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45962571538 77309411328 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 155943 (mod 262144): B = 45989703442 (mod 77309411328), clock 33, endpoint 230468105 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨45989703442, 77309411328⟩, 33, [], 33⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45989703442 77309411328 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 156229 (mod 262144): B = 46074048274 (mod 77309411328), clock 33, endpoint 230890781 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨46074048274, 77309411328⟩, 33, [], 33⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46074048274 77309411328 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 156241 (mod 262144): B = 46077587218 (mod 77309411328), clock 33, endpoint 692725547 + 1162261467 z. -/
def route545 : Chain :=
  ⟨⟨46077587218, 77309411328⟩, 33, [], 33⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46077587218 77309411328 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 156359 (mod 262144): B = 46112386834 (mod 77309411328), clock 33, endpoint 77027636 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨46112386834, 77309411328⟩, 33, [], 33⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46112386834 77309411328 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 156543 (mod 262144): B = 46166650642 (mod 77309411328), clock 33, endpoint 231354839 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨46166650642, 77309411328⟩, 33, [], 33⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46166650642 77309411328 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 156655 (mod 262144): B = 46199680786 (mod 77309411328), clock 33, endpoint 694561088 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨46199680786, 77309411328⟩, 33, [], 33⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46199680786 77309411328 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 157223 (mod 262144): B = 46367190802 (mod 77309411328), clock 33, endpoint 232359806 + 387420489 z. -/
def route549 : Chain :=
  ⟨⟨46367190802, 77309411328⟩, 33, [], 33⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46367190802 77309411328 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 157732 (mod 262144): B = 46517301010 (mod 77309411328), clock 33, endpoint 233112053 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨46517301010, 77309411328⟩, 33, [], 33⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46517301010 77309411328 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 157924 (mod 262144): B = 46573924114 (mod 77309411328), clock 33, endpoint 77798603 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨46573924114, 77309411328⟩, 33, [], 33⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46573924114 77309411328 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 158596 (mod 262144): B = 46772104978 (mod 77309411328), clock 33, endpoint 6328501670 + 10460353203 z. -/
def route552 : Chain :=
  ⟨⟨46772104978, 77309411328⟩, 33, [], 33⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46772104978 77309411328 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 159005 (mod 262144): B = 46892723986 (mod 77309411328), clock 33, endpoint 704980226 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨46892723986, 77309411328⟩, 33, [], 33⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46892723986 77309411328 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 159227 (mod 262144): B = 46958194450 (mod 77309411328), clock 33, endpoint 78440501 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨46958194450, 77309411328⟩, 33, [], 33⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46958194450 77309411328 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 159449 (mod 262144): B = 47023664914 (mod 77309411328), clock 33, endpoint 235649594 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨47023664914, 77309411328⟩, 33, [], 33⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47023664914 77309411328 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 159711 (mod 262144): B = 47100931858 (mod 77309411328), clock 33, endpoint 236036801 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨47100931858, 77309411328⟩, 33, [], 33⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47100931858 77309411328 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 159903 (mod 262144): B = 47157554962 (mod 77309411328), clock 33, endpoint 78773519 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨47157554962, 77309411328⟩, 33, [], 33⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47157554962 77309411328 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 160575 (mod 262144): B = 47355735826 (mod 77309411328), clock 33, endpoint 6407469866 + 10460353203 z. -/
def route558 : Chain :=
  ⟨⟨47355735826, 77309411328⟩, 33, [], 33⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47355735826 77309411328 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 160807 (mod 262144): B = 47424155410 (mod 77309411328), clock 33, endpoint 79218857 + 129140163 z. -/
def route559 : Chain :=
  ⟨⟨47424155410, 77309411328⟩, 33, [], 33⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47424155410 77309411328 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 160919 (mod 262144): B = 47457185554 (mod 77309411328), clock 33, endpoint 237822095 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨47457185554, 77309411328⟩, 33, [], 33⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47457185554 77309411328 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 161251 (mod 262144): B = 47555096338 (mod 77309411328), clock 33, endpoint 238312754 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨47555096338, 77309411328⟩, 33, [], 33⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47555096338 77309411328 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 161369 (mod 262144): B = 47589895954 (mod 77309411328), clock 33, endpoint 715461437 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨47589895954, 77309411328⟩, 33, [], 33⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47589895954 77309411328 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 161901 (mod 262144): B = 47746789138 (mod 77309411328), clock 33, endpoint 79757795 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨47746789138, 77309411328⟩, 33, [], 33⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47746789138 77309411328 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 162524 (mod 262144): B = 47930519314 (mod 77309411328), clock 33, endpoint 80064704 + 129140163 z. -/
def route564 : Chain :=
  ⟨⟨47930519314, 77309411328⟩, 33, [], 33⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47930519314 77309411328 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 162725 (mod 262144): B = 47989796626 (mod 77309411328), clock 33, endpoint 721473500 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨47989796626, 77309411328⟩, 33, [], 33⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47989796626 77309411328 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 163669 (mod 262144): B = 48268193554 (mod 77309411328), clock 33, endpoint 241886297 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨48268193554, 77309411328⟩, 33, [], 33⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48268193554 77309411328 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 163693 (mod 262144): B = 48275271442 (mod 77309411328), clock 33, endpoint 241921766 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨48275271442, 77309411328⟩, 33, [], 33⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48275271442 77309411328 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 163705 (mod 262144): B = 48278810386 (mod 77309411328), clock 33, endpoint 725818502 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨48278810386, 77309411328⟩, 33, [], 33⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48278810386 77309411328 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 164235 (mod 262144): B = 48435113746 (mod 77309411328), clock 33, endpoint 242722784 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨48435113746, 77309411328⟩, 33, [], 33⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48435113746 77309411328 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 164303 (mod 262144): B = 48455167762 (mod 77309411328), clock 33, endpoint 728469839 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨48455167762, 77309411328⟩, 33, [], 33⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48455167762 77309411328 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 164692 (mod 262144): B = 48569888530 (mod 77309411328), clock 33, endpoint 243398180 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨48569888530, 77309411328⟩, 33, [], 33⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48569888530 77309411328 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 164701 (mod 262144): B = 48572542738 (mod 77309411328), clock 33, endpoint 730234442 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨48572542738, 77309411328⟩, 33, [], 33⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48572542738 77309411328 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 164961 (mod 262144): B = 48649219858 (mod 77309411328), clock 33, endpoint 731387198 + 1162261467 z. -/
def route573 : Chain :=
  ⟨⟨48649219858, 77309411328⟩, 33, [], 33⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48649219858 77309411328 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 165859 (mod 262144): B = 48914050834 (mod 77309411328), clock 33, endpoint 81707627 + 129140163 z. -/
def route574 : Chain :=
  ⟨⟨48914050834, 77309411328⟩, 33, [], 33⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48914050834 77309411328 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 166607 (mod 262144): B = 49134645010 (mod 77309411328), clock 33, endpoint 738685028 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨49134645010, 77309411328⟩, 33, [], 33⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49134645010 77309411328 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 167175 (mod 262144): B = 49302155026 (mod 77309411328), clock 33, endpoint 247067786 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨49302155026, 77309411328⟩, 33, [], 33⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49302155026 77309411328 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 167300 (mod 262144): B = 49339019026 (mod 77309411328), clock 33, endpoint 741757565 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨49339019026, 77309411328⟩, 33, [], 33⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49339019026 77309411328 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 167661 (mod 262144): B = 49445482258 (mod 77309411328), clock 33, endpoint 743358122 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨49445482258, 77309411328⟩, 33, [], 33⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49445482258 77309411328 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 167819 (mod 262144): B = 49492078354 (mod 77309411328), clock 33, endpoint 82673183 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨49492078354, 77309411328⟩, 33, [], 33⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49492078354 77309411328 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 167951 (mod 262144): B = 49531006738 (mod 77309411328), clock 33, endpoint 2233931663 + 3486784401 z. -/
def route580 : Chain :=
  ⟨⟨49531006738, 77309411328⟩, 33, [], 33⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49531006738 77309411328 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 168267 (mod 262144): B = 49624198930 (mod 77309411328), clock 33, endpoint 746044931 + 1162261467 z. -/
def route581 : Chain :=
  ⟨⟨49624198930, 77309411328⟩, 33, [], 33⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49624198930 77309411328 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 168332 (mod 262144): B = 49643368210 (mod 77309411328), clock 33, endpoint 82925903 + 129140163 z. -/
def route582 : Chain :=
  ⟨⟨49643368210, 77309411328⟩, 33, [], 33⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49643368210 77309411328 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 168385 (mod 262144): B = 49658998546 (mod 77309411328), clock 33, endpoint 2239704308 + 3486784401 z. -/
def route583 : Chain :=
  ⟨⟨49658998546, 77309411328⟩, 33, [], 33⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49658998546 77309411328 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 168669 (mod 262144): B = 49742753554 (mod 77309411328), clock 33, endpoint 249275756 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨49742753554, 77309411328⟩, 33, [], 33⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49742753554 77309411328 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 169197 (mod 262144): B = 49898467090 (mod 77309411328), clock 33, endpoint 250056083 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨49898467090, 77309411328⟩, 33, [], 33⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49898467090 77309411328 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 169279 (mod 262144): B = 49922649874 (mod 77309411328), clock 33, endpoint 750531809 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨49922649874, 77309411328⟩, 33, [], 33⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49922649874 77309411328 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 169604 (mod 262144): B = 50018496274 (mod 77309411328), clock 33, endpoint 751972754 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨50018496274, 77309411328⟩, 33, [], 33⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50018496274 77309411328 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 169937 (mod 262144): B = 50116701970 (mod 77309411328), clock 33, endpoint 753449168 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨50116701970, 77309411328⟩, 33, [], 33⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50116701970 77309411328 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 170667 (mod 262144): B = 50331987730 (mod 77309411328), clock 33, endpoint 252228584 + 387420489 z. -/
def route589 : Chain :=
  ⟨⟨50331987730, 77309411328⟩, 33, [], 33⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50331987730 77309411328 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 170724 (mod 262144): B = 50348797714 (mod 77309411328), clock 33, endpoint 252312824 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨50348797714, 77309411328⟩, 33, [], 33⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50348797714 77309411328 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 171133 (mod 262144): B = 50469416722 (mod 77309411328), clock 33, endpoint 252917282 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨50469416722, 77309411328⟩, 33, [], 33⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50469416722 77309411328 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 171287 (mod 262144): B = 50514833170 (mod 77309411328), clock 33, endpoint 84381626 + 129140163 z. -/
def route592 : Chain :=
  ⟨⟨50514833170, 77309411328⟩, 33, [], 33⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50514833170 77309411328 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 171583 (mod 262144): B = 50602127122 (mod 77309411328), clock 33, endpoint 760746998 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨50602127122, 77309411328⟩, 33, [], 33⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50602127122 77309411328 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 171604 (mod 262144): B = 50608320274 (mod 77309411328), clock 33, endpoint 253613369 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨50608320274, 77309411328⟩, 33, [], 33⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50608320274 77309411328 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 172165 (mod 262144): B = 50773765906 (mod 77309411328), clock 33, endpoint 763327397 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨50773765906, 77309411328⟩, 33, [], 33⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50773765906 77309411328 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 172175 (mod 262144): B = 50776715026 (mod 77309411328), clock 33, endpoint 254457245 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨50776715026, 77309411328⟩, 33, [], 33⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50776715026 77309411328 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 172471 (mod 262144): B = 50864008978 (mod 77309411328), clock 33, endpoint 764684102 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨50864008978, 77309411328⟩, 33, [], 33⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50864008978 77309411328 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 172703 (mod 262144): B = 50932428562 (mod 77309411328), clock 33, endpoint 255237572 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨50932428562, 77309411328⟩, 33, [], 33⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50932428562 77309411328 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 172791 (mod 262144): B = 50958380818 (mod 77309411328), clock 33, endpoint 766102880 + 1162261467 z. -/
def route599 : Chain :=
  ⟨⟨50958380818, 77309411328⟩, 33, [], 33⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50958380818 77309411328 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 172871 (mod 262144): B = 50981973778 (mod 77309411328), clock 33, endpoint 85161953 + 129140163 z. -/
def route600 : Chain :=
  ⟨⟨50981973778, 77309411328⟩, 33, [], 33⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50981973778 77309411328 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 173941 (mod 262144): B = 51297529618 (mod 77309411328), clock 33, endpoint 771201605 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨51297529618, 77309411328⟩, 33, [], 33⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51297529618 77309411328 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 174173 (mod 262144): B = 51365949202 (mod 77309411328), clock 33, endpoint 257410073 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨51365949202, 77309411328⟩, 33, [], 33⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51365949202 77309411328 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 174351 (mod 262144): B = 51418443538 (mod 77309411328), clock 33, endpoint 2319058235 + 3486784401 z. -/
def route603 : Chain :=
  ⟨⟨51418443538, 77309411328⟩, 33, [], 33⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51418443538 77309411328 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 174375 (mod 262144): B = 51425521426 (mod 77309411328), clock 33, endpoint 773125823 + 1162261467 z. -/
def route604 : Chain :=
  ⟨⟨51425521426, 77309411328⟩, 33, [], 33⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51425521426 77309411328 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 174932 (mod 262144): B = 51589787410 (mod 77309411328), clock 33, endpoint 775595378 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨51589787410, 77309411328⟩, 33, [], 33⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51589787410 77309411328 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 175503 (mod 262144): B = 51758182162 (mod 77309411328), clock 33, endpoint 7003143056 + 10460353203 z. -/
def route606 : Chain :=
  ⟨⟨51758182162, 77309411328⟩, 33, [], 33⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51758182162 77309411328 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 175868 (mod 262144): B = 51865825042 (mod 77309411328), clock 33, endpoint 86638367 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨51865825042, 77309411328⟩, 33, [], 33⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51865825042 77309411328 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 176133 (mod 262144): B = 51943976722 (mod 77309411328), clock 33, endpoint 260306741 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨51943976722, 77309411328⟩, 33, [], 33⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51943976722 77309411328 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 176195 (mod 262144): B = 51962261266 (mod 77309411328), clock 33, endpoint 86799458 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨51962261266, 77309411328⟩, 33, [], 33⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51962261266 77309411328 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 176637 (mod 262144): B = 52092612370 (mod 77309411328), clock 33, endpoint 261051599 + 387420489 z. -/
def route610 : Chain :=
  ⟨⟨52092612370, 77309411328⟩, 33, [], 33⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52092612370 77309411328 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 176749 (mod 262144): B = 52125642514 (mod 77309411328), clock 33, endpoint 783651368 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨52125642514, 77309411328⟩, 33, [], 33⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52125642514 77309411328 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 176829 (mod 262144): B = 52149235474 (mod 77309411328), clock 33, endpoint 87111785 + 129140163 z. -/
def route612 : Chain :=
  ⟨⟨52149235474, 77309411328⟩, 33, [], 33⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52149235474 77309411328 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 177153 (mod 262144): B = 52244786962 (mod 77309411328), clock 33, endpoint 2356327712 + 3486784401 z. -/
def route613 : Chain :=
  ⟨⟨52244786962, 77309411328⟩, 33, [], 33⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52244786962 77309411328 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 177636 (mod 262144): B = 52387229458 (mod 77309411328), clock 33, endpoint 262528013 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨52387229458, 77309411328⟩, 33, [], 33⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52387229458 77309411328 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 177733 (mod 262144): B = 52415835922 (mod 77309411328), clock 33, endpoint 87557123 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨52415835922, 77309411328⟩, 33, [], 33⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52415835922 77309411328 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 177881 (mod 262144): B = 52459482898 (mod 77309411328), clock 33, endpoint 788670290 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨52459482898, 77309411328⟩, 33, [], 33⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52459482898 77309411328 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 178299 (mod 262144): B = 52582756114 (mod 77309411328), clock 33, endpoint 87835952 + 129140163 z. -/
def route617 : Chain :=
  ⟨⟨52582756114, 77309411328⟩, 33, [], 33⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52582756114 77309411328 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 178388 (mod 262144): B = 52609003282 (mod 77309411328), clock 33, endpoint 2372754485 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨52609003282, 77309411328⟩, 33, [], 33⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52609003282 77309411328 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 178621 (mod 262144): B = 52677717778 (mod 77309411328), clock 33, endpoint 263983736 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨52677717778, 77309411328⟩, 33, [], 33⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52677717778 77309411328 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 178679 (mod 262144): B = 52694822674 (mod 77309411328), clock 33, endpoint 88023152 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨52694822674, 77309411328⟩, 33, [], 33⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52694822674 77309411328 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 179237 (mod 262144): B = 52859383570 (mod 77309411328), clock 33, endpoint 794682353 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨52859383570, 77309411328⟩, 33, [], 33⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52859383570 77309411328 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 179577 (mod 262144): B = 52959653650 (mod 77309411328), clock 33, endpoint 265396601 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨52959653650, 77309411328⟩, 33, [], 33⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52959653650 77309411328 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 179615 (mod 262144): B = 52970860306 (mod 77309411328), clock 33, endpoint 265452761 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨52970860306, 77309411328⟩, 33, [], 33⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52970860306 77309411328 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 181109 (mod 262144): B = 53411458834 (mod 77309411328), clock 33, endpoint 267660731 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨53411458834, 77309411328⟩, 33, [], 33⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53411458834 77309411328 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 181220 (mod 262144): B = 53444194066 (mod 77309411328), clock 33, endpoint 89274926 + 129140163 z. -/
def route625 : Chain :=
  ⟨⟨53444194066, 77309411328⟩, 33, [], 33⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53444194066 77309411328 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 181637 (mod 262144): B = 53567172370 (mod 77309411328), clock 33, endpoint 268441058 + 387420489 z. -/
def route626 : Chain :=
  ⟨⟨53567172370, 77309411328⟩, 33, [], 33⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53567172370 77309411328 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 182103 (mod 262144): B = 53704601362 (mod 77309411328), clock 33, endpoint 269129756 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨53704601362, 77309411328⟩, 33, [], 33⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53704601362 77309411328 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 182251 (mod 262144): B = 53748248338 (mod 77309411328), clock 33, endpoint 2424136349 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨53748248338, 77309411328⟩, 33, [], 33⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53748248338 77309411328 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 182295 (mod 262144): B = 53761224466 (mod 77309411328), clock 33, endpoint 89804504 + 129140163 z. -/
def route629 : Chain :=
  ⟨⟨53761224466, 77309411328⟩, 33, [], 33⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53761224466 77309411328 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 182401 (mod 262144): B = 53792485138 (mod 77309411328), clock 33, endpoint 589549954682 + 847288609443 z. -/
def route630 : Chain :=
  ⟨⟨53792485138, 77309411328⟩, 33, [], 33⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53792485138 77309411328 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 183199 (mod 262144): B = 54027824914 (mod 77309411328), clock 33, endpoint 90249842 + 129140163 z. -/
def route631 : Chain :=
  ⟨⟨54027824914, 77309411328⟩, 33, [], 33⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54027824914 77309411328 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 183260 (mod 262144): B = 54045814546 (mod 77309411328), clock 33, endpoint 90279893 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨54045814546, 77309411328⟩, 33, [], 33⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54045814546 77309411328 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 184003 (mod 262144): B = 54264934162 (mod 77309411328), clock 33, endpoint 30215306 + 43046721 z. -/
def route633 : Chain :=
  ⟨⟨54264934162, 77309411328⟩, 33, [], 33⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54264934162 77309411328 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 184249 (mod 262144): B = 54337482514 (mod 77309411328), clock 33, endpoint 2450711801 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨54337482514, 77309411328⟩, 33, [], 33⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54337482514 77309411328 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 185143 (mod 262144): B = 54601133842 (mod 77309411328), clock 33, endpoint 273622547 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨54601133842, 77309411328⟩, 33, [], 33⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54601133842 77309411328 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 185197 (mod 262144): B = 54617059090 (mod 77309411328), clock 33, endpoint 91234118 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨54617059090, 77309411328⟩, 33, [], 33⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54617059090 77309411328 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 185799 (mod 262144): B = 54794596114 (mod 77309411328), clock 33, endpoint 274592045 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨54794596114, 77309411328⟩, 33, [], 33⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54794596114 77309411328 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 186085 (mod 262144): B = 54878940946 (mod 77309411328), clock 33, endpoint 275014721 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨54878940946, 77309411328⟩, 33, [], 33⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54878940946 77309411328 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 186205 (mod 262144): B = 54914330386 (mod 77309411328), clock 33, endpoint 825576203 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨54914330386, 77309411328⟩, 33, [], 33⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54914330386 77309411328 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 186251 (mod 262144): B = 54927896338 (mod 77309411328), clock 33, endpoint 275260052 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨54927896338, 77309411328⟩, 33, [], 33⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54927896338 77309411328 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 187719 (mod 262144): B = 55360827154 (mod 77309411328), clock 33, endpoint 832288790 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨55360827154, 77309411328⟩, 33, [], 33⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55360827154 77309411328 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 187855 (mod 262144): B = 55400935186 (mod 77309411328), clock 33, endpoint 2498675303 + 3486784401 z. -/
def route642 : Chain :=
  ⟨⟨55400935186, 77309411328⟩, 33, [], 33⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55400935186 77309411328 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 187905 (mod 262144): B = 55415680786 (mod 77309411328), clock 33, endpoint 7498021061 + 10460353203 z. -/
def route643 : Chain :=
  ⟨⟨55415680786, 77309411328⟩, 33, [], 33⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55415680786 77309411328 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 188207 (mod 262144): B = 55504744210 (mod 77309411328), clock 33, endpoint 2503357265 + 3486784401 z. -/
def route644 : Chain :=
  ⟨⟨55504744210, 77309411328⟩, 33, [], 33⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55504744210 77309411328 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 188573 (mod 262144): B = 55612682002 (mod 77309411328), clock 33, endpoint 278691716 + 387420489 z. -/
def route645 : Chain :=
  ⟨⟨55612682002, 77309411328⟩, 33, [], 33⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55612682002 77309411328 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 189063 (mod 262144): B = 55757188882 (mod 77309411328), clock 33, endpoint 279415883 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨55757188882, 77309411328⟩, 33, [], 33⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55757188882 77309411328 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 189519 (mod 262144): B = 55891668754 (mod 77309411328), clock 33, endpoint 2520808211 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨55891668754, 77309411328⟩, 33, [], 33⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55891668754 77309411328 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 189903 (mod 262144): B = 56004914962 (mod 77309411328), clock 33, endpoint 7577747417 + 10460353203 z. -/
def route648 : Chain :=
  ⟨⟨56004914962, 77309411328⟩, 33, [], 33⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56004914962 77309411328 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 190081 (mod 262144): B = 56057409298 (mod 77309411328), clock 33, endpoint 7584850163 + 10460353203 z. -/
def route649 : Chain :=
  ⟨⟨56057409298, 77309411328⟩, 33, [], 33⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56057409298 77309411328 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 190173 (mod 262144): B = 56084541202 (mod 77309411328), clock 33, endpoint 93685448 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨56084541202, 77309411328⟩, 33, [], 33⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56084541202 77309411328 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 190571 (mod 262144): B = 56201916178 (mod 77309411328), clock 33, endpoint 281644544 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨56201916178, 77309411328⟩, 33, [], 33⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56201916178 77309411328 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 190852 (mod 262144): B = 56284786450 (mod 77309411328), clock 33, endpoint 2538538481 + 3486784401 z. -/
def route652 : Chain :=
  ⟨⟨56284786450, 77309411328⟩, 33, [], 33⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56284786450 77309411328 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 191061 (mod 262144): B = 56346423058 (mod 77309411328), clock 33, endpoint 282368711 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨56346423058, 77309411328⟩, 33, [], 33⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56346423058 77309411328 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 191349 (mod 262144): B = 56431357714 (mod 77309411328), clock 33, endpoint 848383031 + 1162261467 z. -/
def route654 : Chain :=
  ⟨⟨56431357714, 77309411328⟩, 33, [], 33⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56431357714 77309411328 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 191375 (mod 262144): B = 56439025426 (mod 77309411328), clock 33, endpoint 282832769 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨56439025426, 77309411328⟩, 33, [], 33⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56439025426 77309411328 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 191489 (mod 262144): B = 56472645394 (mod 77309411328), clock 33, endpoint 2547011234 + 3486784401 z. -/
def route656 : Chain :=
  ⟨⟨56472645394, 77309411328⟩, 33, [], 33⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56472645394 77309411328 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 191589 (mod 262144): B = 56502136594 (mod 77309411328), clock 33, endpoint 283149038 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨56502136594, 77309411328⟩, 33, [], 33⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56502136594 77309411328 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 191677 (mod 262144): B = 56528088850 (mod 77309411328), clock 33, endpoint 849837278 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨56528088850, 77309411328⟩, 33, [], 33⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56528088850 77309411328 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 191700 (mod 262144): B = 56534871826 (mod 77309411328), clock 33, endpoint 94437695 + 129140163 z. -/
def route659 : Chain :=
  ⟨⟨56534871826, 77309411328⟩, 33, [], 33⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56534871826 77309411328 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 191713 (mod 262144): B = 56538705682 (mod 77309411328), clock 33, endpoint 2549990666 + 3486784401 z. -/
def route660 : Chain :=
  ⟨⟨56538705682, 77309411328⟩, 33, [], 33⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56538705682 77309411328 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 192017 (mod 262144): B = 56628358930 (mod 77309411328), clock 33, endpoint 283781576 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨56628358930, 77309411328⟩, 33, [], 33⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56628358930 77309411328 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 192337 (mod 262144): B = 56722730770 (mod 77309411328), clock 33, endpoint 852763502 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨56722730770, 77309411328⟩, 33, [], 33⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56722730770 77309411328 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 192532 (mod 262144): B = 56780238610 (mod 77309411328), clock 33, endpoint 94847564 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨56780238610, 77309411328⟩, 33, [], 33⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56780238610 77309411328 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 192831 (mod 262144): B = 56868417298 (mod 77309411328), clock 33, endpoint 2564861213 + 3486784401 z. -/
def route664 : Chain :=
  ⟨⟨56868417298, 77309411328⟩, 33, [], 33⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56868417298 77309411328 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 193309 (mod 262144): B = 57009385234 (mod 77309411328), clock 33, endpoint 857073035 + 1162261467 z. -/
def route665 : Chain :=
  ⟨⟨57009385234, 77309411328⟩, 33, [], 33⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57009385234 77309411328 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 193316 (mod 262144): B = 57011449618 (mod 77309411328), clock 33, endpoint 2571312215 + 3486784401 z. -/
def route666 : Chain :=
  ⟨⟨57011449618, 77309411328⟩, 33, [], 33⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57011449618 77309411328 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 193468 (mod 262144): B = 57056276242 (mod 77309411328), clock 33, endpoint 285925997 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨57056276242, 77309411328⟩, 33, [], 33⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57056276242 77309411328 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 193669 (mod 262144): B = 57115553554 (mod 77309411328), clock 33, endpoint 858669158 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨57115553554, 77309411328⟩, 33, [], 33⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57115553554 77309411328 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 194012 (mod 262144): B = 57216708370 (mod 77309411328), clock 33, endpoint 31858886 + 43046721 z. -/
def route669 : Chain :=
  ⟨⟨57216708370, 77309411328⟩, 33, [], 33⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57216708370 77309411328 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 194059 (mod 262144): B = 57230569234 (mod 77309411328), clock 33, endpoint 95599811 + 129140163 z. -/
def route670 : Chain :=
  ⟨⟨57230569234, 77309411328⟩, 33, [], 33⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57230569234 77309411328 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 194308 (mod 262144): B = 57304002322 (mod 77309411328), clock 33, endpoint 861502277 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨57304002322, 77309411328⟩, 33, [], 33⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57304002322 77309411328 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 195019 (mod 262144): B = 57513684754 (mod 77309411328), clock 33, endpoint 288218207 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨57513684754, 77309411328⟩, 33, [], 33⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57513684754 77309411328 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 195095 (mod 262144): B = 57536098066 (mod 77309411328), clock 33, endpoint 288330527 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨57536098066, 77309411328⟩, 33, [], 33⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57536098066 77309411328 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 195295 (mod 262144): B = 57595080466 (mod 77309411328), clock 33, endpoint 2597634947 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨57595080466, 77309411328⟩, 33, [], 33⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57595080466 77309411328 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 195540 (mod 262144): B = 57667333906 (mod 77309411328), clock 33, endpoint 866964566 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨57667333906, 77309411328⟩, 33, [], 33⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57667333906 77309411328 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 195975 (mod 262144): B = 57795620626 (mod 77309411328), clock 33, endpoint 289631072 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨57795620626, 77309411328⟩, 33, [], 33⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57795620626 77309411328 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 196287 (mod 262144): B = 57887633170 (mod 77309411328), clock 33, endpoint 870276521 + 1162261467 z. -/
def route677 : Chain :=
  ⟨⟨57887633170, 77309411328⟩, 33, [], 33⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57887633170 77309411328 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 196325 (mod 262144): B = 57898839826 (mod 77309411328), clock 33, endpoint 870445001 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨57898839826, 77309411328⟩, 33, [], 33⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57898839826 77309411328 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 196689 (mod 262144): B = 58006187794 (mod 77309411328), clock 33, endpoint 2616176576 + 3486784401 z. -/
def route679 : Chain :=
  ⟨⟨58006187794, 77309411328⟩, 33, [], 33⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58006187794 77309411328 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 196955 (mod 262144): B = 58084634386 (mod 77309411328), clock 33, endpoint 291079406 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨58084634386, 77309411328⟩, 33, [], 33⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58084634386 77309411328 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 197155 (mod 262144): B = 58143616786 (mod 77309411328), clock 33, endpoint 291374984 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨58143616786, 77309411328⟩, 33, [], 33⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58143616786 77309411328 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 197305 (mod 262144): B = 58187853586 (mod 77309411328), clock 33, endpoint 874790003 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨58187853586, 77309411328⟩, 33, [], 33⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58187853586 77309411328 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 197483 (mod 262144): B = 58240347922 (mod 77309411328), clock 33, endpoint 291859733 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨58240347922, 77309411328⟩, 33, [], 33⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58240347922 77309411328 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 197500 (mod 262144): B = 58245361426 (mod 77309411328), clock 33, endpoint 7880891132 + 10460353203 z. -/
def route684 : Chain :=
  ⟨⟨58245361426, 77309411328⟩, 33, [], 33⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58245361426 77309411328 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 197519 (mod 262144): B = 58250964754 (mod 77309411328), clock 33, endpoint 875738810 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨58250964754, 77309411328⟩, 33, [], 33⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58250964754 77309411328 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 197637 (mod 262144): B = 58285764370 (mod 77309411328), clock 33, endpoint 97362443 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨58285764370, 77309411328⟩, 33, [], 33⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58285764370 77309411328 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 198159 (mod 262144): B = 58439708434 (mod 77309411328), clock 33, endpoint 2635729085 + 3486784401 z. -/
def route687 : Chain :=
  ⟨⟨58439708434, 77309411328⟩, 33, [], 33⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58439708434 77309411328 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 198525 (mod 262144): B = 58547646226 (mod 77309411328), clock 33, endpoint 293399696 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨58547646226, 77309411328⟩, 33, [], 33⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58547646226 77309411328 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 198748 (mod 262144): B = 58613411602 (mod 77309411328), clock 33, endpoint 293729267 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨58613411602, 77309411328⟩, 33, [], 33⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58613411602 77309411328 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 198821 (mod 262144): B = 58634940178 (mod 77309411328), clock 33, endpoint 881511455 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨58634940178, 77309411328⟩, 33, [], 33⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58634940178 77309411328 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 199164 (mod 262144): B = 58736094994 (mod 77309411328), clock 33, endpoint 98114690 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨58736094994, 77309411328⟩, 33, [], 33⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58736094994 77309411328 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 199303 (mod 262144): B = 58777087762 (mod 77309411328), clock 33, endpoint 883648487 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨58777087762, 77309411328⟩, 33, [], 33⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58777087762 77309411328 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 199481 (mod 262144): B = 58829582098 (mod 77309411328), clock 33, endpoint 294812561 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨58829582098, 77309411328⟩, 33, [], 33⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58829582098 77309411328 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 199505 (mod 262144): B = 58836659986 (mod 77309411328), clock 33, endpoint 294848030 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨58836659986, 77309411328⟩, 33, [], 33⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58836659986 77309411328 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 199597 (mod 262144): B = 58863791890 (mod 77309411328), clock 33, endpoint 98327999 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨58863791890, 77309411328⟩, 33, [], 33⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58863791890 77309411328 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 200028 (mod 262144): B = 58990898962 (mod 77309411328), clock 33, endpoint 295620968 + 387420489 z. -/
def route696 : Chain :=
  ⟨⟨58990898962, 77309411328⟩, 33, [], 33⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58990898962 77309411328 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 200125 (mod 262144): B = 59019505426 (mod 77309411328), clock 33, endpoint 98588108 + 129140163 z. -/
def route697 : Chain :=
  ⟨⟨59019505426, 77309411328⟩, 33, [], 33⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59019505426 77309411328 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 200245 (mod 262144): B = 59054894866 (mod 77309411328), clock 33, endpoint 887825009 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨59054894866, 77309411328⟩, 33, [], 33⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59054894866 77309411328 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 200523 (mod 262144): B = 59136880402 (mod 77309411328), clock 33, endpoint 296352524 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨59136880402, 77309411328⟩, 33, [], 33⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59136880402 77309411328 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 201124 (mod 262144): B = 59314122514 (mod 77309411328), clock 33, endpoint 99080246 + 129140163 z. -/
def route700 : Chain :=
  ⟨⟨59314122514, 77309411328⟩, 33, [], 33⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59314122514 77309411328 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 201156 (mod 262144): B = 59323559698 (mod 77309411328), clock 33, endpoint 2675592263 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨59323559698, 77309411328⟩, 33, [], 33⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59323559698 77309411328 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 201181 (mod 262144): B = 59330932498 (mod 77309411328), clock 33, endpoint 99108326 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨59330932498, 77309411328⟩, 33, [], 33⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59330932498 77309411328 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 201263 (mod 262144): B = 59355115282 (mod 77309411328), clock 33, endpoint 892338491 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨59355115282, 77309411328⟩, 33, [], 33⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59355115282 77309411328 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 202007 (mod 262144): B = 59574529810 (mod 77309411328), clock 33, endpoint 298545716 + 387420489 z. -/
def route704 : Chain :=
  ⟨⟨59574529810, 77309411328⟩, 33, [], 33⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59574529810 77309411328 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 202293 (mod 262144): B = 59658874642 (mod 77309411328), clock 33, endpoint 2690715530 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨59658874642, 77309411328⟩, 33, [], 33⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59658874642 77309411328 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 202759 (mod 262144): B = 59796303634 (mod 77309411328), clock 33, endpoint 2696913812 + 3486784401 z. -/
def route706 : Chain :=
  ⟨⟨59796303634, 77309411328⟩, 33, [], 33⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59796303634 77309411328 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 203103 (mod 262144): B = 59897753362 (mod 77309411328), clock 33, endpoint 100055162 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨59897753362, 77309411328⟩, 33, [], 33⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59897753362 77309411328 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 203135 (mod 262144): B = 59907190546 (mod 77309411328), clock 33, endpoint 2701914995 + 3486784401 z. -/
def route708 : Chain :=
  ⟨⟨59907190546, 77309411328⟩, 33, [], 33⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59907190546 77309411328 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 203612 (mod 262144): B = 60047863570 (mod 77309411328), clock 33, endpoint 100305911 + 129140163 z. -/
def route709 : Chain :=
  ⟨⟨60047863570, 77309411328⟩, 33, [], 33⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60047863570 77309411328 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 203713 (mod 262144): B = 60077649682 (mod 77309411328), clock 33, endpoint 903200996 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨60077649682, 77309411328⟩, 33, [], 33⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60077649682 77309411328 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 203759 (mod 262144): B = 60091215634 (mod 77309411328), clock 33, endpoint 903404945 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨60091215634, 77309411328⟩, 33, [], 33⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60091215634 77309411328 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 204140 (mod 262144): B = 60203577106 (mod 77309411328), clock 33, endpoint 100566020 + 129140163 z. -/
def route712 : Chain :=
  ⟨⟨60203577106, 77309411328⟩, 33, [], 33⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60203577106 77309411328 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 204231 (mod 262144): B = 60230414098 (mod 77309411328), clock 33, endpoint 905497643 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨60230414098, 77309411328⟩, 33, [], 33⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60230414098 77309411328 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 204971 (mod 262144): B = 60448648978 (mod 77309411328), clock 33, endpoint 302926187 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨60448648978, 77309411328⟩, 33, [], 33⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60448648978 77309411328 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 205591 (mod 262144): B = 60631494418 (mod 77309411328), clock 33, endpoint 101280827 + 129140163 z. -/
def route715 : Chain :=
  ⟨⟨60631494418, 77309411328⟩, 33, [], 33⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60631494418 77309411328 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 206556 (mod 262144): B = 60916084498 (mod 77309411328), clock 33, endpoint 101756216 + 129140163 z. -/
def route716 : Chain :=
  ⟨⟨60916084498, 77309411328⟩, 33, [], 33⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60916084498 77309411328 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 206628 (mod 262144): B = 60937318162 (mod 77309411328), clock 33, endpoint 101791685 + 129140163 z. -/
def route717 : Chain :=
  ⟨⟨60937318162, 77309411328⟩, 33, [], 33⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60937318162 77309411328 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 208453 (mod 262144): B = 61475532562 (mod 77309411328), clock 33, endpoint 308072207 + 387420489 z. -/
def route718 : Chain :=
  ⟨⟨61475532562, 77309411328⟩, 33, [], 33⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61475532562 77309411328 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 208477 (mod 262144): B = 61482610450 (mod 77309411328), clock 33, endpoint 308107676 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨61482610450, 77309411328⟩, 33, [], 33⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61482610450 77309411328 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 208607 (mod 262144): B = 61520949010 (mod 77309411328), clock 33, endpoint 102766601 + 129140163 z. -/
def route720 : Chain :=
  ⟨⟨61520949010, 77309411328⟩, 33, [], 33⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61520949010 77309411328 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 208645 (mod 262144): B = 61532155666 (mod 77309411328), clock 33, endpoint 102785321 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨61532155666, 77309411328⟩, 33, [], 33⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61532155666 77309411328 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 208911 (mod 262144): B = 61610602258 (mod 77309411328), clock 33, endpoint 926247242 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨61610602258, 77309411328⟩, 33, [], 33⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61610602258 77309411328 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 208939 (mod 262144): B = 61618859794 (mod 77309411328), clock 33, endpoint 926371385 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨61618859794, 77309411328⟩, 33, [], 33⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61618859794 77309411328 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 209595 (mod 262144): B = 61812322066 (mod 77309411328), clock 33, endpoint 309759959 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨61812322066, 77309411328⟩, 33, [], 33⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61812322066 77309411328 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 209661 (mod 262144): B = 61831786258 (mod 77309411328), clock 33, endpoint 309857501 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨61831786258, 77309411328⟩, 33, [], 33⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61831786258 77309411328 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 209745 (mod 262144): B = 61856558866 (mod 77309411328), clock 33, endpoint 929944928 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨61856558866, 77309411328⟩, 33, [], 33⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61856558866 77309411328 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 210468 (mod 262144): B = 62069780242 (mod 77309411328), clock 33, endpoint 933150476 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨62069780242, 77309411328⟩, 33, [], 33⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62069780242 77309411328 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 210571 (mod 262144): B = 62100156178 (mod 77309411328), clock 33, endpoint 103734128 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨62100156178, 77309411328⟩, 33, [], 33⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62100156178 77309411328 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 211412 (mod 262144): B = 62348177170 (mod 77309411328), clock 33, endpoint 312445289 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨62348177170, 77309411328⟩, 33, [], 33⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62348177170 77309411328 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 211493 (mod 262144): B = 62372065042 (mod 77309411328), clock 33, endpoint 312564998 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨62372065042, 77309411328⟩, 33, [], 33⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62372065042 77309411328 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 212447 (mod 262144): B = 62653411090 (mod 77309411328), clock 33, endpoint 941924720 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨62653411090, 77309411328⟩, 33, [], 33⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62653411090 77309411328 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 213711 (mod 262144): B = 63026179858 (mod 77309411328), clock 33, endpoint 947528885 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨63026179858, 77309411328⟩, 33, [], 33⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63026179858 77309411328 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 213981 (mod 262144): B = 63105806098 (mod 77309411328), clock 33, endpoint 316241993 + 387420489 z. -/
def route733 : Chain :=
  ⟨⟨63105806098, 77309411328⟩, 33, [], 33⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63105806098 77309411328 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 214035 (mod 262144): B = 63121731346 (mod 77309411328), clock 33, endpoint 105440600 + 129140163 z. -/
def route734 : Chain :=
  ⟨⟨63121731346, 77309411328⟩, 33, [], 33⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63121731346 77309411328 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 214212 (mod 262144): B = 63173930770 (mod 77309411328), clock 33, endpoint 949750157 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨63173930770, 77309411328⟩, 33, [], 33⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63173930770 77309411328 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 214369 (mod 262144): B = 63220231954 (mod 77309411328), clock 33, endpoint 950446244 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨63220231954, 77309411328⟩, 33, [], 33⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63220231954 77309411328 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 215484 (mod 262144): B = 63549058834 (mod 77309411328), clock 33, endpoint 318463265 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨63549058834, 77309411328⟩, 33, [], 33⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63549058834 77309411328 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 215547 (mod 262144): B = 63567638290 (mod 77309411328), clock 33, endpoint 106185458 + 129140163 z. -/
def route738 : Chain :=
  ⟨⟨63567638290, 77309411328⟩, 33, [], 33⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63567638290 77309411328 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 215619 (mod 262144): B = 63588871954 (mod 77309411328), clock 33, endpoint 106220927 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨63588871954, 77309411328⟩, 33, [], 33⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63588871954 77309411328 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 215676 (mod 262144): B = 63605681938 (mod 77309411328), clock 33, endpoint 106249007 + 129140163 z. -/
def route740 : Chain :=
  ⟨⟨63605681938, 77309411328⟩, 33, [], 33⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63605681938 77309411328 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 215917 (mod 262144): B = 63676755730 (mod 77309411328), clock 33, endpoint 319103192 + 387420489 z. -/
def route741 : Chain :=
  ⟨⟨63676755730, 77309411328⟩, 33, [], 33⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63676755730 77309411328 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 215941 (mod 262144): B = 63683833618 (mod 77309411328), clock 33, endpoint 319138661 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨63683833618, 77309411328⟩, 33, [], 33⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63683833618 77309411328 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 215989 (mod 262144): B = 63697989394 (mod 77309411328), clock 33, endpoint 232703797853 + 282429536481 z. -/
def route743 : Chain :=
  ⟨⟨63697989394, 77309411328⟩, 33, [], 33⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63697989394 77309411328 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 216071 (mod 262144): B = 63722172178 (mod 77309411328), clock 33, endpoint 106443596 + 129140163 z. -/
def route744 : Chain :=
  ⟨⟨63722172178, 77309411328⟩, 33, [], 33⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63722172178 77309411328 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 216191 (mod 262144): B = 63757561618 (mod 77309411328), clock 33, endpoint 958524401 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨63757561618, 77309411328⟩, 33, [], 33⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63757561618 77309411328 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 216388 (mod 262144): B = 63815659282 (mod 77309411328), clock 33, endpoint 319799279 + 387420489 z. -/
def route746 : Chain :=
  ⟨⟨63815659282, 77309411328⟩, 33, [], 33⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63815659282 77309411328 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 216708 (mod 262144): B = 63910031122 (mod 77309411328), clock 33, endpoint 960816611 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨63910031122, 77309411328⟩, 33, [], 33⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63910031122 77309411328 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 217180 (mod 262144): B = 64049229586 (mod 77309411328), clock 33, endpoint 962909309 + 1162261467 z. -/
def route748 : Chain :=
  ⟨⟨64049229586, 77309411328⟩, 33, [], 33⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64049229586 77309411328 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 217444 (mod 262144): B = 64127086354 (mod 77309411328), clock 33, endpoint 321359933 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨64127086354, 77309411328⟩, 33, [], 33⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64127086354 77309411328 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 217687 (mod 262144): B = 64198749970 (mod 77309411328), clock 33, endpoint 2895471542 + 3486784401 z. -/
def route750 : Chain :=
  ⟨⟨64198749970, 77309411328⟩, 33, [], 33⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64198749970 77309411328 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 218367 (mod 262144): B = 64399290130 (mod 77309411328), clock 33, endpoint 322724027 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨64399290130, 77309411328⟩, 33, [], 33⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64399290130 77309411328 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 218687 (mod 262144): B = 64493661970 (mod 77309411328), clock 33, endpoint 969590855 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨64493661970, 77309411328⟩, 33, [], 33⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64493661970 77309411328 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 219423 (mod 262144): B = 64710717202 (mod 77309411328), clock 33, endpoint 324284681 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨64710717202, 77309411328⟩, 33, [], 33⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64710717202 77309411328 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 219556 (mod 262144): B = 64749940498 (mod 77309411328), clock 33, endpoint 324481241 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨64749940498, 77309411328⟩, 33, [], 33⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64749940498 77309411328 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 219911 (mod 262144): B = 64854634258 (mod 77309411328), clock 33, endpoint 975017675 + 1162261467 z. -/
def route755 : Chain :=
  ⟨⟨64854634258, 77309411328⟩, 33, [], 33⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64854634258 77309411328 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 220029 (mod 262144): B = 64889433874 (mod 77309411328), clock 33, endpoint 108393428 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨64889433874, 77309411328⟩, 33, [], 33⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64889433874 77309411328 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 220879 (mod 262144): B = 65140109074 (mod 77309411328), clock 33, endpoint 326436491 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨65140109074, 77309411328⟩, 33, [], 33⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65140109074 77309411328 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 220893 (mod 262144): B = 65144237842 (mod 77309411328), clock 33, endpoint 326457182 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨65144237842, 77309411328⟩, 33, [], 33⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65144237842 77309411328 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 220907 (mod 262144): B = 65148366610 (mod 77309411328), clock 33, endpoint 979433615 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨65148366610, 77309411328⟩, 33, [], 33⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65148366610 77309411328 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 221007 (mod 262144): B = 65177857810 (mod 77309411328), clock 33, endpoint 8818892840 + 10460353203 z. -/
def route760 : Chain :=
  ⟨⟨65177857810, 77309411328⟩, 33, [], 33⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65177857810 77309411328 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 221060 (mod 262144): B = 65193488146 (mod 77309411328), clock 33, endpoint 2940335903 + 3486784401 z. -/
def route761 : Chain :=
  ⟨⟨65193488146, 77309411328⟩, 33, [], 33⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65193488146 77309411328 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 221445 (mod 262144): B = 65307029266 (mod 77309411328), clock 33, endpoint 327272978 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨65307029266, 77309411328⟩, 33, [], 33⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65307029266 77309411328 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 221535 (mod 262144): B = 65333571346 (mod 77309411328), clock 33, endpoint 327405989 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨65333571346, 77309411328⟩, 33, [], 33⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65333571346 77309411328 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 222420 (mod 262144): B = 65594568466 (mod 77309411328), clock 33, endpoint 328713923 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨65594568466, 77309411328⟩, 33, [], 33⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65594568466 77309411328 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 223039 (mod 262144): B = 65777118994 (mod 77309411328), clock 33, endpoint 2966658635 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨65777118994, 77309411328⟩, 33, [], 33⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65777118994 77309411328 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 223417 (mod 262144): B = 65888595730 (mod 77309411328), clock 33, endpoint 990562142 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨65888595730, 77309411328⟩, 33, [], 33⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65888595730 77309411328 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 224209 (mod 262144): B = 66122166034 (mod 77309411328), clock 33, endpoint 331357871 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨66122166034, 77309411328⟩, 33, [], 33⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66122166034 77309411328 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 224477 (mod 262144): B = 66201202450 (mod 77309411328), clock 33, endpoint 110584649 + 129140163 z. -/
def route768 : Chain :=
  ⟨⟨66201202450, 77309411328⟩, 33, [], 33⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66201202450 77309411328 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 225495 (mod 262144): B = 66501422866 (mod 77309411328), clock 33, endpoint 111086147 + 129140163 z. -/
def route769 : Chain :=
  ⟨⟨66501422866, 77309411328⟩, 33, [], 33⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66501422866 77309411328 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 225893 (mod 262144): B = 66618797842 (mod 77309411328), clock 33, endpoint 333846641 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨66618797842, 77309411328⟩, 33, [], 33⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66618797842 77309411328 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 226004 (mod 262144): B = 66651533074 (mod 77309411328), clock 33, endpoint 111336896 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨66651533074, 77309411328⟩, 33, [], 33⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66651533074 77309411328 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 226137 (mod 262144): B = 66690756370 (mod 77309411328), clock 33, endpoint 111402416 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨66690756370, 77309411328⟩, 33, [], 33⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66690756370 77309411328 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 226299 (mod 262144): B = 66738532114 (mod 77309411328), clock 33, endpoint 37160741 + 43046721 z. -/
def route773 : Chain :=
  ⟨⟨66738532114, 77309411328⟩, 33, [], 33⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66738532114 77309411328 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 226340 (mod 262144): B = 66750623506 (mod 77309411328), clock 33, endpoint 334507259 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨66750623506, 77309411328⟩, 33, [], 33⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66750623506 77309411328 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 226421 (mod 262144): B = 66774511378 (mod 77309411328), clock 33, endpoint 334626968 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨66774511378, 77309411328⟩, 33, [], 33⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66774511378 77309411328 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 226475 (mod 262144): B = 66790436626 (mod 77309411328), clock 33, endpoint 111568925 + 129140163 z. -/
def route776 : Chain :=
  ⟨⟨66790436626, 77309411328⟩, 33, [], 33⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66790436626 77309411328 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 226817 (mod 262144): B = 66891296530 (mod 77309411328), clock 33, endpoint 1005636638 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨66891296530, 77309411328⟩, 33, [], 33⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66891296530 77309411328 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 226913 (mod 262144): B = 66919608082 (mod 77309411328), clock 33, endpoint 3018186812 + 3486784401 z. -/
def route778 : Chain :=
  ⟨⟨66919608082, 77309411328⟩, 33, [], 33⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66919608082 77309411328 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 226959 (mod 262144): B = 66933174034 (mod 77309411328), clock 33, endpoint 27169187933 + 31381059609 z. -/
def route779 : Chain :=
  ⟨⟨66933174034, 77309411328⟩, 33, [], 33⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66933174034 77309411328 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 226997 (mod 262144): B = 66944380690 (mod 77309411328), clock 33, endpoint 3019304099 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨66944380690, 77309411328⟩, 33, [], 33⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66944380690 77309411328 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 227311 (mod 262144): B = 67036983058 (mod 77309411328), clock 33, endpoint 3023480621 + 3486784401 z. -/
def route781 : Chain :=
  ⟨⟨67036983058, 77309411328⟩, 33, [], 33⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67036983058 77309411328 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 227339 (mod 262144): B = 67045240594 (mod 77309411328), clock 33, endpoint 335983673 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨67045240594, 77309411328⟩, 33, [], 33⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67045240594 77309411328 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 227375 (mod 262144): B = 67055857426 (mod 77309411328), clock 33, endpoint 1008110630 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨67055857426, 77309411328⟩, 33, [], 33⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67055857426 77309411328 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 227677 (mod 262144): B = 67144920850 (mod 77309411328), clock 33, endpoint 336483200 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨67144920850, 77309411328⟩, 33, [], 33⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67144920850 77309411328 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 228319 (mod 262144): B = 67334254354 (mod 77309411328), clock 33, endpoint 337432007 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨67334254354, 77309411328⟩, 33, [], 33⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67334254354 77309411328 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 228357 (mod 262144): B = 67345461010 (mod 77309411328), clock 33, endpoint 337488167 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨67345461010, 77309411328⟩, 33, [], 33⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67345461010 77309411328 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 228604 (mod 262144): B = 67418304274 (mod 77309411328), clock 33, endpoint 337853207 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨67418304274, 77309411328⟩, 33, [], 33⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67418304274 77309411328 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 228815 (mod 262144): B = 67480530706 (mod 77309411328), clock 33, endpoint 1014495122 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨67480530706, 77309411328⟩, 33, [], 33⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67480530706 77309411328 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 229020 (mod 262144): B = 67540987666 (mod 77309411328), clock 33, endpoint 112822670 + 129140163 z. -/
def route789 : Chain :=
  ⟨⟨67540987666, 77309411328⟩, 33, [], 33⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67540987666 77309411328 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 229077 (mod 262144): B = 67557797650 (mod 77309411328), clock 33, endpoint 112850750 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨67557797650, 77309411328⟩, 33, [], 33⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67557797650 77309411328 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 229561 (mod 262144): B = 67700535058 (mod 77309411328), clock 33, endpoint 3053407934 + 3486784401 z. -/
def route791 : Chain :=
  ⟨⟨67700535058, 77309411328⟩, 33, [], 33⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67700535058 77309411328 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 230353 (mod 262144): B = 67934105362 (mod 77309411328), clock 33, endpoint 1021314116 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨67934105362, 77309411328⟩, 33, [], 33⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67934105362 77309411328 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 230361 (mod 262144): B = 67936464658 (mod 77309411328), clock 33, endpoint 113483288 + 129140163 z. -/
def route793 : Chain :=
  ⟨⟨67936464658, 77309411328⟩, 33, [], 33⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67936464658 77309411328 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 230524 (mod 262144): B = 67984535314 (mod 77309411328), clock 33, endpoint 1022072276 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨67984535314, 77309411328⟩, 33, [], 33⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67984535314 77309411328 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 230845 (mod 262144): B = 68079202066 (mod 77309411328), clock 33, endpoint 341165162 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨68079202066, 77309411328⟩, 33, [], 33⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68079202066 77309411328 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 230999 (mod 262144): B = 68124618514 (mod 77309411328), clock 33, endpoint 113797586 + 129140163 z. -/
def route796 : Chain :=
  ⟨⟨68124618514, 77309411328⟩, 33, [], 33⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68124618514 77309411328 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 231037 (mod 262144): B = 68135825170 (mod 77309411328), clock 33, endpoint 113816306 + 129140163 z. -/
def route797 : Chain :=
  ⟨⟨68135825170, 77309411328⟩, 33, [], 33⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68135825170 77309411328 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 231119 (mod 262144): B = 68160007954 (mod 77309411328), clock 33, endpoint 1024710311 + 1162261467 z. -/
def route798 : Chain :=
  ⟨⟨68160007954, 77309411328⟩, 33, [], 33⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68160007954 77309411328 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 231183 (mod 262144): B = 68178882322 (mod 77309411328), clock 33, endpoint 341664689 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨68178882322, 77309411328⟩, 33, [], 33⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68178882322 77309411328 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 231709 (mod 262144): B = 68334006034 (mod 77309411328), clock 33, endpoint 9245935613 + 10460353203 z. -/
def route800 : Chain :=
  ⟨⟨68334006034, 77309411328⟩, 33, [], 33⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68334006034 77309411328 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 231812 (mod 262144): B = 68364381970 (mod 77309411328), clock 33, endpoint 1027782848 + 1162261467 z. -/
def route801 : Chain :=
  ⟨⟨68364381970, 77309411328⟩, 33, [], 33⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68364381970 77309411328 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 231941 (mod 262144): B = 68402425618 (mod 77309411328), clock 33, endpoint 114261644 + 129140163 z. -/
def route802 : Chain :=
  ⟨⟨68402425618, 77309411328⟩, 33, [], 33⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68402425618 77309411328 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 232501 (mod 262144): B = 68567576338 (mod 77309411328), clock 33, endpoint 3092512952 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨68567576338, 77309411328⟩, 33, [], 33⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68567576338 77309411328 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 232577 (mod 262144): B = 68589989650 (mod 77309411328), clock 33, endpoint 9280571483 + 10460353203 z. -/
def route804 : Chain :=
  ⟨⟨68589989650, 77309411328⟩, 33, [], 33⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68589989650 77309411328 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 233035 (mod 262144): B = 68725059346 (mod 77309411328), clock 33, endpoint 114800582 + 129140163 z. -/
def route805 : Chain :=
  ⟨⟨68725059346, 77309411328⟩, 33, [], 33⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68725059346 77309411328 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 233519 (mod 262144): B = 68867796754 (mod 77309411328), clock 33, endpoint 3106053398 + 3486784401 z. -/
def route806 : Chain :=
  ⟨⟨68867796754, 77309411328⟩, 33, [], 33⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68867796754 77309411328 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 233539 (mod 262144): B = 68873694994 (mod 77309411328), clock 33, endpoint 38349623 + 43046721 z. -/
def route807 : Chain :=
  ⟨⟨68873694994, 77309411328⟩, 33, [], 33⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68873694994 77309411328 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 233745 (mod 262144): B = 68934446866 (mod 77309411328), clock 33, endpoint 9327178289 + 10460353203 z. -/
def route808 : Chain :=
  ⟨⟨68934446866, 77309411328⟩, 33, [], 33⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68934446866 77309411328 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 233791 (mod 262144): B = 68948012818 (mod 77309411328), clock 33, endpoint 1036557092 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨68948012818, 77309411328⟩, 33, [], 33⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68948012818 77309411328 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 234023 (mod 262144): B = 69016432402 (mod 77309411328), clock 33, endpoint 345861902 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨69016432402, 77309411328⟩, 33, [], 33⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69016432402 77309411328 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 234827 (mod 262144): B = 69253541650 (mod 77309411328), clock 33, endpoint 347050127 + 387420489 z. -/
def route811 : Chain :=
  ⟨⟨69253541650, 77309411328⟩, 33, [], 33⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69253541650 77309411328 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 234839 (mod 262144): B = 69257080594 (mod 77309411328), clock 33, endpoint 1041203585 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨69257080594, 77309411328⟩, 33, [], 33⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69257080594 77309411328 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 235115 (mod 262144): B = 69338476306 (mod 77309411328), clock 33, endpoint 1042427279 + 1162261467 z. -/
def route813 : Chain :=
  ⟨⟨69338476306, 77309411328⟩, 33, [], 33⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69338476306 77309411328 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 235141 (mod 262144): B = 69346144018 (mod 77309411328), clock 33, endpoint 347514185 + 387420489 z. -/
def route814 : Chain :=
  ⟨⟨69346144018, 77309411328⟩, 33, [], 33⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69346144018 77309411328 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 235348 (mod 262144): B = 69407190802 (mod 77309411328), clock 33, endpoint 1043460326 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨69407190802, 77309411328⟩, 33, [], 33⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69407190802 77309411328 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 235617 (mod 262144): B = 69486522130 (mod 77309411328), clock 33, endpoint 3133958951 + 3486784401 z. -/
def route816 : Chain :=
  ⟨⟨69486522130, 77309411328⟩, 33, [], 33⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69486522130 77309411328 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 235783 (mod 262144): B = 69535477522 (mod 77309411328), clock 33, endpoint 348462992 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨69535477522, 77309411328⟩, 33, [], 33⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69535477522 77309411328 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 236121 (mod 262144): B = 69635157778 (mod 77309411328), clock 33, endpoint 3140662673 + 3486784401 z. -/
def route818 : Chain :=
  ⟨⟨69635157778, 77309411328⟩, 33, [], 33⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69635157778 77309411328 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 236373 (mod 262144): B = 69709475602 (mod 77309411328), clock 33, endpoint 349334948 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨69709475602, 77309411328⟩, 33, [], 33⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69709475602 77309411328 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 237348 (mod 262144): B = 69997014802 (mod 77309411328), clock 33, endpoint 350775893 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨69997014802, 77309411328⟩, 33, [], 33⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69997014802 77309411328 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 237665 (mod 262144): B = 70090501906 (mod 77309411328), clock 33, endpoint 9483598361 + 10460353203 z. -/
def route821 : Chain :=
  ⟨⟨70090501906, 77309411328⟩, 33, [], 33⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70090501906 77309411328 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 237805 (mod 262144): B = 70131789586 (mod 77309411328), clock 33, endpoint 351451289 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨70131789586, 77309411328⟩, 33, [], 33⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70131789586 77309411328 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 237967 (mod 262144): B = 70179565330 (mod 77309411328), clock 33, endpoint 3165216365 + 3486784401 z. -/
def route823 : Chain :=
  ⟨⟨70179565330, 77309411328⟩, 33, [], 33⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70179565330 77309411328 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 238415 (mod 262144): B = 70311685906 (mod 77309411328), clock 33, endpoint 1057058408 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨70311685906, 77309411328⟩, 33, [], 33⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70311685906 77309411328 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 238795 (mod 262144): B = 70423752466 (mod 77309411328), clock 33, endpoint 1058743205 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨70423752466, 77309411328⟩, 33, [], 33⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70423752466 77309411328 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 238915 (mod 262144): B = 70459141906 (mod 77309411328), clock 33, endpoint 117697250 + 129140163 z. -/
def route826 : Chain :=
  ⟨⟨70459141906, 77309411328⟩, 33, [], 33⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70459141906 77309411328 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 239029 (mod 262144): B = 70492761874 (mod 77309411328), clock 33, endpoint 3179342054 + 3486784401 z. -/
def route827 : Chain :=
  ⟨⟨70492761874, 77309411328⟩, 33, [], 33⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70492761874 77309411328 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 239327 (mod 262144): B = 70580645650 (mod 77309411328), clock 33, endpoint 353700641 + 387420489 z. -/
def route828 : Chain :=
  ⟨⟨70580645650, 77309411328⟩, 33, [], 33⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70580645650 77309411328 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 239351 (mod 262144): B = 70587723538 (mod 77309411328), clock 33, endpoint 353736110 + 387420489 z. -/
def route829 : Chain :=
  ⟨⟨70587723538, 77309411328⟩, 33, [], 33⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70587723538 77309411328 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 239803 (mod 262144): B = 70721023762 (mod 77309411328), clock 33, endpoint 354404117 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨70721023762, 77309411328⟩, 33, [], 33⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70721023762 77309411328 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 240065 (mod 262144): B = 70798290706 (mod 77309411328), clock 33, endpoint 3193121918 + 3486784401 z. -/
def route831 : Chain :=
  ⟨⟨70798290706, 77309411328⟩, 33, [], 33⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70798290706 77309411328 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 240260 (mod 262144): B = 70855798546 (mod 77309411328), clock 33, endpoint 3195715619 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨70855798546, 77309411328⟩, 33, [], 33⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70855798546 77309411328 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 240268 (mod 262144): B = 70858157842 (mod 77309411328), clock 33, endpoint 118363781 + 129140163 z. -/
def route833 : Chain :=
  ⟨⟨70858157842, 77309411328⟩, 33, [], 33⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70858157842 77309411328 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 240324 (mod 262144): B = 70874672914 (mod 77309411328), clock 33, endpoint 1065522296 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨70874672914, 77309411328⟩, 33, [], 33⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70874672914 77309411328 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 240331 (mod 262144): B = 70876737298 (mod 77309411328), clock 33, endpoint 355184444 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨70876737298, 77309411328⟩, 33, [], 33⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70876737298 77309411328 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 240413 (mod 262144): B = 70900920082 (mod 77309411328), clock 33, endpoint 1065916892 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨70900920082, 77309411328⟩, 33, [], 33⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70900920082 77309411328 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 240423 (mod 262144): B = 70903869202 (mod 77309411328), clock 33, endpoint 118440137 + 129140163 z. -/
def route837 : Chain :=
  ⟨⟨70903869202, 77309411328⟩, 33, [], 33⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70903869202 77309411328 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 240932 (mod 262144): B = 71053979410 (mod 77309411328), clock 33, endpoint 118690886 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨71053979410, 77309411328⟩, 33, [], 33⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71053979410 77309411328 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 240951 (mod 262144): B = 71059582738 (mod 77309411328), clock 33, endpoint 118700246 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨71059582738, 77309411328⟩, 33, [], 33⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71059582738 77309411328 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 241209 (mod 262144): B = 71135670034 (mod 77309411328), clock 33, endpoint 9625014884 + 10460353203 z. -/
def route840 : Chain :=
  ⟨⟨71135670034, 77309411328⟩, 33, [], 33⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71135670034 77309411328 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 241403 (mod 262144): B = 71192882962 (mod 77309411328), clock 33, endpoint 118922915 + 129140163 z. -/
def route841 : Chain :=
  ⟨⟨71192882962, 77309411328⟩, 33, [], 33⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71192882962 77309411328 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 241492 (mod 262144): B = 71219130130 (mod 77309411328), clock 33, endpoint 3212102486 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨71219130130, 77309411328⟩, 33, [], 33⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71219130130 77309411328 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 241815 (mod 262144): B = 71314386706 (mod 77309411328), clock 33, endpoint 357377636 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨71314386706, 77309411328⟩, 33, [], 33⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71314386706 77309411328 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 242239 (mod 262144): B = 71439429394 (mod 77309411328), clock 33, endpoint 3222038351 + 3486784401 z. -/
def route844 : Chain :=
  ⟨⟨71439429394, 77309411328⟩, 33, [], 33⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71439429394 77309411328 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 242303 (mod 262144): B = 71458303762 (mod 77309411328), clock 33, endpoint 1074296540 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨71458303762, 77309411328⟩, 33, [], 33⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71458303762 77309411328 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 242411 (mod 262144): B = 71490154258 (mod 77309411328), clock 33, endpoint 1074775376 + 1162261467 z. -/
def route846 : Chain :=
  ⟨⟨71490154258, 77309411328⟩, 33, [], 33⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71490154258 77309411328 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 242717 (mod 262144): B = 71580397330 (mod 77309411328), clock 33, endpoint 1076132081 + 1162261467 z. -/
def route847 : Chain :=
  ⟨⟨71580397330, 77309411328⟩, 33, [], 33⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71580397330 77309411328 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 242911 (mod 262144): B = 71637610258 (mod 77309411328), clock 33, endpoint 119665802 + 129140163 z. -/
def route848 : Chain :=
  ⟨⟨71637610258, 77309411328⟩, 33, [], 33⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71637610258 77309411328 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 243044 (mod 262144): B = 71676833554 (mod 77309411328), clock 33, endpoint 119731322 + 129140163 z. -/
def route849 : Chain :=
  ⟨⟨71676833554, 77309411328⟩, 33, [], 33⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71676833554 77309411328 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 243253 (mod 262144): B = 71738470162 (mod 77309411328), clock 33, endpoint 1078508531 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨71738470162, 77309411328⟩, 33, [], 33⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71738470162 77309411328 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 243837 (mod 262144): B = 71910698770 (mod 77309411328), clock 33, endpoint 360365933 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨71910698770, 77309411328⟩, 33, [], 33⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71910698770 77309411328 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 243925 (mod 262144): B = 71936651026 (mod 77309411328), clock 33, endpoint 1081487963 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨71936651026, 77309411328⟩, 33, [], 33⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71936651026 77309411328 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 243927 (mod 262144): B = 71937240850 (mod 77309411328), clock 33, endpoint 360498944 + 387420489 z. -/
def route853 : Chain :=
  ⟨⟨71937240850, 77309411328⟩, 33, [], 33⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71937240850 77309411328 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 243929 (mod 262144): B = 71937830674 (mod 77309411328), clock 33, endpoint 120167300 + 129140163 z. -/
def route854 : Chain :=
  ⟨⟨71937830674, 77309411328⟩, 33, [], 33⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71937830674 77309411328 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 244436 (mod 262144): B = 72087351058 (mod 77309411328), clock 33, endpoint 361251191 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨72087351058, 77309411328⟩, 33, [], 33⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72087351058 77309411328 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 244459 (mod 262144): B = 72094134034 (mod 77309411328), clock 33, endpoint 3251566631 + 3486784401 z. -/
def route856 : Chain :=
  ⟨⟨72094134034, 77309411328⟩, 33, [], 33⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72094134034 77309411328 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 244717 (mod 262144): B = 72170221330 (mod 77309411328), clock 33, endpoint 361666478 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨72170221330, 77309411328⟩, 33, [], 33⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72170221330 77309411328 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 244836 (mod 262144): B = 72205315858 (mod 77309411328), clock 33, endpoint 361842347 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨72205315858, 77309411328⟩, 33, [], 33⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72205315858 77309411328 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 245023 (mod 262144): B = 72260464402 (mod 77309411328), clock 33, endpoint 120706238 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨72260464402, 77309411328⟩, 33, [], 33⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72260464402 77309411328 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 245519 (mod 262144): B = 72406740754 (mod 77309411328), clock 33, endpoint 1088555240 + 1162261467 z. -/
def route860 : Chain :=
  ⟨⟨72406740754, 77309411328⟩, 33, [], 33⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72406740754 77309411328 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 246244 (mod 262144): B = 72620551954 (mod 77309411328), clock 33, endpoint 363923219 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨72620551954, 77309411328⟩, 33, [], 33⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72620551954 77309411328 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 246412 (mod 262144): B = 72670097170 (mod 77309411328), clock 33, endpoint 13487834 + 14348907 z. -/
def route862 : Chain :=
  ⟨⟨72670097170, 77309411328⟩, 33, [], 33⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72670097170 77309411328 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 246468 (mod 262144): B = 72686612242 (mod 77309411328), clock 33, endpoint 3278288396 + 3486784401 z. -/
def route863 : Chain :=
  ⟨⟨72686612242, 77309411328⟩, 33, [], 33⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72686612242 77309411328 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 246791 (mod 262144): B = 72781868818 (mod 77309411328), clock 33, endpoint 364731626 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨72781868818, 77309411328⟩, 33, [], 33⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72781868818 77309411328 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 246815 (mod 262144): B = 72788946706 (mod 77309411328), clock 33, endpoint 364767095 + 387420489 z. -/
def route865 : Chain :=
  ⟨⟨72788946706, 77309411328⟩, 33, [], 33⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72788946706 77309411328 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 247036 (mod 262144): B = 72854122258 (mod 77309411328), clock 33, endpoint 1095281129 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨72854122258, 77309411328⟩, 33, [], 33⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72854122258 77309411328 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 247883 (mod 262144): B = 73103912722 (mod 77309411328), clock 33, endpoint 1099036451 + 1162261467 z. -/
def route867 : Chain :=
  ⟨⟨73103912722, 77309411328⟩, 33, [], 33⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73103912722 77309411328 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 248045 (mod 262144): B = 73151688466 (mod 77309411328), clock 33, endpoint 1099754705 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨73151688466, 77309411328⟩, 33, [], 33⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73151688466 77309411328 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 248223 (mod 262144): B = 73204182802 (mod 77309411328), clock 33, endpoint 366847967 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨73204182802, 77309411328⟩, 33, [], 33⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73204182802 77309411328 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 248447 (mod 262144): B = 73270243090 (mod 77309411328), clock 33, endpoint 3304611128 + 3486784401 z. -/
def route870 : Chain :=
  ⟨⟨73270243090, 77309411328⟩, 33, [], 33⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73270243090 77309411328 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 248508 (mod 262144): B = 73288232722 (mod 77309411328), clock 33, endpoint 367269167 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨73288232722, 77309411328⟩, 33, [], 33⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73288232722 77309411328 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 248580 (mod 262144): B = 73309466386 (mod 77309411328), clock 33, endpoint 367375574 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨73309466386, 77309411328⟩, 33, [], 33⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73309466386 77309411328 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 249025 (mod 262144): B = 73440702226 (mod 77309411328), clock 33, endpoint 1104099707 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨73440702226, 77309411328⟩, 33, [], 33⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73440702226 77309411328 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 249433 (mod 262144): B = 73561026322 (mod 77309411328), clock 33, endpoint 122878739 + 129140163 z. -/
def route874 : Chain :=
  ⟨⟨73561026322, 77309411328⟩, 33, [], 33⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73561026322 77309411328 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 250375 (mod 262144): B = 73838833426 (mod 77309411328), clock 33, endpoint 123342797 + 129140163 z. -/
def route875 : Chain :=
  ⟨⟨73838833426, 77309411328⟩, 33, [], 33⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73838833426 77309411328 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 250559 (mod 262144): B = 73893097234 (mod 77309411328), clock 33, endpoint 370300322 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨73893097234, 77309411328⟩, 33, [], 33⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73893097234 77309411328 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 250711 (mod 262144): B = 73937923858 (mod 77309411328), clock 33, endpoint 370524962 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨73937923858, 77309411328⟩, 33, [], 33⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73937923858 77309411328 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 250749 (mod 262144): B = 73949130514 (mod 77309411328), clock 33, endpoint 370581122 + 387420489 z. -/
def route878 : Chain :=
  ⟨⟨73949130514, 77309411328⟩, 33, [], 33⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73949130514 77309411328 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 251501 (mod 262144): B = 74170904338 (mod 77309411328), clock 33, endpoint 3345232466 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨74170904338, 77309411328⟩, 33, [], 33⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74170904338 77309411328 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 251577 (mod 262144): B = 74193317650 (mod 77309411328), clock 33, endpoint 371804816 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨74193317650, 77309411328⟩, 33, [], 33⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74193317650 77309411328 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 252124 (mod 262144): B = 74354634514 (mod 77309411328), clock 33, endpoint 3353519009 + 3486784401 z. -/
def route881 : Chain :=
  ⟨⟨74354634514, 77309411328⟩, 33, [], 33⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74354634514 77309411328 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 252487 (mod 262144): B = 74461687570 (mod 77309411328), clock 33, endpoint 124383233 + 129140163 z. -/
def route882 : Chain :=
  ⟨⟨74461687570, 77309411328⟩, 33, [], 33⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74461687570 77309411328 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 252939 (mod 262144): B = 74594987794 (mod 77309411328), clock 33, endpoint 124605902 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨74594987794, 77309411328⟩, 33, [], 33⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74594987794 77309411328 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 253007 (mod 262144): B = 74615041810 (mod 77309411328), clock 33, endpoint 3365263808 + 3486784401 z. -/
def route884 : Chain :=
  ⟨⟨74615041810, 77309411328⟩, 33, [], 33⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74615041810 77309411328 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 254329 (mod 262144): B = 75004915474 (mod 77309411328), clock 33, endpoint 1127615924 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨75004915474, 77309411328⟩, 33, [], 33⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75004915474 77309411328 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 254333 (mod 262144): B = 75006095122 (mod 77309411328), clock 33, endpoint 125292629 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨75006095122, 77309411328⟩, 33, [], 33⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75006095122 77309411328 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 254724 (mod 262144): B = 75121405714 (mod 77309411328), clock 33, endpoint 1129367225 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨75121405714, 77309411328⟩, 33, [], 33⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75121405714 77309411328 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 255535 (mod 262144): B = 75360579346 (mod 77309411328), clock 33, endpoint 377654312 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨75360579346, 77309411328⟩, 33, [], 33⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75360579346 77309411328 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 255761 (mod 262144): B = 75427229458 (mod 77309411328), clock 33, endpoint 1133964947 + 1162261467 z. -/
def route889 : Chain :=
  ⟨⟨75427229458, 77309411328⟩, 33, [], 33⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75427229458 77309411328 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 255803 (mod 262144): B = 75439615762 (mod 77309411328), clock 33, endpoint 126016796 + 129140163 z. -/
def route890 : Chain :=
  ⟨⟨75439615762, 77309411328⟩, 33, [], 33⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75439615762 77309411328 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 256331 (mod 262144): B = 75595329298 (mod 77309411328), clock 33, endpoint 126276905 + 129140163 z. -/
def route891 : Chain :=
  ⟨⟨75595329298, 77309411328⟩, 33, [], 33⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75595329298 77309411328 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 256703 (mod 262144): B = 75705036562 (mod 77309411328), clock 33, endpoint 1138141469 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨75705036562, 77309411328⟩, 33, [], 33⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75705036562 77309411328 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 256711 (mod 262144): B = 75707395858 (mod 77309411328), clock 33, endpoint 126464105 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨75707395858, 77309411328⟩, 33, [], 33⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75707395858 77309411328 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 257195 (mod 262144): B = 75850133266 (mod 77309411328), clock 33, endpoint 380107613 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨75850133266, 77309411328⟩, 33, [], 33⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75850133266 77309411328 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 257387 (mod 262144): B = 75906756370 (mod 77309411328), clock 33, endpoint 126797123 + 129140163 z. -/
def route895 : Chain :=
  ⟨⟨75906756370, 77309411328⟩, 33, [], 33⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75906756370 77309411328 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 257721 (mod 262144): B = 76005256978 (mod 77309411328), clock 33, endpoint 1142654951 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨76005256978, 77309411328⟩, 33, [], 33⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76005256978 77309411328 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 258116 (mod 262144): B = 76121747218 (mod 77309411328), clock 33, endpoint 10299656270 + 10460353203 z. -/
def route897 : Chain :=
  ⟨⟨76121747218, 77309411328⟩, 33, [], 33⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76121747218 77309411328 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 258319 (mod 262144): B = 76181614354 (mod 77309411328), clock 33, endpoint 1145306288 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨76181614354, 77309411328⟩, 33, [], 33⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76181614354 77309411328 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 258855 (mod 262144): B = 76339687186 (mod 77309411328), clock 33, endpoint 382560914 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨76339687186, 77309411328⟩, 33, [], 33⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76339687186 77309411328 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 259255 (mod 262144): B = 76457651986 (mod 77309411328), clock 33, endpoint 383152070 + 387420489 z. -/
def route900 : Chain :=
  ⟨⟨76457651986, 77309411328⟩, 33, [], 33⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76457651986 77309411328 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 259364 (mod 262144): B = 76489797394 (mod 77309411328), clock 33, endpoint 383313161 + 387420489 z. -/
def route901 : Chain :=
  ⟨⟨76489797394, 77309411328⟩, 33, [], 33⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76489797394 77309411328 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 259719 (mod 262144): B = 76594491154 (mod 77309411328), clock 33, endpoint 1151513435 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨76594491154, 77309411328⟩, 33, [], 33⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76594491154 77309411328 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 260095 (mod 262144): B = 76705378066 (mod 77309411328), clock 33, endpoint 10378624466 + 10460353203 z. -/
def route903 : Chain :=
  ⟨⟨76705378066, 77309411328⟩, 33, [], 33⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76705378066 77309411328 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 260441 (mod 262144): B = 76807417618 (mod 77309411328), clock 33, endpoint 128301617 + 129140163 z. -/
def route904 : Chain :=
  ⟨⟨76807417618, 77309411328⟩, 33, [], 33⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76807417618 77309411328 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 260460 (mod 262144): B = 76813020946 (mod 77309411328), clock 33, endpoint 128310977 + 129140163 z. -/
def route905 : Chain :=
  ⟨⟨76813020946, 77309411328⟩, 33, [], 33⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76813020946 77309411328 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 260623 (mod 262144): B = 76861091602 (mod 77309411328), clock 33, endpoint 1155521477 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨76861091602, 77309411328⟩, 33, [], 33⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76861091602 77309411328 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 260748 (mod 262144): B = 76897955602 (mod 77309411328), clock 33, endpoint 42817619 + 43046721 z. -/
def route907 : Chain :=
  ⟨⟨76897955602, 77309411328⟩, 33, [], 33⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76897955602 77309411328 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 260855 (mod 262144): B = 76929511186 (mod 77309411328), clock 33, endpoint 128505566 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨76929511186, 77309411328⟩, 33, [], 33⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76929511186 77309411328 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 261189 (mod 262144): B = 77028011794 (mod 77309411328), clock 33, endpoint 1158030938 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨77028011794, 77309411328⟩, 33, [], 33⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77028011794 77309411328 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 261343 (mod 262144): B = 77073428242 (mod 77309411328), clock 33, endpoint 386237909 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨77073428242, 77309411328⟩, 33, [], 33⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77073428242 77309411328 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 261473 (mod 262144): B = 77111766802 (mod 77309411328), clock 33, endpoint 1159290101 + 1162261467 z. -/
def route911 : Chain :=
  ⟨⟨77111766802, 77309411328⟩, 33, [], 33⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77111766802 77309411328 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 261569 (mod 262144): B = 77140078354 (mod 77309411328), clock 33, endpoint 3479147201 + 3486784401 z. -/
def route912 : Chain :=
  ⟨⟨77140078354, 77309411328⟩, 33, [], 33⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77140078354 77309411328 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 261679 (mod 262144): B = 77172518674 (mod 77309411328), clock 33, endpoint 1160203439 + 1162261467 z. -/
def route913 : Chain :=
  ⟨⟨77172518674, 77309411328⟩, 33, [], 33⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77172518674 77309411328 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 261719 (mod 262144): B = 77184315154 (mod 77309411328), clock 33, endpoint 386793596 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨77184315154, 77309411328⟩, 33, [], 33⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77184315154 77309411328 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 261905 (mod 262144): B = 77239168786 (mod 77309411328), clock 33, endpoint 3483616349 + 3486784401 z. -/
def route915 : Chain :=
  ⟨⟨77239168786, 77309411328⟩, 33, [], 33⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77239168786 77309411328 :=
  path (face J) hinv route915 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9Depth18
