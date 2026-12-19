import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 18: 1531 merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(UnifiedMergedRow4, UnifiedMergedRow4Depth12, UnifiedMergedRow4Depth13,
UnifiedMergedRow4Depth14, UnifiedMergedRow4Depth15,
UnifiedMergedRow4Depth16, UnifiedMergedRow4Depth17); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 0, 70, 79, 285, 289, 295, 397, 543, 638, 674, 1018, 1189, 1698, 1807, 1822, 1962, 2073, 2207, 2374, 2445, 2541, 2845, 2938, 3115, 3267, 3297, 3314, 3545, 3561, 3728, 4052, 4161, 4180, 4253, 4263, 4986, 5162, 5609, 5614, 5728, 5920, 6020, 6214, 6334, 6478, 6716, 6749, 7106, 7464, 7531, 7553, 7749, 7880, 8098, 8217, 8382, 8435, 8478, 8514, 8576, 8584, 8630, 8761, 8887, 9105, 9154, 9665, 9838, 9984, 10041, 10195, 10196, 10255, 10407, 10624, 10996, 11501, 11532, 11665, 12090, 12096, 12267, 12509, 12567, 12569, 12729, 13063, 13247, 13568, 13625, 13685, 13728, 13794, 14020, 14309, 14510, 14665, 14696, 14765, 14803, 14885, 15042, 15285, 15394, 15826, 16235, 17036, 17066, 17129, 17438, 17537, 17659, 17773, 18000, 18434, 18521, 18653, 18656, 18704, 18770, 18886, 18904, 18996, 19069, 19332, 19527, 19546, 19560, 19638, 20075, 20090, 20100, 20645, 20702, 20770, 20879, 21051, 21625, 21845, 21995, 22160, 22267, 22331, 22612, 22887, 23082, 23171, 23233, 23237, 23442, 23474, 23522, 23710, 24033, 24043, 24308, 24517, 25076, 25213, 25397, 25570, 25609, 25782, 25898, 25924, 26087, 26101, 26553, 26555, 26593, 26645, 26857, 26927, 27024, 27026, 27193, 27205, 27368, 27470, 28101, 28418, 28764, 28905, 28940, 28948, 29017, 29170, 29237, 29288, 29349, 29761, 29856, 29888, 30099, 30530, 30603, 30827, 30849, 30869, 30900, 30976, 31336, 31397, 31428, 31553, 31554, 31577, 32002, 32057, 32130, 32189, 32240, 32806, 32885, 32984, 32989, 33258, 33765, 34000, 34437, 34551, 34566, 34863, 35584, 35797, 35882, 36334, 36404, 36752, 36786, 37088, 37434, 37506, 38010, 38057, 38333, 38425, 38440, 38509, 38519, 38617, 38786, 38800, 39174, 39236, 39521, 39549, 39937, 39952, 39989, 39994, 40004, 40078, 40207, 40404, 40429, 40782, 40826, 40852, 41029, 41069, 41669, 41952, 42252, 42261, 42360, 42477, 42980, 43289, 43371, 43546, 44063, 44212, 44275, 44288, 44446, 44461, 44617, 44725, 44740, 44980, 45073, 45120, 45141, 45303, 45422, 45458, 45755, 46005, 46356, 46366, 46440, 46533, 46549, 46873, 46877, 46887, 47006, 47177, 47221, 47756, 48009, 48377, 48414, 48419, 48685, 49037, 49410, 49589, 49716, 49760, 50207, 50371, 50398, 50491, 50704, 50810, 51021, 51340, 51474, 51549, 51671, 51680, 51833, 51887, 52153, 52271, 52312, 52669, 52953, 53241, 53545, 53644, 53728, 53881, 53904, 53945, 54018, 54164, 54227, 54356, 54470, 54599, 54622, 54756, 54808, 54825, 54901, 54932, 54974, 55074, 55522, 55629, 56281, 56958, 57067, 57288, 57326, 57513, 57556, 57610, 57695, 57847, 57865, 58274, 58371, 58409, 59026, 59663, 59668, 59898, 59982, 59993, 60219, 60459, 60610, 60762, 60832, 61482, 61566, 61691, 62194, 62267, 62425, 62443, 62722, 62823, 62827, 63157, 63423, 63507, 63554, 63731, 63784, 64346, 64360, 64543, 64573, 64745, 64882, 65245, 65557, 65808, 66323, 66344, 66386, 66629, 67176, 67461, 67471, 67866, 68288, 68421, 68646, 68748, 68832, 68873, 69249, 69279, 69377, 69793, 69896, 70073, 70275, 70473, 70638, 70749, 71337, 71531, 71539, 71730, 71805, 71824, 71871, 71977, 72089, 72216, 72693, 72893, 73356, 73402, 73579, 74021, 74131, 74407, 74581, 74640, 74769, 74862, 75092, 75181, 75186, 75332, 75393, 75449, 75501, 76410, 76658, 76674, 76805, 76841, 76857, 77160, 77195, 77274, 77371, 77989, 77999, 78023, 78213, 78598, 78722, 78837, 78841, 78877, 78993, 79003, 79453, 79688, 80308, 80666, 80693, 81118, 81143, 81230, 81330, 81356, 81438, 81595, 81697, 81874, 81979, 82000, 82060, 82218, 82623, 82741, 82778, 82809, 83154, 83293, 83665, 83668, 84143, 84269, 84549, 84624, 84767, 84773, 84778, 84925, 85076, 85528, 85682, 85697, 85716, 85799, 85842, 86137, 86176, 86248, 86738, 86752, 86838, 87182, 87261, 87778, 87809, 87878, 87925, 88102, 88246, 88281, 88660, 88736, 88829, 89134, 89568, 89697, 89838, 89849, 89925, 90084, 90206, 90242, 90260, 90377, 90543, 90561, 90650, 90694, 90757, 91109, 91333, 91634, 91641, 91982, 92281, 92288, 92533, 92575, 92740, 93013, 93203, 93294, 93317, 93655, 93689, 93821, 93921, 94045, 94738, 95009, 95053, 95182, 95910, 96173, 96317, 96346, 96485, 96799, 96937, 97096, 97146, 97703, 97716, 97769, 97893, 98158, 98179, 98502, 98722, 98729, 98859, 99552, 99666, 99706, 99752, 99970, 100306, 100361, 100415, 100519, 100599, 100667, 100696, 100990, 101051, 101193, 101823, 101845, 102018, 102077, 102110, 102130, 102551, 102760, 102787, 102874, 102876, 102877, 103001, 103396, 103933, 103962, 104164, 104239, 104664, 104666, 104690, 105003, 105134, 105170, 105489, 105601, 106068, 106245, 106261, 106352, 106589, 106645, 107086, 107113, 107251, 107668, 107886, 108185, 108221, 108397, 108521, 108640, 109128, 109301, 109437, 109485, 109504, 109753, 109934, 109996, 110224, 110383, 110408, 110619, 110676, 110733, 111086, 111170, 111538, 111730, 112009, 112087, 112634, 112953, 113050, 113088, 113624, 113673, 113709, 113951, 114063, 114334, 114577, 114613, 114857, 114959, 114965, 115257, 115422, 116107, 116161, 116203, 116402, 116608, 116670, 116877, 117007, 117574, 117725, 117730, 118137, 118186, 118463, 118763, 119380, 119553, 119646, 119986, 119990, 120061, 120095, 120171, 120233, 120290, 121065, 121075, 121122, 121403, 121490, 121641, 121838, 122144, 122529, 122557, 122753, 122814, 123496, 123625, 123923, 124229, 124285, 124677, 124681, 124946, 125038, 125152, 125266, 125400, 125593, 126016, 126045, 126056, 126066, 126173, 126340, 126354, 126473, 126481, 126613, 126658, 126735, 126994, 127058, 127169, 127429, 127560, 127625, 127733, 127756, 127938, 128460, 128685, 128961, 129053, 129394, 129408, 129505, 129551, 129733, 130237, 130333, 130347, 130351, 130369, 130626, 130742, 130789, 130960, 130978, 131009, 131316, 131487, 131520, 131522, 131622, 131631, 132141, 132257, 132733, 132857, 133011, 133106, 133509, 133520, 134305, 134431, 134541, 134557, 134622, 134637, 134700, 134709, 134749, 135538, 135677, 136553, 136797, 136942, 137005, 137461, 137858, 137919, 138078, 138553, 138872, 138967, 138984, 139271, 139392, 139509, 139793, 139844, 140069, 140289, 140478, 140574, 141401, 141941, 141986, 142101, 142111, 142362, 142490, 142885, 142906, 142942, 142958, 143186, 143586, 143981, 144017, 144393, 144450, 144551, 144820, 145088, 145090, 145202, 145383, 145389, 145446, 145493, 145774, 145888, 146017, 146209, 146733, 146863, 147081, 147785, 147877, 147882, 148143, 148294, 148448, 148494, 148506, 148562, 148781, 148865, 148919, 148984, 149891, 149918, 149933, 149954, 149970, 150183, 150273, 150855, 150913, 151221, 151326, 151353, 151616, 151787, 151954, 152106, 152385, 152670, 152704, 152761, 152949, 152975, 153029, 153134, 153189, 153401, 153408, 153757, 153800, 153857, 153929, 154017, 154427, 154537, 154685, 154718, 154772, 154810, 154985, 155758, 155870, 155922, 156280, 156307, 156421, 156778, 156987, 157382, 157737, 157943, 158289, 158395, 158493, 158503, 158735, 158810, 158945, 158973, 158993, 159061, 159189, 159250, 159289, 159304, 159927, 160041, 160472, 160685, 160701, 160728, 160922, 161241, 161376, 161394, 161439, 161557, 161792, 162449, 162795, 162810, 162962, 163203, 163490, 163493, 163674, 163817, 163885, 164754, 164879, 165295, 165394, 165401, 165829, 165843, 165845, 166071, 166622, 166802, 166928, 167034, 167237, 167313, 167380, 167689, 167877, 168122, 168221, 168821, 169256, 169347, 169461, 169592, 169822, 170050, 170145, 170177, 170261, 170269, 170882, 171032, 171208, 171257, 171265, 171547, 171842, 172191, 172309, 172529, 172575, 172665, 172697, 172819, 172871, 173273, 173307, 173421, 173474, 173765, 174040, 174117, 174255, 174289, 174306, 174567, 174684, 174777, 174808, 175581, 175748, 175789, 175801, 175873, 176114, 176829, 177041, 177157, 177164, 177377, 177427, 177493, 178602, 178714, 179089, 179215, 179341, 179358, 179652, 180226, 180241, 180669, 180678, 180711, 180724, 180895, 181077, 181160, 181298, 181358, 181634, 181726, 181805, 181867, 181927, 182141, 182241, 182373, 182649, 182866, 183047, 183337, 183389, 184393, 184520, 184577, 184621, 184628, 185122, 185278, 185373, 185409, 185747, 185775, 186066, 186091, 186729, 186786, 186789, 186895, 187141, 187690, 187742, 187970, 188011, 188370, 188517, 188703, 188811, 189045, 189160, 189253, 189274, 189365, 189597, 189705, 189772, 189981, 190024, 190049, 190214, 190259, 190277, 190558, 190725, 190729, 190853, 190993, 191104, 191232, 191250, 191648, 191700, 191853, 191969, 192092, 192345, 192543, 192666, 193346, 193384, 193608, 194017, 194045, 194178, 194193, 194421, 194472, 194580, 194605, 194754, 195047, 195253, 195263, 195642, 195866, 195912, 196137, 196213, 196229, 196343, 196624, 196717, 196738, 196743, 196757, 196837, 197129, 197173, 197190, 197248, 197413, 197509, 197545, 197679, 197700, 197790, 197794, 197899, 198185, 198541, 198675, 198706, 199211, 199221, 199564, 199586, 199594, 200282, 200495, 200542, 200685, 200738, 200848, 201019, 201121, 201717, 201798, 202074, 202094, 202487, 202618, 202654, 202676, 202727, 202825, 202853, 203179, 203482, 203501, 203552, 203733, 204067, 204069, 204073, 204122, 204425, 204478, 204500, 204654, 204857, 205370, 205404, 205520, 205675, 205781, 205970, 206097, 206445, 206622, 206669, 207245, 207418, 207465, 207552, 207801, 208133, 208206, 208493, 208577, 208669, 209053, 209121, 209438, 209664, 209666, 209801, 209963, 210118, 210136, 210191, 210404, 210533, 211016, 211085, 211552, 211666, 212113, 212382, 212416, 212473, 212505, 212553, 212606, 212628, 212741, 212906, 213029, 213182, 213402, 213531, 214363, 214430, 214439, 214484, 214514, 214601, 214630, 214837, 214929, 214963, 215624, 215741, 215776, 215847, 216019, 216057, 216299, 216333, 216864, 216972, 217022, 217130, 217449, 217506, 218031, 218201, 218287, 218901, 219130, 219322, 219333, 219561, 220194, 220205, 220585, 220898, 221033, 221060, 221161, 221271, 221445, 221837, 221978, 221992, 222270, 222277, 222289, 222507, 222973, 223046, 223386, 223483, 223597, 223624, 223919, 224026, 224328, 224415, 224466, 224531, 224913, 225109, 225498, 225679, 225817, 225874, 226036, 226142, 226465, 226514, 226537, 226631, 226970, 227041, 227042, 227127, 227130, 227344, 227456, 227493, 227615, 227650, 227774, 227796, 227817, 227831, 227908, 228098, 228535, 228968, 229004, 229025, 229405, 229534, 229857, 229891, 230284, 230850, 230877, 231402, 231669, 231720, 231963, 232058, 232106, 232402, 232577, 232807, 232836, 232884, 232925, 233019, 233154, 233487, 233663, 233768, 234229, 234354, 234381, 234489, 234733, 235061, 235397, 235562, 235567, 235923, 236191, 236197, 236356, 236432, 236884, 236930, 237437, 237445, 237812, 237843, 237902, 238016, 238062, 238239, 238441, 238514, 239334, 239485, 239581, 239807, 239841, 240147, 240277, 240295, 240318, 240390, 240426, 240505, 240670, 240802, 240941, 240964, 241332, 241408, 241517, 241957, 242055, 242759, 242836, 243049, 243258, 243290, 243501, 243987, 244005, 244105, 244333, 244370, 244378, 244384, 244527, 244553, 244603, 244608, 245085, 245144, 245480, 245642, 245672, 245778, 245803, 245810, 245940, 246141, 246155, 246251, 246386, 246421, 246641, 246878, 247305, 247402, 247436, 247454, 247887, 247890, 248057, 248336, 248902, 248914, 248929, 248965, 248986, 249024, 249319, 249438, 249641, 249695, 249793, 250154, 250270, 250475, 250490, 250513, 250813, 250816, 250830, 250941, 251225, 251229, 251284, 251360, 251753, 252139, 252202, 252224, 252283, 252585, 252864, 252887, 253354, 253377, 253480, 253827, 253837, 253913, 253999, 254112, 254317, 255096, 255211, 255354, 255417, 255663, 255762, 255892, 255925, 256160, 256279, 256344, 256450, 256659, 256845, 256897, 256959, 257506, 257525, 257690, 258029, 258389, 258408, 258522, 258693, 258843, 259774, 259812, 259842, 260254, 260279, 260294, 260741, 260757, 260761, 260837, 261648 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 28, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1531/262144 of row
parameter, pairwise disjoint, disjoint from depth <= 17 classes and
from mali's largest paid row-4 class `n = 239 (mod 256)` (excluded
largest subclasses: 21743, 39151, 44783, 134895, 184559, 222447, 240879). Ternary overlap not computed, no net
coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 0 (mod 262144): B = 6418 (mod 2415919104), clock 28, endpoint 344 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨6418, 2415919104⟩, 28, [], 28⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6418 2415919104 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 70 (mod 262144): B = 651538 (mod 2415919104), clock 28, endpoint 104483 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨651538, 2415919104⟩, 28, [], 28⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651538 2415919104 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 79 (mod 262144): B = 734482 (mod 2415919104), clock 28, endpoint 13088 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨734482, 2415919104⟩, 28, [], 28⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734482 2415919104 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 285 (mod 262144): B = 2632978 (mod 2415919104), clock 28, endpoint 140744 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨2632978, 2415919104⟩, 28, [], 28⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632978 2415919104 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 289 (mod 262144): B = 2669842 (mod 2415919104), clock 28, endpoint 428141 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨2669842, 2415919104⟩, 28, [], 28⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2669842 2415919104 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 295 (mod 262144): B = 2725138 (mod 2415919104), clock 28, endpoint 48557 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨2725138, 2415919104⟩, 28, [], 28⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2725138 2415919104 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 397 (mod 262144): B = 3665170 (mod 2415919104), clock 28, endpoint 587756 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨3665170, 2415919104⟩, 28, [], 28⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665170 2415919104 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 543 (mod 262144): B = 5010706 (mod 2415919104), clock 28, endpoint 89282 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨5010706, 2415919104⟩, 28, [], 28⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010706 2415919104 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 638 (mod 262144): B = 5886226 (mod 2415919104), clock 28, endpoint 314642 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨5886226, 2415919104⟩, 28, [], 28⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886226 2415919104 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 674 (mod 262144): B = 6218002 (mod 2415919104), clock 28, endpoint 997130 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨6218002, 2415919104⟩, 28, [], 28⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6218002 2415919104 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1018 (mod 262144): B = 9388306 (mod 2415919104), clock 28, endpoint 501842 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨9388306, 2415919104⟩, 28, [], 28⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9388306 2415919104 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1189 (mod 262144): B = 10964242 (mod 2415919104), clock 28, endpoint 586082 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨10964242, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10964242 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1698 (mod 262144): B = 15655186 (mod 2415919104), clock 28, endpoint 836831 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨15655186, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15655186 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1807 (mod 262144): B = 16659730 (mod 2415919104), clock 28, endpoint 98948 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨16659730, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16659730 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1822 (mod 262144): B = 16797970 (mod 2415919104), clock 28, endpoint 299306 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨16797970, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16797970 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1962 (mod 262144): B = 18088210 (mod 2415919104), clock 28, endpoint 2900654 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨18088210, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18088210 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2073 (mod 262144): B = 19111186 (mod 2415919104), clock 28, endpoint 3064700 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨19111186, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19111186 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2207 (mod 262144): B = 20346130 (mod 2415919104), clock 28, endpoint 1087580 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨20346130, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20346130 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2374 (mod 262144): B = 21885202 (mod 2415919104), clock 28, endpoint 1169849 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨21885202, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21885202 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2445 (mod 262144): B = 22539538 (mod 2415919104), clock 28, endpoint 401609 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨22539538, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22539538 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2541 (mod 262144): B = 23424274 (mod 2415919104), clock 28, endpoint 11269064 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨23424274, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23424274 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2845 (mod 262144): B = 26225938 (mod 2415919104), clock 28, endpoint 1401878 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨26225938, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26225938 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2938 (mod 262144): B = 27083026 (mod 2415919104), clock 28, endpoint 4343078 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨27083026, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27083026 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3115 (mod 262144): B = 28714258 (mod 2415919104), clock 28, endpoint 1534889 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨28714258, 2415919104⟩, 28, [], 28⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28714258 2415919104 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3267 (mod 262144): B = 30115090 (mod 2415919104), clock 28, endpoint 4829303 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨30115090, 2415919104⟩, 28, [], 28⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30115090 2415919104 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3297 (mod 262144): B = 30391570 (mod 2415919104), clock 28, endpoint 1624547 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨30391570, 2415919104⟩, 28, [], 28⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30391570 2415919104 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3314 (mod 262144): B = 30548242 (mod 2415919104), clock 28, endpoint 14696291 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨30548242, 2415919104⟩, 28, [], 28⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30548242 2415919104 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3545 (mod 262144): B = 32677138 (mod 2415919104), clock 28, endpoint 15720470 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨32677138, 2415919104⟩, 28, [], 28⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32677138 2415919104 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3561 (mod 262144): B = 32824594 (mod 2415919104), clock 28, endpoint 5263805 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨32824594, 2415919104⟩, 28, [], 28⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32824594 2415919104 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3728 (mod 262144): B = 34363666 (mod 2415919104), clock 28, endpoint 5510612 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨34363666, 2415919104⟩, 28, [], 28⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34363666 2415919104 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4052 (mod 262144): B = 37349650 (mod 2415919104), clock 28, endpoint 5989448 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨37349650, 2415919104⟩, 28, [], 28⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37349650 2415919104 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4161 (mod 262144): B = 38354194 (mod 2415919104), clock 28, endpoint 6150539 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨38354194, 2415919104⟩, 28, [], 28⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38354194 2415919104 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4180 (mod 262144): B = 38529298 (mod 2415919104), clock 28, endpoint 6178619 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨38529298, 2415919104⟩, 28, [], 28⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38529298 2415919104 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4253 (mod 262144): B = 39202066 (mod 2415919104), clock 28, endpoint 698501 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨39202066, 2415919104⟩, 28, [], 28⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39202066 2415919104 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4263 (mod 262144): B = 39294226 (mod 2415919104), clock 28, endpoint 2100431 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨39294226, 2415919104⟩, 28, [], 28⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39294226 2415919104 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4986 (mod 262144): B = 45957394 (mod 2415919104), clock 28, endpoint 818867 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨45957394, 2415919104⟩, 28, [], 28⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45957394 2415919104 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5162 (mod 262144): B = 47579410 (mod 2415919104), clock 28, endpoint 2543303 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨47579410, 2415919104⟩, 28, [], 28⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47579410 2415919104 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5609 (mod 262144): B = 51698962 (mod 2415919104), clock 28, endpoint 921170 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨51698962, 2415919104⟩, 28, [], 28⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51698962 2415919104 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5614 (mod 262144): B = 51745042 (mod 2415919104), clock 28, endpoint 2765972 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨51745042, 2415919104⟩, 28, [], 28⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51745042 2415919104 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5728 (mod 262144): B = 52795666 (mod 2415919104), clock 28, endpoint 2822132 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨52795666, 2415919104⟩, 28, [], 28⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52795666 2415919104 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5920 (mod 262144): B = 54565138 (mod 2415919104), clock 28, endpoint 8750150 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨54565138, 2415919104⟩, 28, [], 28⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54565138 2415919104 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6020 (mod 262144): B = 55486738 (mod 2415919104), clock 28, endpoint 8897939 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨55486738, 2415919104⟩, 28, [], 28⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55486738 2415919104 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6214 (mod 262144): B = 57274642 (mod 2415919104), clock 28, endpoint 27553952 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨57274642, 2415919104⟩, 28, [], 28⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57274642 2415919104 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6334 (mod 262144): B = 58380562 (mod 2415919104), clock 28, endpoint 9362000 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨58380562, 2415919104⟩, 28, [], 28⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58380562 2415919104 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6478 (mod 262144): B = 59707666 (mod 2415919104), clock 28, endpoint 9574814 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨59707666, 2415919104⟩, 28, [], 28⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59707666 2415919104 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6716 (mod 262144): B = 61901074 (mod 2415919104), clock 28, endpoint 9926552 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨61901074, 2415919104⟩, 28, [], 28⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61901074 2415919104 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6749 (mod 262144): B = 62205202 (mod 2415919104), clock 28, endpoint 1108370 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨62205202, 2415919104⟩, 28, [], 28⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62205202 2415919104 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7106 (mod 262144): B = 65495314 (mod 2415919104), clock 28, endpoint 10502930 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨65495314, 2415919104⟩, 28, [], 28⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65495314 2415919104 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7464 (mod 262144): B = 68794642 (mod 2415919104), clock 28, endpoint 3677339 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨68794642, 2415919104⟩, 28, [], 28⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68794642 2415919104 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7531 (mod 262144): B = 69412114 (mod 2415919104), clock 28, endpoint 1236782 + 43046721 z. -/
def route49 : Chain :=
  ⟨⟨69412114, 2415919104⟩, 28, [], 28⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69412114 2415919104 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7553 (mod 262144): B = 69614866 (mod 2415919104), clock 28, endpoint 11163548 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨69614866, 2415919104⟩, 28, [], 28⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69614866 2415919104 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7749 (mod 262144): B = 71421202 (mod 2415919104), clock 28, endpoint 3817739 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨71421202, 2415919104⟩, 28, [], 28⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71421202 2415919104 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7880 (mod 262144): B = 72628498 (mod 2415919104), clock 28, endpoint 11646818 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨72628498, 2415919104⟩, 28, [], 28⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72628498 2415919104 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8098 (mod 262144): B = 74637586 (mod 2415919104), clock 28, endpoint 35906996 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨74637586, 2415919104⟩, 28, [], 28⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74637586 2415919104 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8217 (mod 262144): B = 75734290 (mod 2415919104), clock 28, endpoint 36434603 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨75734290, 2415919104⟩, 28, [], 28⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75734290 2415919104 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8382 (mod 262144): B = 77254930 (mod 2415919104), clock 28, endpoint 1376525 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨77254930, 2415919104⟩, 28, [], 28⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77254930 2415919104 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 8435 (mod 262144): B = 77743378 (mod 2415919104), clock 28, endpoint 1385228 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨77743378, 2415919104⟩, 28, [], 28⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77743378 2415919104 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 8478 (mod 262144): B = 78139666 (mod 2415919104), clock 28, endpoint 37591796 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨78139666, 2415919104⟩, 28, [], 28⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78139666 2415919104 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 8514 (mod 262144): B = 78471442 (mod 2415919104), clock 28, endpoint 12583802 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨78471442, 2415919104⟩, 28, [], 28⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78471442 2415919104 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 8576 (mod 262144): B = 79042834 (mod 2415919104), clock 28, endpoint 12675431 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨79042834, 2415919104⟩, 28, [], 28⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79042834 2415919104 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 8584 (mod 262144): B = 79116562 (mod 2415919104), clock 28, endpoint 12687254 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨79116562, 2415919104⟩, 28, [], 28⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79116562 2415919104 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8630 (mod 262144): B = 79540498 (mod 2415919104), clock 28, endpoint 4251746 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨79540498, 2415919104⟩, 28, [], 28⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79540498 2415919104 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 8761 (mod 262144): B = 80747794 (mod 2415919104), clock 28, endpoint 12948842 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨80747794, 2415919104⟩, 28, [], 28⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80747794 2415919104 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 8887 (mod 262144): B = 81909010 (mod 2415919104), clock 28, endpoint 1459451 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨81909010, 2415919104⟩, 28, [], 28⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81909010 2415919104 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 9105 (mod 262144): B = 83918098 (mod 2415919104), clock 28, endpoint 4485746 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨83918098, 2415919104⟩, 28, [], 28⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83918098 2415919104 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 9154 (mod 262144): B = 84369682 (mod 2415919104), clock 28, endpoint 40588958 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨84369682, 2415919104⟩, 28, [], 28⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84369682 2415919104 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 9665 (mod 262144): B = 89079058 (mod 2415919104), clock 28, endpoint 14284856 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨89079058, 2415919104⟩, 28, [], 28⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89079058 2415919104 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 9838 (mod 262144): B = 90673426 (mod 2415919104), clock 28, endpoint 4846844 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨90673426, 2415919104⟩, 28, [], 28⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90673426 2415919104 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 9984 (mod 262144): B = 92018962 (mod 2415919104), clock 28, endpoint 14756303 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨92018962, 2415919104⟩, 28, [], 28⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92018962 2415919104 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 10041 (mod 262144): B = 92544274 (mod 2415919104), clock 28, endpoint 14840543 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨92544274, 2415919104⟩, 28, [], 28⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92544274 2415919104 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 10195 (mod 262144): B = 93963538 (mod 2415919104), clock 28, endpoint 5022713 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨93963538, 2415919104⟩, 28, [], 28⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93963538 2415919104 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 10196 (mod 262144): B = 93972754 (mod 2415919104), clock 28, endpoint 45208847 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨93972754, 2415919104⟩, 28, [], 28⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93972754 2415919104 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 10255 (mod 262144): B = 94516498 (mod 2415919104), clock 28, endpoint 1684091 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨94516498, 2415919104⟩, 28, [], 28⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94516498 2415919104 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 10407 (mod 262144): B = 95917330 (mod 2415919104), clock 28, endpoint 569684 + 14348907 z. -/
def route73 : Chain :=
  ⟨⟨95917330, 2415919104⟩, 28, [], 28⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95917330 2415919104 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 10624 (mod 262144): B = 97917202 (mod 2415919104), clock 28, endpoint 47106461 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨97917202, 2415919104⟩, 28, [], 28⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97917202 2415919104 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 10996 (mod 262144): B = 101345554 (mod 2415919104), clock 28, endpoint 16251929 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨101345554, 2415919104⟩, 28, [], 28⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101345554 2415919104 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 11501 (mod 262144): B = 105999634 (mod 2415919104), clock 28, endpoint 1888697 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨105999634, 2415919104⟩, 28, [], 28⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105999634 2415919104 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 11532 (mod 262144): B = 106285330 (mod 2415919104), clock 28, endpoint 5681360 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨106285330, 2415919104⟩, 28, [], 28⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106285330 2415919104 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 11665 (mod 262144): B = 107511058 (mod 2415919104), clock 28, endpoint 5746880 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨107511058, 2415919104⟩, 28, [], 28⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107511058 2415919104 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 12090 (mod 262144): B = 111427858 (mod 2415919104), clock 28, endpoint 17868743 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨111427858, 2415919104⟩, 28, [], 28⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111427858 2415919104 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 12096 (mod 262144): B = 111483154 (mod 2415919104), clock 28, endpoint 17877611 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨111483154, 2415919104⟩, 28, [], 28⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111483154 2415919104 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 12267 (mod 262144): B = 113059090 (mod 2415919104), clock 28, endpoint 18130331 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨113059090, 2415919104⟩, 28, [], 28⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113059090 2415919104 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 12509 (mod 262144): B = 115289362 (mod 2415919104), clock 28, endpoint 6162662 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨115289362, 2415919104⟩, 28, [], 28⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115289362 2415919104 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 12567 (mod 262144): B = 115823890 (mod 2415919104), clock 28, endpoint 18573698 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨115823890, 2415919104⟩, 28, [], 28⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115823890 2415919104 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 12569 (mod 262144): B = 115842322 (mod 2415919104), clock 28, endpoint 6192218 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨115842322, 2415919104⟩, 28, [], 28⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115842322 2415919104 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 12729 (mod 262144): B = 117316882 (mod 2415919104), clock 28, endpoint 6271040 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨117316882, 2415919104⟩, 28, [], 28⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117316882 2415919104 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 13063 (mod 262144): B = 120395026 (mod 2415919104), clock 28, endpoint 6435578 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨120395026, 2415919104⟩, 28, [], 28⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120395026 2415919104 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 13247 (mod 262144): B = 122090770 (mod 2415919104), clock 28, endpoint 19578665 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨122090770, 2415919104⟩, 28, [], 28⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122090770 2415919104 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 13568 (mod 262144): B = 125049106 (mod 2415919104), clock 28, endpoint 6684356 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨125049106, 2415919104⟩, 28, [], 28⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125049106 2415919104 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 13625 (mod 262144): B = 125574418 (mod 2415919104), clock 28, endpoint 6712436 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨125574418, 2415919104⟩, 28, [], 28⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125574418 2415919104 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 13685 (mod 262144): B = 126127378 (mod 2415919104), clock 28, endpoint 20225981 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨126127378, 2415919104⟩, 28, [], 28⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126127378 2415919104 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 13728 (mod 262144): B = 126523666 (mod 2415919104), clock 28, endpoint 20289530 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨126523666, 2415919104⟩, 28, [], 28⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126523666 2415919104 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 13794 (mod 262144): B = 127131922 (mod 2415919104), clock 28, endpoint 20387072 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨127131922, 2415919104⟩, 28, [], 28⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127131922 2415919104 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 14020 (mod 262144): B = 129214738 (mod 2415919104), clock 28, endpoint 6907025 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨129214738, 2415919104⟩, 28, [], 28⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129214738 2415919104 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 14309 (mod 262144): B = 131878162 (mod 2415919104), clock 28, endpoint 7049396 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨131878162, 2415919104⟩, 28, [], 28⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131878162 2415919104 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 14510 (mod 262144): B = 133730578 (mod 2415919104), clock 28, endpoint 7148414 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨133730578, 2415919104⟩, 28, [], 28⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133730578 2415919104 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 14665 (mod 262144): B = 135159058 (mod 2415919104), clock 28, endpoint 21674315 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨135159058, 2415919104⟩, 28, [], 28⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135159058 2415919104 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 14696 (mod 262144): B = 135444754 (mod 2415919104), clock 28, endpoint 65160389 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨135444754, 2415919104⟩, 28, [], 28⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135444754 2415919104 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 14765 (mod 262144): B = 136080658 (mod 2415919104), clock 28, endpoint 21822104 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨136080658, 2415919104⟩, 28, [], 28⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136080658 2415919104 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 14803 (mod 262144): B = 136430866 (mod 2415919104), clock 28, endpoint 21878264 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨136430866, 2415919104⟩, 28, [], 28⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136430866 2415919104 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 14885 (mod 262144): B = 137186578 (mod 2415919104), clock 28, endpoint 2444384 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨137186578, 2415919104⟩, 28, [], 28⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137186578 2415919104 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 15042 (mod 262144): B = 138633490 (mod 2415919104), clock 28, endpoint 7410494 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨138633490, 2415919104⟩, 28, [], 28⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138633490 2415919104 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 15285 (mod 262144): B = 140872978 (mod 2415919104), clock 28, endpoint 7530203 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨140872978, 2415919104⟩, 28, [], 28⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140872978 2415919104 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 15394 (mod 262144): B = 141877522 (mod 2415919104), clock 28, endpoint 2527967 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨141877522, 2415919104⟩, 28, [], 28⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141877522 2415919104 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 15826 (mod 262144): B = 145858834 (mod 2415919104), clock 28, endpoint 210511325 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨145858834, 2415919104⟩, 28, [], 28⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145858834 2415919104 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 16235 (mod 262144): B = 149628178 (mod 2415919104), clock 28, endpoint 7998203 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨149628178, 2415919104⟩, 28, [], 28⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149628178 2415919104 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 17036 (mod 262144): B = 157010194 (mod 2415919104), clock 28, endpoint 8392799 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨157010194, 2415919104⟩, 28, [], 28⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157010194 2415919104 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 17066 (mod 262144): B = 157286674 (mod 2415919104), clock 28, endpoint 25222733 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨157286674, 2415919104⟩, 28, [], 28⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157286674 2415919104 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 17129 (mod 262144): B = 157867282 (mod 2415919104), clock 28, endpoint 25315841 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨157867282, 2415919104⟩, 28, [], 28⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157867282 2415919104 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 17438 (mod 262144): B = 160715026 (mod 2415919104), clock 28, endpoint 2863613 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨160715026, 2415919104⟩, 28, [], 28⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160715026 2415919104 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 17537 (mod 262144): B = 161627410 (mod 2415919104), clock 28, endpoint 25918820 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨161627410, 2415919104⟩, 28, [], 28⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161627410 2415919104 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 17659 (mod 262144): B = 162751762 (mod 2415919104), clock 28, endpoint 8699708 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨162751762, 2415919104⟩, 28, [], 28⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162751762 2415919104 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 17773 (mod 262144): B = 163802386 (mod 2415919104), clock 28, endpoint 8755868 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨163802386, 2415919104⟩, 28, [], 28⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163802386 2415919104 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 18000 (mod 262144): B = 165894418 (mod 2415919104), clock 28, endpoint 2955899 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨165894418, 2415919104⟩, 28, [], 28⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165894418 2415919104 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 18434 (mod 262144): B = 169894162 (mod 2415919104), clock 28, endpoint 9081497 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨169894162, 2415919104⟩, 28, [], 28⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169894162 2415919104 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 18521 (mod 262144): B = 170695954 (mod 2415919104), clock 28, endpoint 82119197 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨170695954, 2415919104⟩, 28, [], 28⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170695954 2415919104 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 18653 (mod 262144): B = 171912466 (mod 2415919104), clock 28, endpoint 1021043 + 14348907 z. -/
def route116 : Chain :=
  ⟨⟨171912466, 2415919104⟩, 28, [], 28⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171912466 2415919104 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 18656 (mod 262144): B = 171940114 (mod 2415919104), clock 28, endpoint 27572582 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨171940114, 2415919104⟩, 28, [], 28⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171940114 2415919104 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 18704 (mod 262144): B = 172382482 (mod 2415919104), clock 28, endpoint 27643520 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨172382482, 2415919104⟩, 28, [], 28⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172382482 2415919104 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 18770 (mod 262144): B = 172990738 (mod 2415919104), clock 28, endpoint 27741062 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨172990738, 2415919104⟩, 28, [], 28⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172990738 2415919104 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 18886 (mod 262144): B = 174059794 (mod 2415919104), clock 28, endpoint 9304166 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨174059794, 2415919104⟩, 28, [], 28⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174059794 2415919104 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 18904 (mod 262144): B = 174225682 (mod 2415919104), clock 28, endpoint 27939098 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨174225682, 2415919104⟩, 28, [], 28⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174225682 2415919104 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 18996 (mod 262144): B = 175073554 (mod 2415919104), clock 28, endpoint 9358355 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨175073554, 2415919104⟩, 28, [], 28⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175073554 2415919104 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 19069 (mod 262144): B = 175746322 (mod 2415919104), clock 28, endpoint 9394319 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨175746322, 2415919104⟩, 28, [], 28⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175746322 2415919104 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 19332 (mod 262144): B = 178170130 (mod 2415919104), clock 28, endpoint 28571636 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨178170130, 2415919104⟩, 28, [], 28⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178170130 2415919104 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 19527 (mod 262144): B = 179967250 (mod 2415919104), clock 28, endpoint 3206648 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨179967250, 2415919104⟩, 28, [], 28⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179967250 2415919104 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 19546 (mod 262144): B = 180142354 (mod 2415919104), clock 28, endpoint 28887905 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨180142354, 2415919104⟩, 28, [], 28⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180142354 2415919104 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 19560 (mod 262144): B = 180271378 (mod 2415919104), clock 28, endpoint 28908596 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨180271378, 2415919104⟩, 28, [], 28⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180271378 2415919104 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 19638 (mod 262144): B = 180990226 (mod 2415919104), clock 28, endpoint 9674624 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨180990226, 2415919104⟩, 28, [], 28⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180990226 2415919104 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 20075 (mod 262144): B = 185017618 (mod 2415919104), clock 28, endpoint 9889904 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨185017618, 2415919104⟩, 28, [], 28⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185017618 2415919104 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 20090 (mod 262144): B = 185155858 (mod 2415919104), clock 28, endpoint 9897293 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨185155858, 2415919104⟩, 28, [], 28⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185155858 2415919104 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 20100 (mod 262144): B = 185248018 (mod 2415919104), clock 28, endpoint 89119970 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨185248018, 2415919104⟩, 28, [], 28⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185248018 2415919104 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 20645 (mod 262144): B = 190270738 (mod 2415919104), clock 28, endpoint 10170704 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨190270738, 2415919104⟩, 28, [], 28⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190270738 2415919104 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 20702 (mod 262144): B = 190796050 (mod 2415919104), clock 28, endpoint 30596348 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨190796050, 2415919104⟩, 28, [], 28⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190796050 2415919104 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 20770 (mod 262144): B = 191422738 (mod 2415919104), clock 28, endpoint 10232282 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨191422738, 2415919104⟩, 28, [], 28⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191422738 2415919104 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 20879 (mod 262144): B = 192427282 (mod 2415919104), clock 28, endpoint 3428660 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨192427282, 2415919104⟩, 28, [], 28⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192427282 2415919104 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 21051 (mod 262144): B = 194012434 (mod 2415919104), clock 28, endpoint 10370711 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨194012434, 2415919104⟩, 28, [], 28⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194012434 2415919104 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 21625 (mod 262144): B = 199302418 (mod 2415919104), clock 28, endpoint 31960442 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨199302418, 2415919104⟩, 28, [], 28⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199302418 2415919104 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 21845 (mod 262144): B = 201329938 (mod 2415919104), clock 28, endpoint 10761860 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨201329938, 2415919104⟩, 28, [], 28⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201329938 2415919104 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 21995 (mod 262144): B = 202712338 (mod 2415919104), clock 28, endpoint 32507264 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨202712338, 2415919104⟩, 28, [], 28⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202712338 2415919104 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 22160 (mod 262144): B = 204232978 (mod 2415919104), clock 28, endpoint 98253344 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨204232978, 2415919104⟩, 28, [], 28⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204232978 2415919104 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 22267 (mod 262144): B = 205219090 (mod 2415919104), clock 28, endpoint 32909249 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨205219090, 2415919104⟩, 28, [], 28⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205219090 2415919104 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 22331 (mod 262144): B = 205808914 (mod 2415919104), clock 28, endpoint 99011504 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨205808914, 2415919104⟩, 28, [], 28⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205808914 2415919104 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 22612 (mod 262144): B = 208398610 (mod 2415919104), clock 28, endpoint 100257365 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨208398610, 2415919104⟩, 28, [], 28⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208398610 2415919104 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 22887 (mod 262144): B = 210933010 (mod 2415919104), clock 28, endpoint 11275181 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨210933010, 2415919104⟩, 28, [], 28⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210933010 2415919104 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 23082 (mod 262144): B = 212730130 (mod 2415919104), clock 28, endpoint 3790415 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨212730130, 2415919104⟩, 28, [], 28⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212730130 2415919104 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 23171 (mod 262144): B = 213550354 (mod 2415919104), clock 28, endpoint 34245263 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨213550354, 2415919104⟩, 28, [], 28⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213550354 2415919104 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 23233 (mod 262144): B = 214121746 (mod 2415919104), clock 28, endpoint 309032030 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨214121746, 2415919104⟩, 28, [], 28⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214121746 2415919104 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 23237 (mod 262144): B = 214158610 (mod 2415919104), clock 28, endpoint 34342805 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨214158610, 2415919104⟩, 28, [], 28⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214158610 2415919104 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 23442 (mod 262144): B = 216047890 (mod 2415919104), clock 28, endpoint 34645772 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨216047890, 2415919104⟩, 28, [], 28⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216047890 2415919104 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 23474 (mod 262144): B = 216342802 (mod 2415919104), clock 28, endpoint 34693064 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨216342802, 2415919104⟩, 28, [], 28⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216342802 2415919104 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 23522 (mod 262144): B = 216785170 (mod 2415919104), clock 28, endpoint 34764005 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨216785170, 2415919104⟩, 28, [], 28⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216785170 2415919104 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 23710 (mod 262144): B = 218517778 (mod 2415919104), clock 28, endpoint 11680616 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨218517778, 2415919104⟩, 28, [], 28⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218517778 2415919104 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 24033 (mod 262144): B = 221494546 (mod 2415919104), clock 28, endpoint 11839736 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨221494546, 2415919104⟩, 28, [], 28⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221494546 2415919104 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 24043 (mod 262144): B = 221586706 (mod 2415919104), clock 28, endpoint 3948221 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨221586706, 2415919104⟩, 28, [], 28⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221586706 2415919104 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 24308 (mod 262144): B = 224028946 (mod 2415919104), clock 28, endpoint 35925626 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨224028946, 2415919104⟩, 28, [], 28⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224028946 2415919104 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 24517 (mod 262144): B = 225955090 (mod 2415919104), clock 28, endpoint 36234506 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨225955090, 2415919104⟩, 28, [], 28⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225955090 2415919104 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 25076 (mod 262144): B = 231106834 (mod 2415919104), clock 28, endpoint 111181940 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨231106834, 2415919104⟩, 28, [], 28⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231106834 2415919104 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 25213 (mod 262144): B = 232369426 (mod 2415919104), clock 28, endpoint 1380116 + 14348907 z. -/
def route158 : Chain :=
  ⟨⟨232369426, 2415919104⟩, 28, [], 28⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232369426 2415919104 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 25397 (mod 262144): B = 234065170 (mod 2415919104), clock 28, endpoint 12511685 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨234065170, 2415919104⟩, 28, [], 28⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234065170 2415919104 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 25570 (mod 262144): B = 235659538 (mod 2415919104), clock 28, endpoint 4198970 + 43046721 z. -/
def route160 : Chain :=
  ⟨⟨235659538, 2415919104⟩, 28, [], 28⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235659538 2415919104 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 25609 (mod 262144): B = 236018962 (mod 2415919104), clock 28, endpoint 113545091 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨236018962, 2415919104⟩, 28, [], 28⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236018962 2415919104 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 25782 (mod 262144): B = 237613330 (mod 2415919104), clock 28, endpoint 38104040 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨237613330, 2415919104⟩, 28, [], 28⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237613330 2415919104 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 25898 (mod 262144): B = 238682386 (mod 2415919104), clock 28, endpoint 12758492 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨238682386, 2415919104⟩, 28, [], 28⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238682386 2415919104 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 25924 (mod 262144): B = 238922002 (mod 2415919104), clock 28, endpoint 38313899 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨238922002, 2415919104⟩, 28, [], 28⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238922002 2415919104 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 26087 (mod 262144): B = 240424210 (mod 2415919104), clock 28, endpoint 4283867 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨240424210, 2415919104⟩, 28, [], 28⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240424210 2415919104 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 26101 (mod 262144): B = 240553234 (mod 2415919104), clock 28, endpoint 38575487 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨240553234, 2415919104⟩, 28, [], 28⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240553234 2415919104 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 26553 (mod 262144): B = 244718866 (mod 2415919104), clock 28, endpoint 39243494 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨244718866, 2415919104⟩, 28, [], 28⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244718866 2415919104 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 26555 (mod 262144): B = 244737298 (mod 2415919104), clock 28, endpoint 13082150 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨244737298, 2415919104⟩, 28, [], 28⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244737298 2415919104 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 26593 (mod 262144): B = 245087506 (mod 2415919104), clock 28, endpoint 13100870 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨245087506, 2415919104⟩, 28, [], 28⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245087506 2415919104 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 26645 (mod 262144): B = 245566738 (mod 2415919104), clock 28, endpoint 4375496 + 43046721 z. -/
def route170 : Chain :=
  ⟨⟨245566738, 2415919104⟩, 28, [], 28⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245566738 2415919104 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 26857 (mod 262144): B = 247520530 (mod 2415919104), clock 28, endpoint 39692774 + 387420489 z. -/
def route171 : Chain :=
  ⟨⟨247520530, 2415919104⟩, 28, [], 28⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247520530 2415919104 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 26927 (mod 262144): B = 248165650 (mod 2415919104), clock 28, endpoint 491312 + 4782969 z. -/
def route172 : Chain :=
  ⟨⟨248165650, 2415919104⟩, 28, [], 28⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248165650 2415919104 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 27024 (mod 262144): B = 249059602 (mod 2415919104), clock 28, endpoint 39939581 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨249059602, 2415919104⟩, 28, [], 28⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249059602 2415919104 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 27026 (mod 262144): B = 249078034 (mod 2415919104), clock 28, endpoint 13314179 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨249078034, 2415919104⟩, 28, [], 28⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249078034 2415919104 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 27193 (mod 262144): B = 250617106 (mod 2415919104), clock 28, endpoint 120568034 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨250617106, 2415919104⟩, 28, [], 28⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250617106 2415919104 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 27205 (mod 262144): B = 250727698 (mod 2415919104), clock 28, endpoint 13402361 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨250727698, 2415919104⟩, 28, [], 28⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250727698 2415919104 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 27368 (mod 262144): B = 252229906 (mod 2415919104), clock 28, endpoint 13482659 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨252229906, 2415919104⟩, 28, [], 28⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252229906 2415919104 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 27470 (mod 262144): B = 253169938 (mod 2415919104), clock 28, endpoint 40598720 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨253169938, 2415919104⟩, 28, [], 28⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253169938 2415919104 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 28101 (mod 262144): B = 258985234 (mod 2415919104), clock 28, endpoint 13843757 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨258985234, 2415919104⟩, 28, [], 28⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258985234 2415919104 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 28418 (mod 262144): B = 261906706 (mod 2415919104), clock 28, endpoint 41999762 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨261906706, 2415919104⟩, 28, [], 28⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261906706 2415919104 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 28764 (mod 262144): B = 265095442 (mod 2415919104), clock 28, endpoint 42511112 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨265095442, 2415919104⟩, 28, [], 28⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265095442 2415919104 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 28905 (mod 262144): B = 266394898 (mod 2415919104), clock 28, endpoint 4746611 + 43046721 z. -/
def route182 : Chain :=
  ⟨⟨266394898, 2415919104⟩, 28, [], 28⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266394898 2415919104 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 28940 (mod 262144): B = 266717458 (mod 2415919104), clock 28, endpoint 42771221 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨266717458, 2415919104⟩, 28, [], 28⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266717458 2415919104 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 28948 (mod 262144): B = 266791186 (mod 2415919104), clock 28, endpoint 14261015 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨266791186, 2415919104⟩, 28, [], 28⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266791186 2415919104 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 29017 (mod 262144): B = 267427090 (mod 2415919104), clock 28, endpoint 128655056 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨267427090, 2415919104⟩, 28, [], 28⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267427090 2415919104 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 29170 (mod 262144): B = 268837138 (mod 2415919104), clock 28, endpoint 388000226 + 3486784401 z. -/
def route186 : Chain :=
  ⟨⟨268837138, 2415919104⟩, 28, [], 28⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268837138 2415919104 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 29237 (mod 262144): B = 269454610 (mod 2415919104), clock 28, endpoint 14403386 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨269454610, 2415919104⟩, 28, [], 28⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269454610 2415919104 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 29288 (mod 262144): B = 269924626 (mod 2415919104), clock 28, endpoint 43285529 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨269924626, 2415919104⟩, 28, [], 28⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269924626 2415919104 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 29349 (mod 262144): B = 270486802 (mod 2415919104), clock 28, endpoint 43375682 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨270486802, 2415919104⟩, 28, [], 28⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270486802 2415919104 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 29761 (mod 262144): B = 274283794 (mod 2415919104), clock 28, endpoint 14661524 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨274283794, 2415919104⟩, 28, [], 28⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274283794 2415919104 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 29856 (mod 262144): B = 275159314 (mod 2415919104), clock 28, endpoint 14708324 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨275159314, 2415919104⟩, 28, [], 28⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275159314 2415919104 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 29888 (mod 262144): B = 275454226 (mod 2415919104), clock 28, endpoint 44172263 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨275454226, 2415919104⟩, 28, [], 28⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275454226 2415919104 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 30099 (mod 262144): B = 277398802 (mod 2415919104), clock 28, endpoint 14828033 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨277398802, 2415919104⟩, 28, [], 28⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277398802 2415919104 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 30530 (mod 262144): B = 281370898 (mod 2415919104), clock 28, endpoint 45121070 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨281370898, 2415919104⟩, 28, [], 28⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281370898 2415919104 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 30603 (mod 262144): B = 282043666 (mod 2415919104), clock 28, endpoint 5025440 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨282043666, 2415919104⟩, 28, [], 28⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282043666 2415919104 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 30827 (mod 262144): B = 284108050 (mod 2415919104), clock 28, endpoint 5062223 + 43046721 z. -/
def route196 : Chain :=
  ⟨⟨284108050, 2415919104⟩, 28, [], 28⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284108050 2415919104 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 30849 (mod 262144): B = 284310802 (mod 2415919104), clock 28, endpoint 45592517 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨284310802, 2415919104⟩, 28, [], 28⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284310802 2415919104 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 30869 (mod 262144): B = 284495122 (mod 2415919104), clock 28, endpoint 1689707 + 14348907 z. -/
def route198 : Chain :=
  ⟨⟨284495122, 2415919104⟩, 28, [], 28⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284495122 2415919104 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 30900 (mod 262144): B = 284780818 (mod 2415919104), clock 28, endpoint 45667889 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨284780818, 2415919104⟩, 28, [], 28⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284780818 2415919104 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 30976 (mod 262144): B = 285481234 (mod 2415919104), clock 28, endpoint 45780209 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨285481234, 2415919104⟩, 28, [], 28⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285481234 2415919104 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 31336 (mod 262144): B = 288798994 (mod 2415919104), clock 28, endpoint 5145806 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨288798994, 2415919104⟩, 28, [], 28⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288798994 2415919104 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 31397 (mod 262144): B = 289361170 (mod 2415919104), clock 28, endpoint 5155823 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨289361170, 2415919104⟩, 28, [], 28⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289361170 2415919104 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 31428 (mod 262144): B = 289646866 (mod 2415919104), clock 28, endpoint 46448216 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨289646866, 2415919104⟩, 28, [], 28⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289646866 2415919104 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 31553 (mod 262144): B = 290798866 (mod 2415919104), clock 28, endpoint 46632953 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨290798866, 2415919104⟩, 28, [], 28⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290798866 2415919104 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 31554 (mod 262144): B = 290808082 (mod 2415919104), clock 28, endpoint 15544811 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨290808082, 2415919104⟩, 28, [], 28⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290808082 2415919104 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 31577 (mod 262144): B = 291020050 (mod 2415919104), clock 28, endpoint 46668422 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨291020050, 2415919104⟩, 28, [], 28⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291020050 2415919104 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 32002 (mod 262144): B = 294936850 (mod 2415919104), clock 28, endpoint 15765509 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨294936850, 2415919104⟩, 28, [], 28⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294936850 2415919104 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 32057 (mod 262144): B = 295443730 (mod 2415919104), clock 28, endpoint 47377811 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨295443730, 2415919104⟩, 28, [], 28⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295443730 2415919104 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 32130 (mod 262144): B = 296116498 (mod 2415919104), clock 28, endpoint 5276189 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨296116498, 2415919104⟩, 28, [], 28⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296116498 2415919104 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 32189 (mod 262144): B = 296660242 (mod 2415919104), clock 28, endpoint 15857633 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨296660242, 2415919104⟩, 28, [], 28⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296660242 2415919104 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 32240 (mod 262144): B = 297130258 (mod 2415919104), clock 28, endpoint 5294252 + 43046721 z. -/
def route211 : Chain :=
  ⟨⟨297130258, 2415919104⟩, 28, [], 28⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297130258 2415919104 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 32806 (mod 262144): B = 302346514 (mod 2415919104), clock 28, endpoint 5387195 + 43046721 z. -/
def route212 : Chain :=
  ⟨⟨302346514, 2415919104⟩, 28, [], 28⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302346514 2415919104 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 32885 (mod 262144): B = 303074578 (mod 2415919104), clock 28, endpoint 48601505 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨303074578, 2415919104⟩, 28, [], 28⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303074578 2415919104 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 32984 (mod 262144): B = 303986962 (mod 2415919104), clock 28, endpoint 146243447 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨303986962, 2415919104⟩, 28, [], 28⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303986962 2415919104 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 32989 (mod 262144): B = 304033042 (mod 2415919104), clock 28, endpoint 5417246 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨304033042, 2415919104⟩, 28, [], 28⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304033042 2415919104 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 33258 (mod 262144): B = 306512146 (mod 2415919104), clock 28, endpoint 5461418 + 43046721 z. -/
def route216 : Chain :=
  ⟨⟨306512146, 2415919104⟩, 28, [], 28⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306512146 2415919104 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 33765 (mod 262144): B = 311184658 (mod 2415919104), clock 28, endpoint 16634018 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨311184658, 2415919104⟩, 28, [], 28⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311184658 2415919104 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 34000 (mod 262144): B = 313350418 (mod 2415919104), clock 28, endpoint 16749785 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨313350418, 2415919104⟩, 28, [], 28⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313350418 2415919104 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 34437 (mod 262144): B = 317377810 (mod 2415919104), clock 28, endpoint 16965065 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨317377810, 2415919104⟩, 28, [], 28⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317377810 2415919104 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 34551 (mod 262144): B = 318428434 (mod 2415919104), clock 28, endpoint 17021225 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨318428434, 2415919104⟩, 28, [], 28⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318428434 2415919104 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 34566 (mod 262144): B = 318566674 (mod 2415919104), clock 28, endpoint 17028614 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨318566674, 2415919104⟩, 28, [], 28⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318566674 2415919104 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 34863 (mod 262144): B = 321303826 (mod 2415919104), clock 28, endpoint 1908326 + 14348907 z. -/
def route222 : Chain :=
  ⟨⟨321303826, 2415919104⟩, 28, [], 28⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321303826 2415919104 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 35584 (mod 262144): B = 327948562 (mod 2415919104), clock 28, endpoint 17530112 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨327948562, 2415919104⟩, 28, [], 28⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327948562 2415919104 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 35797 (mod 262144): B = 329911570 (mod 2415919104), clock 28, endpoint 17635043 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨329911570, 2415919104⟩, 28, [], 28⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329911570 2415919104 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 35882 (mod 262144): B = 330694930 (mod 2415919104), clock 28, endpoint 53030747 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨330694930, 2415919104⟩, 28, [], 28⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330694930 2415919104 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 36334 (mod 262144): B = 334860562 (mod 2415919104), clock 28, endpoint 53698754 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨334860562, 2415919104⟩, 28, [], 28⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334860562 2415919104 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 36404 (mod 262144): B = 335505682 (mod 2415919104), clock 28, endpoint 53802206 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨335505682, 2415919104⟩, 28, [], 28⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335505682 2415919104 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 36752 (mod 262144): B = 338712850 (mod 2415919104), clock 28, endpoint 54316514 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨338712850, 2415919104⟩, 28, [], 28⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338712850 2415919104 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 36786 (mod 262144): B = 339026194 (mod 2415919104), clock 28, endpoint 54366761 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨339026194, 2415919104⟩, 28, [], 28⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339026194 2415919104 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 37088 (mod 262144): B = 341809426 (mod 2415919104), clock 28, endpoint 164439254 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨341809426, 2415919104⟩, 28, [], 28⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341809426 2415919104 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 37434 (mod 262144): B = 344998162 (mod 2415919104), clock 28, endpoint 18441479 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨344998162, 2415919104⟩, 28, [], 28⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344998162 2415919104 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 37506 (mod 262144): B = 345661714 (mod 2415919104), clock 28, endpoint 18476948 + 129140163 z. -/
def route232 : Chain :=
  ⟨⟨345661714, 2415919104⟩, 28, [], 28⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345661714 2415919104 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 38010 (mod 262144): B = 350306578 (mod 2415919104), clock 28, endpoint 6241745 + 43046721 z. -/
def route233 : Chain :=
  ⟨⟨350306578, 2415919104⟩, 28, [], 28⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350306578 2415919104 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 38057 (mod 262144): B = 350739730 (mod 2415919104), clock 28, endpoint 18748388 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨350739730, 2415919104⟩, 28, [], 28⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350739730 2415919104 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 38333 (mod 262144): B = 353283346 (mod 2415919104), clock 28, endpoint 2098262 + 14348907 z. -/
def route235 : Chain :=
  ⟨⟨353283346, 2415919104⟩, 28, [], 28⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353283346 2415919104 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 38425 (mod 262144): B = 354131218 (mod 2415919104), clock 28, endpoint 170367077 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨354131218, 2415919104⟩, 28, [], 28⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354131218 2415919104 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 38440 (mod 262144): B = 354269458 (mod 2415919104), clock 28, endpoint 56811194 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨354269458, 2415919104⟩, 28, [], 28⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354269458 2415919104 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 38509 (mod 262144): B = 354905362 (mod 2415919104), clock 28, endpoint 18971057 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨354905362, 2415919104⟩, 28, [], 28⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354905362 2415919104 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 38519 (mod 262144): B = 354997522 (mod 2415919104), clock 28, endpoint 6325328 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨354997522, 2415919104⟩, 28, [], 28⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354997522 2415919104 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 38617 (mod 262144): B = 355900690 (mod 2415919104), clock 28, endpoint 171218342 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨355900690, 2415919104⟩, 28, [], 28⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355900690 2415919104 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 38786 (mod 262144): B = 357458194 (mod 2415919104), clock 28, endpoint 171967637 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨357458194, 2415919104⟩, 28, [], 28⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357458194 2415919104 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 38800 (mod 262144): B = 357587218 (mod 2415919104), clock 28, endpoint 6371471 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨357587218, 2415919104⟩, 28, [], 28⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357587218 2415919104 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 39174 (mod 262144): B = 361034002 (mod 2415919104), clock 28, endpoint 57895967 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨361034002, 2415919104⟩, 28, [], 28⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361034002 2415919104 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 39236 (mod 262144): B = 361605394 (mod 2415919104), clock 28, endpoint 57987596 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨361605394, 2415919104⟩, 28, [], 28⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361605394 2415919104 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 39521 (mod 262144): B = 364231954 (mod 2415919104), clock 28, endpoint 58408796 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨364231954, 2415919104⟩, 28, [], 28⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364231954 2415919104 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 39549 (mod 262144): B = 364490002 (mod 2415919104), clock 28, endpoint 6494465 + 43046721 z. -/
def route246 : Chain :=
  ⟨⟨364490002, 2415919104⟩, 28, [], 28⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364490002 2415919104 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 39937 (mod 262144): B = 368065810 (mod 2415919104), clock 28, endpoint 19674533 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨368065810, 2415919104⟩, 28, [], 28⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368065810 2415919104 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 39952 (mod 262144): B = 368204050 (mod 2415919104), clock 28, endpoint 177137300 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨368204050, 2415919104⟩, 28, [], 28⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368204050 2415919104 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 39989 (mod 262144): B = 368545042 (mod 2415919104), clock 28, endpoint 6566717 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨368545042, 2415919104⟩, 28, [], 28⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368545042 2415919104 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 39994 (mod 262144): B = 368591122 (mod 2415919104), clock 28, endpoint 19702613 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨368591122, 2415919104⟩, 28, [], 28⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368591122 2415919104 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 40004 (mod 262144): B = 368683282 (mod 2415919104), clock 28, endpoint 177367850 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨368683282, 2415919104⟩, 28, [], 28⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368683282 2415919104 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 40078 (mod 262144): B = 369365266 (mod 2415919104), clock 28, endpoint 59231981 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨369365266, 2415919104⟩, 28, [], 28⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369365266 2415919104 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 40207 (mod 262144): B = 370554130 (mod 2415919104), clock 28, endpoint 19807544 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨370554130, 2415919104⟩, 28, [], 28⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370554130 2415919104 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 40404 (mod 262144): B = 372369682 (mod 2415919104), clock 28, endpoint 179141321 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨372369682, 2415919104⟩, 28, [], 28⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372369682 2415919104 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 40429 (mod 262144): B = 372600082 (mod 2415919104), clock 28, endpoint 59750723 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨372600082, 2415919104⟩, 28, [], 28⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372600082 2415919104 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 40782 (mod 262144): B = 375853330 (mod 2415919104), clock 28, endpoint 60272417 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨375853330, 2415919104⟩, 28, [], 28⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375853330 2415919104 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 40826 (mod 262144): B = 376258834 (mod 2415919104), clock 28, endpoint 20112482 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨376258834, 2415919104⟩, 28, [], 28⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376258834 2415919104 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 40852 (mod 262144): B = 376498450 (mod 2415919104), clock 28, endpoint 60375869 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨376498450, 2415919104⟩, 28, [], 28⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376498450 2415919104 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 41029 (mod 262144): B = 378129682 (mod 2415919104), clock 28, endpoint 60637457 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨378129682, 2415919104⟩, 28, [], 28⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378129682 2415919104 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 41069 (mod 262144): B = 378498322 (mod 2415919104), clock 28, endpoint 20232191 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨378498322, 2415919104⟩, 28, [], 28⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378498322 2415919104 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 41669 (mod 262144): B = 384027922 (mod 2415919104), clock 28, endpoint 184749923 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨384027922, 2415919104⟩, 28, [], 28⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384027922 2415919104 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 41952 (mod 262144): B = 386636050 (mod 2415919104), clock 28, endpoint 62001551 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨386636050, 2415919104⟩, 28, [], 28⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386636050 2415919104 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 42252 (mod 262144): B = 389400850 (mod 2415919104), clock 28, endpoint 62444918 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨389400850, 2415919104⟩, 28, [], 28⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389400850 2415919104 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 42261 (mod 262144): B = 389483794 (mod 2415919104), clock 28, endpoint 6939803 + 43046721 z. -/
def route264 : Chain :=
  ⟨⟨389483794, 2415919104⟩, 28, [], 28⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389483794 2415919104 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 42360 (mod 262144): B = 390396178 (mod 2415919104), clock 28, endpoint 62604530 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨390396178, 2415919104⟩, 28, [], 28⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390396178 2415919104 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 42477 (mod 262144): B = 391474450 (mod 2415919104), clock 28, endpoint 6975272 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨391474450, 2415919104⟩, 28, [], 28⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391474450 2415919104 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 42980 (mod 262144): B = 396110098 (mod 2415919104), clock 28, endpoint 63520823 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨396110098, 2415919104⟩, 28, [], 28⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396110098 2415919104 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 43289 (mod 262144): B = 398957842 (mod 2415919104), clock 28, endpoint 63977492 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨398957842, 2415919104⟩, 28, [], 28⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398957842 2415919104 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 43371 (mod 262144): B = 399713554 (mod 2415919104), clock 28, endpoint 21366227 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨399713554, 2415919104⟩, 28, [], 28⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399713554 2415919104 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 43546 (mod 262144): B = 401326354 (mod 2415919104), clock 28, endpoint 64357310 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨401326354, 2415919104⟩, 28, [], 28⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401326354 2415919104 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 44063 (mod 262144): B = 406091026 (mod 2415919104), clock 28, endpoint 21707129 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨406091026, 2415919104⟩, 28, [], 28⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406091026 2415919104 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 44212 (mod 262144): B = 407464210 (mod 2415919104), clock 28, endpoint 65341586 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨407464210, 2415919104⟩, 28, [], 28⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407464210 2415919104 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 44275 (mod 262144): B = 408044818 (mod 2415919104), clock 28, endpoint 21811565 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨408044818, 2415919104⟩, 28, [], 28⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408044818 2415919104 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 44288 (mod 262144): B = 408164626 (mod 2415919104), clock 28, endpoint 65453906 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨408164626, 2415919104⟩, 28, [], 28⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408164626 2415919104 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 44446 (mod 262144): B = 409620754 (mod 2415919104), clock 28, endpoint 21895805 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨409620754, 2415919104⟩, 28, [], 28⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409620754 2415919104 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 44461 (mod 262144): B = 409758994 (mod 2415919104), clock 28, endpoint 21903194 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨409758994, 2415919104⟩, 28, [], 28⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409758994 2415919104 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 44617 (mod 262144): B = 411196690 (mod 2415919104), clock 28, endpoint 21980045 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨411196690, 2415919104⟩, 28, [], 28⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411196690 2415919104 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 44725 (mod 262144): B = 412192018 (mod 2415919104), clock 28, endpoint 66099746 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨412192018, 2415919104⟩, 28, [], 28⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412192018 2415919104 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 44740 (mod 262144): B = 412330258 (mod 2415919104), clock 28, endpoint 66121913 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨412330258, 2415919104⟩, 28, [], 28⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412330258 2415919104 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 44980 (mod 262144): B = 414542098 (mod 2415919104), clock 28, endpoint 199429820 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨414542098, 2415919104⟩, 28, [], 28⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414542098 2415919104 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 45073 (mod 262144): B = 415399186 (mod 2415919104), clock 28, endpoint 66614051 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨415399186, 2415919104⟩, 28, [], 28⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415399186 2415919104 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 45120 (mod 262144): B = 415832338 (mod 2415919104), clock 28, endpoint 66683513 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨415832338, 2415919104⟩, 28, [], 28⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415832338 2415919104 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 45141 (mod 262144): B = 416025874 (mod 2415919104), clock 28, endpoint 22238183 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨416025874, 2415919104⟩, 28, [], 28⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416025874 2415919104 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 45303 (mod 262144): B = 417518866 (mod 2415919104), clock 28, endpoint 7439330 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨417518866, 2415919104⟩, 28, [], 28⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417518866 2415919104 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 45422 (mod 262144): B = 418615570 (mod 2415919104), clock 28, endpoint 22376612 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨418615570, 2415919104⟩, 28, [], 28⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418615570 2415919104 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 45458 (mod 262144): B = 418947346 (mod 2415919104), clock 28, endpoint 67183040 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨418947346, 2415919104⟩, 28, [], 28⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418947346 2415919104 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 45755 (mod 262144): B = 421684498 (mod 2415919104), clock 28, endpoint 7513553 + 43046721 z. -/
def route287 : Chain :=
  ⟨⟨421684498, 2415919104⟩, 28, [], 28⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421684498 2415919104 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 46005 (mod 262144): B = 423988498 (mod 2415919104), clock 28, endpoint 67991447 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨423988498, 2415919104⟩, 28, [], 28⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423988498 2415919104 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 46356 (mod 262144): B = 427223314 (mod 2415919104), clock 28, endpoint 68510186 + 387420489 z. -/
def route289 : Chain :=
  ⟨⟨427223314, 2415919104⟩, 28, [], 28⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427223314 2415919104 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 46366 (mod 262144): B = 427315474 (mod 2415919104), clock 28, endpoint 68524967 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨427315474, 2415919104⟩, 28, [], 28⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427315474 2415919104 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 46440 (mod 262144): B = 427997458 (mod 2415919104), clock 28, endpoint 22878110 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨427997458, 2415919104⟩, 28, [], 28⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427997458 2415919104 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 46533 (mod 262144): B = 428854546 (mod 2415919104), clock 28, endpoint 68771774 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨428854546, 2415919104⟩, 28, [], 28⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428854546 2415919104 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 46549 (mod 262144): B = 429002002 (mod 2415919104), clock 28, endpoint 7643936 + 43046721 z. -/
def route293 : Chain :=
  ⟨⟨429002002, 2415919104⟩, 28, [], 28⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429002002 2415919104 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 46873 (mod 262144): B = 431987986 (mod 2415919104), clock 28, endpoint 23091419 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨431987986, 2415919104⟩, 28, [], 28⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431987986 2415919104 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 46877 (mod 262144): B = 432024850 (mod 2415919104), clock 28, endpoint 23093390 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨432024850, 2415919104⟩, 28, [], 28⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432024850 2415919104 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 46887 (mod 262144): B = 432117010 (mod 2415919104), clock 28, endpoint 7699439 + 43046721 z. -/
def route296 : Chain :=
  ⟨⟨432117010, 2415919104⟩, 28, [], 28⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432117010 2415919104 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 47006 (mod 262144): B = 433213714 (mod 2415919104), clock 28, endpoint 23156939 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨433213714, 2415919104⟩, 28, [], 28⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433213714 2415919104 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 47177 (mod 262144): B = 434789650 (mod 2415919104), clock 28, endpoint 23241179 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨434789650, 2415919104⟩, 28, [], 28⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434789650 2415919104 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 47221 (mod 262144): B = 435195154 (mod 2415919104), clock 28, endpoint 209365688 + 1162261467 z. -/
def route299 : Chain :=
  ⟨⟨435195154, 2415919104⟩, 28, [], 28⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435195154 2415919104 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 47756 (mod 262144): B = 440125714 (mod 2415919104), clock 28, endpoint 70579235 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨440125714, 2415919104⟩, 28, [], 28⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440125714 2415919104 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 48009 (mod 262144): B = 442457362 (mod 2415919104), clock 28, endpoint 23651048 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨442457362, 2415919104⟩, 28, [], 28⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442457362 2415919104 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 48377 (mod 262144): B = 445848850 (mod 2415919104), clock 28, endpoint 214491017 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨445848850, 2415919104⟩, 28, [], 28⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445848850 2415919104 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 48414 (mod 262144): B = 446189842 (mod 2415919104), clock 28, endpoint 7950188 + 43046721 z. -/
def route303 : Chain :=
  ⟨⟨446189842, 2415919104⟩, 28, [], 28⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446189842 2415919104 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 48419 (mod 262144): B = 446235922 (mod 2415919104), clock 28, endpoint 23853026 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨446235922, 2415919104⟩, 28, [], 28⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446235922 2415919104 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 48685 (mod 262144): B = 448687378 (mod 2415919104), clock 28, endpoint 23984066 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨448687378, 2415919104⟩, 28, [], 28⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448687378 2415919104 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 49037 (mod 262144): B = 451931410 (mod 2415919104), clock 28, endpoint 8052491 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨451931410, 2415919104⟩, 28, [], 28⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451931410 2415919104 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 49410 (mod 262144): B = 455368978 (mod 2415919104), clock 28, endpoint 73023668 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨455368978, 2415919104⟩, 28, [], 28⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455368978 2415919104 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 49589 (mod 262144): B = 457018642 (mod 2415919104), clock 28, endpoint 24429404 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨457018642, 2415919104⟩, 28, [], 28⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457018642 2415919104 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 49716 (mod 262144): B = 458189074 (mod 2415919104), clock 28, endpoint 73475903 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨458189074, 2415919104⟩, 28, [], 28⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458189074 2415919104 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 49760 (mod 262144): B = 458594578 (mod 2415919104), clock 28, endpoint 24513644 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨458594578, 2415919104⟩, 28, [], 28⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458594578 2415919104 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 50207 (mod 262144): B = 462714130 (mod 2415919104), clock 28, endpoint 2748206 + 14348907 z. -/
def route311 : Chain :=
  ⟨⟨462714130, 2415919104⟩, 28, [], 28⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462714130 2415919104 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 50371 (mod 262144): B = 464225554 (mod 2415919104), clock 28, endpoint 74443922 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨464225554, 2415919104⟩, 28, [], 28⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464225554 2415919104 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 50398 (mod 262144): B = 464474386 (mod 2415919104), clock 28, endpoint 24827942 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨464474386, 2415919104⟩, 28, [], 28⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464474386 2415919104 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 50491 (mod 262144): B = 465331474 (mod 2415919104), clock 28, endpoint 74621270 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨465331474, 2415919104⟩, 28, [], 28⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465331474 2415919104 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 50704 (mod 262144): B = 467294482 (mod 2415919104), clock 28, endpoint 74936060 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨467294482, 2415919104⟩, 28, [], 28⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467294482 2415919104 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 50810 (mod 262144): B = 468271378 (mod 2415919104), clock 28, endpoint 75092717 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨468271378, 2415919104⟩, 28, [], 28⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468271378 2415919104 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 51021 (mod 262144): B = 470215954 (mod 2415919104), clock 28, endpoint 25134851 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨470215954, 2415919104⟩, 28, [], 28⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470215954 2415919104 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 51340 (mod 262144): B = 473155858 (mod 2415919104), clock 28, endpoint 25292000 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨473155858, 2415919104⟩, 28, [], 28⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473155858 2415919104 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 51474 (mod 262144): B = 474390802 (mod 2415919104), clock 28, endpoint 228222110 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨474390802, 2415919104⟩, 28, [], 28⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474390802 2415919104 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 51549 (mod 262144): B = 475082002 (mod 2415919104), clock 28, endpoint 25394960 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨475082002, 2415919104⟩, 28, [], 28⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475082002 2415919104 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 51671 (mod 262144): B = 476206354 (mod 2415919104), clock 28, endpoint 76365182 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨476206354, 2415919104⟩, 28, [], 28⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476206354 2415919104 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 51680 (mod 262144): B = 476289298 (mod 2415919104), clock 28, endpoint 76378484 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨476289298, 2415919104⟩, 28, [], 28⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476289298 2415919104 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 51833 (mod 262144): B = 477699346 (mod 2415919104), clock 28, endpoint 76604600 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨477699346, 2415919104⟩, 28, [], 28⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477699346 2415919104 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 51887 (mod 262144): B = 478197010 (mod 2415919104), clock 28, endpoint 8520491 + 43046721 z. -/
def route324 : Chain :=
  ⟨⟨478197010, 2415919104⟩, 28, [], 28⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478197010 2415919104 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 52153 (mod 262144): B = 480648466 (mod 2415919104), clock 28, endpoint 25692509 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨480648466, 2415919104⟩, 28, [], 28⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480648466 2415919104 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 52271 (mod 262144): B = 481735954 (mod 2415919104), clock 28, endpoint 2861183 + 14348907 z. -/
def route326 : Chain :=
  ⟨⟨481735954, 2415919104⟩, 28, [], 28⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481735954 2415919104 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 52312 (mod 262144): B = 482113810 (mod 2415919104), clock 28, endpoint 77312510 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨482113810, 2415919104⟩, 28, [], 28⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482113810 2415919104 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 52669 (mod 262144): B = 485403922 (mod 2415919104), clock 28, endpoint 8648903 + 43046721 z. -/
def route328 : Chain :=
  ⟨⟨485403922, 2415919104⟩, 28, [], 28⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485403922 2415919104 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 52953 (mod 262144): B = 488021266 (mod 2415919104), clock 28, endpoint 234779516 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨488021266, 2415919104⟩, 28, [], 28⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488021266 2415919104 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 53241 (mod 262144): B = 490675474 (mod 2415919104), clock 28, endpoint 78685472 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨490675474, 2415919104⟩, 28, [], 28⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490675474 2415919104 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 53545 (mod 262144): B = 493477138 (mod 2415919104), clock 28, endpoint 79134752 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨493477138, 2415919104⟩, 28, [], 28⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493477138 2415919104 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 53644 (mod 262144): B = 494389522 (mod 2415919104), clock 28, endpoint 79281062 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨494389522, 2415919104⟩, 28, [], 28⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494389522 2415919104 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 53728 (mod 262144): B = 495163666 (mod 2415919104), clock 28, endpoint 8822801 + 43046721 z. -/
def route333 : Chain :=
  ⟨⟨495163666, 2415919104⟩, 28, [], 28⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495163666 2415919104 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 53881 (mod 262144): B = 496573714 (mod 2415919104), clock 28, endpoint 238893968 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨496573714, 2415919104⟩, 28, [], 28⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496573714 2415919104 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 53904 (mod 262144): B = 496785682 (mod 2415919104), clock 28, endpoint 26555105 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨496785682, 2415919104⟩, 28, [], 28⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496785682 2415919104 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 53945 (mod 262144): B = 497163538 (mod 2415919104), clock 28, endpoint 79725908 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨497163538, 2415919104⟩, 28, [], 28⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497163538 2415919104 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 54018 (mod 262144): B = 497836306 (mod 2415919104), clock 28, endpoint 26611265 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨497836306, 2415919104⟩, 28, [], 28⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497836306 2415919104 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 54164 (mod 262144): B = 499181842 (mod 2415919104), clock 28, endpoint 80049566 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨499181842, 2415919104⟩, 28, [], 28⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499181842 2415919104 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 54227 (mod 262144): B = 499762450 (mod 2415919104), clock 28, endpoint 26714225 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨499762450, 2415919104⟩, 28, [], 28⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499762450 2415919104 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 54356 (mod 262144): B = 500951314 (mod 2415919104), clock 28, endpoint 26777774 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨500951314, 2415919104⟩, 28, [], 28⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500951314 2415919104 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 54470 (mod 262144): B = 502001938 (mod 2415919104), clock 28, endpoint 26833934 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨502001938, 2415919104⟩, 28, [], 28⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502001938 2415919104 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 54599 (mod 262144): B = 503190802 (mod 2415919104), clock 28, endpoint 8965829 + 43046721 z. -/
def route342 : Chain :=
  ⟨⟨503190802, 2415919104⟩, 28, [], 28⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503190802 2415919104 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 54622 (mod 262144): B = 503402770 (mod 2415919104), clock 28, endpoint 26908814 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨503402770, 2415919104⟩, 28, [], 28⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503402770 2415919104 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 54756 (mod 262144): B = 504637714 (mod 2415919104), clock 28, endpoint 242773433 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨504637714, 2415919104⟩, 28, [], 28⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504637714 2415919104 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 54808 (mod 262144): B = 505116946 (mod 2415919104), clock 28, endpoint 27000443 + 129140163 z. -/
def route345 : Chain :=
  ⟨⟨505116946, 2415919104⟩, 28, [], 28⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505116946 2415919104 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 54825 (mod 262144): B = 505273618 (mod 2415919104), clock 28, endpoint 81026453 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨505273618, 2415919104⟩, 28, [], 28⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505273618 2415919104 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 54901 (mod 262144): B = 505974034 (mod 2415919104), clock 28, endpoint 81138773 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨505974034, 2415919104⟩, 28, [], 28⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505974034 2415919104 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 54932 (mod 262144): B = 506259730 (mod 2415919104), clock 28, endpoint 243553760 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨506259730, 2415919104⟩, 28, [], 28⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506259730 2415919104 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 54974 (mod 262144): B = 506646802 (mod 2415919104), clock 28, endpoint 9027407 + 43046721 z. -/
def route349 : Chain :=
  ⟨⟨506646802, 2415919104⟩, 28, [], 28⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506646802 2415919104 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 55074 (mod 262144): B = 507568402 (mod 2415919104), clock 28, endpoint 27131483 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨507568402, 2415919104⟩, 28, [], 28⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507568402 2415919104 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 55522 (mod 262144): B = 511697170 (mod 2415919104), clock 28, endpoint 246169631 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨511697170, 2415919104⟩, 28, [], 28⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511697170 2415919104 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 55629 (mod 262144): B = 512683282 (mod 2415919104), clock 28, endpoint 82214678 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨512683282, 2415919104⟩, 28, [], 28⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512683282 2415919104 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 56281 (mod 262144): B = 518692114 (mod 2415919104), clock 28, endpoint 83178263 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨518692114, 2415919104⟩, 28, [], 28⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518692114 2415919104 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 56958 (mod 262144): B = 524931346 (mod 2415919104), clock 28, endpoint 28059599 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨524931346, 2415919104⟩, 28, [], 28⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524931346 2415919104 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 57067 (mod 262144): B = 525935890 (mod 2415919104), clock 28, endpoint 9371099 + 43046721 z. -/
def route355 : Chain :=
  ⟨⟨525935890, 2415919104⟩, 28, [], 28⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525935890 2415919104 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 57288 (mod 262144): B = 527972626 (mod 2415919104), clock 28, endpoint 84666500 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨527972626, 2415919104⟩, 28, [], 28⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527972626 2415919104 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 57326 (mod 262144): B = 528322834 (mod 2415919104), clock 28, endpoint 84722660 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨528322834, 2415919104⟩, 28, [], 28⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528322834 2415919104 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 57513 (mod 262144): B = 530046226 (mod 2415919104), clock 28, endpoint 28333010 + 129140163 z. -/
def route358 : Chain :=
  ⟨⟨530046226, 2415919104⟩, 28, [], 28⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530046226 2415919104 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 57556 (mod 262144): B = 530442514 (mod 2415919104), clock 28, endpoint 765563177 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨530442514, 2415919104⟩, 28, [], 28⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530442514 2415919104 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 57610 (mod 262144): B = 530940178 (mod 2415919104), clock 28, endpoint 3153422 + 14348907 z. -/
def route360 : Chain :=
  ⟨⟨530940178, 2415919104⟩, 28, [], 28⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530940178 2415919104 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 57695 (mod 262144): B = 531723538 (mod 2415919104), clock 28, endpoint 3158075 + 14348907 z. -/
def route361 : Chain :=
  ⟨⟨531723538, 2415919104⟩, 28, [], 28⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531723538 2415919104 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 57847 (mod 262144): B = 533124370 (mod 2415919104), clock 28, endpoint 28497548 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨533124370, 2415919104⟩, 28, [], 28⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533124370 2415919104 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 57865 (mod 262144): B = 533290258 (mod 2415919104), clock 28, endpoint 85519244 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨533290258, 2415919104⟩, 28, [], 28⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533290258 2415919104 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 58274 (mod 262144): B = 537059602 (mod 2415919104), clock 28, endpoint 86123702 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨537059602, 2415919104⟩, 28, [], 28⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537059602 2415919104 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 58371 (mod 262144): B = 537953554 (mod 2415919104), clock 28, endpoint 28755686 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨537953554, 2415919104⟩, 28, [], 28⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537953554 2415919104 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 58409 (mod 262144): B = 538303762 (mod 2415919104), clock 28, endpoint 28774406 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨538303762, 2415919104⟩, 28, [], 28⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538303762 2415919104 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 59026 (mod 262144): B = 543990034 (mod 2415919104), clock 28, endpoint 785115686 + 3486784401 z. -/
def route367 : Chain :=
  ⟨⟨543990034, 2415919104⟩, 28, [], 28⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543990034 2415919104 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 59663 (mod 262144): B = 549860626 (mod 2415919104), clock 28, endpoint 29392166 + 129140163 z. -/
def route368 : Chain :=
  ⟨⟨549860626, 2415919104⟩, 28, [], 28⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549860626 2415919104 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 59668 (mod 262144): B = 549906706 (mod 2415919104), clock 28, endpoint 88183883 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨549906706, 2415919104⟩, 28, [], 28⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549906706 2415919104 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 59898 (mod 262144): B = 552026386 (mod 2415919104), clock 28, endpoint 29507933 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨552026386, 2415919104⟩, 28, [], 28⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552026386 2415919104 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 59982 (mod 262144): B = 552800530 (mod 2415919104), clock 28, endpoint 88647941 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨552800530, 2415919104⟩, 28, [], 28⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552800530 2415919104 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 59993 (mod 262144): B = 552901906 (mod 2415919104), clock 28, endpoint 29554733 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨552901906, 2415919104⟩, 28, [], 28⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552901906 2415919104 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 60219 (mod 262144): B = 554984722 (mod 2415919104), clock 28, endpoint 88998203 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨554984722, 2415919104⟩, 28, [], 28⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554984722 2415919104 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 60459 (mod 262144): B = 557196562 (mod 2415919104), clock 28, endpoint 9928100 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨557196562, 2415919104⟩, 28, [], 28⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557196562 2415919104 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 60610 (mod 262144): B = 558588178 (mod 2415919104), clock 28, endpoint 806184515 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨558588178, 2415919104⟩, 28, [], 28⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558588178 2415919104 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 60762 (mod 262144): B = 559989010 (mod 2415919104), clock 28, endpoint 89800697 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨559989010, 2415919104⟩, 28, [], 28⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559989010 2415919104 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 60832 (mod 262144): B = 560634130 (mod 2415919104), clock 28, endpoint 89904149 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨560634130, 2415919104⟩, 28, [], 28⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560634130 2415919104 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 61482 (mod 262144): B = 566624530 (mod 2415919104), clock 28, endpoint 30288260 + 129140163 z. -/
def route378 : Chain :=
  ⟨⟨566624530, 2415919104⟩, 28, [], 28⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566624530 2415919104 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 61566 (mod 262144): B = 567398674 (mod 2415919104), clock 28, endpoint 90988922 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨567398674, 2415919104⟩, 28, [], 28⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567398674 2415919104 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 61691 (mod 262144): B = 568550674 (mod 2415919104), clock 28, endpoint 30391220 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨568550674, 2415919104⟩, 28, [], 28⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568550674 2415919104 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 62194 (mod 262144): B = 573186322 (mod 2415919104), clock 28, endpoint 91917038 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨573186322, 2415919104⟩, 28, [], 28⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573186322 2415919104 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 62267 (mod 262144): B = 573859090 (mod 2415919104), clock 28, endpoint 10224992 + 43046721 z. -/
def route382 : Chain :=
  ⟨⟨573859090, 2415919104⟩, 28, [], 28⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573859090 2415919104 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 62425 (mod 262144): B = 575315218 (mod 2415919104), clock 28, endpoint 276775292 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨575315218, 2415919104⟩, 28, [], 28⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575315218 2415919104 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 62443 (mod 262144): B = 575481106 (mod 2415919104), clock 28, endpoint 30761678 + 129140163 z. -/
def route384 : Chain :=
  ⟨⟨575481106, 2415919104⟩, 28, [], 28⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575481106 2415919104 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 62722 (mod 262144): B = 578052370 (mod 2415919104), clock 28, endpoint 92697365 + 387420489 z. -/
def route385 : Chain :=
  ⟨⟨578052370, 2415919104⟩, 28, [], 28⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578052370 2415919104 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 62823 (mod 262144): B = 578983186 (mod 2415919104), clock 28, endpoint 30948878 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨578983186, 2415919104⟩, 28, [], 28⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578983186 2415919104 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 62827 (mod 262144): B = 579020050 (mod 2415919104), clock 28, endpoint 30950849 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨579020050, 2415919104⟩, 28, [], 28⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579020050 2415919104 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 63157 (mod 262144): B = 582061330 (mod 2415919104), clock 28, endpoint 280020746 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨582061330, 2415919104⟩, 28, [], 28⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582061330 2415919104 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 63423 (mod 262144): B = 584512786 (mod 2415919104), clock 28, endpoint 31244456 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨584512786, 2415919104⟩, 28, [], 28⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584512786 2415919104 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 63507 (mod 262144): B = 585286930 (mod 2415919104), clock 28, endpoint 93857510 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨585286930, 2415919104⟩, 28, [], 28⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585286930 2415919104 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 63554 (mod 262144): B = 585720082 (mod 2415919104), clock 28, endpoint 93926972 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨585720082, 2415919104⟩, 28, [], 28⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585720082 2415919104 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 63731 (mod 262144): B = 587351314 (mod 2415919104), clock 28, endpoint 31396187 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨587351314, 2415919104⟩, 28, [], 28⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587351314 2415919104 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 63784 (mod 262144): B = 587839762 (mod 2415919104), clock 28, endpoint 31422296 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨587839762, 2415919104⟩, 28, [], 28⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587839762 2415919104 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 64346 (mod 262144): B = 593019154 (mod 2415919104), clock 28, endpoint 31699154 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨593019154, 2415919104⟩, 28, [], 28⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593019154 2415919104 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 64360 (mod 262144): B = 593148178 (mod 2415919104), clock 28, endpoint 10568684 + 43046721 z. -/
def route395 : Chain :=
  ⟨⟨593148178, 2415919104⟩, 28, [], 28⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593148178 2415919104 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 64543 (mod 262144): B = 594834706 (mod 2415919104), clock 28, endpoint 10598735 + 43046721 z. -/
def route396 : Chain :=
  ⟨⟨594834706, 2415919104⟩, 28, [], 28⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594834706 2415919104 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 64573 (mod 262144): B = 595111186 (mod 2415919104), clock 28, endpoint 3534554 + 14348907 z. -/
def route397 : Chain :=
  ⟨⟨595111186, 2415919104⟩, 28, [], 28⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595111186 2415919104 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 64745 (mod 262144): B = 596696338 (mod 2415919104), clock 28, endpoint 31895714 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨596696338, 2415919104⟩, 28, [], 28⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596696338 2415919104 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 64882 (mod 262144): B = 597958930 (mod 2415919104), clock 28, endpoint 95889611 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨597958930, 2415919104⟩, 28, [], 28⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597958930 2415919104 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 65245 (mod 262144): B = 601304338 (mod 2415919104), clock 28, endpoint 3571337 + 14348907 z. -/
def route400 : Chain :=
  ⟨⟨601304338, 2415919104⟩, 28, [], 28⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601304338 2415919104 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 65557 (mod 262144): B = 604179730 (mod 2415919104), clock 28, endpoint 10765244 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨604179730, 2415919104⟩, 28, [], 28⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604179730 2415919104 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 65808 (mod 262144): B = 606492946 (mod 2415919104), clock 28, endpoint 97258139 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨606492946, 2415919104⟩, 28, [], 28⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606492946 2415919104 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 66323 (mod 262144): B = 611239186 (mod 2415919104), clock 28, endpoint 98019254 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨611239186, 2415919104⟩, 28, [], 28⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611239186 2415919104 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 66344 (mod 262144): B = 611432722 (mod 2415919104), clock 28, endpoint 32683430 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨611432722, 2415919104⟩, 28, [], 28⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611432722 2415919104 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 66386 (mod 262144): B = 611819794 (mod 2415919104), clock 28, endpoint 32704121 + 129140163 z. -/
def route405 : Chain :=
  ⟨⟨611819794, 2415919104⟩, 28, [], 28⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611819794 2415919104 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 66629 (mod 262144): B = 614059282 (mod 2415919104), clock 28, endpoint 32823830 + 129140163 z. -/
def route406 : Chain :=
  ⟨⟨614059282, 2415919104⟩, 28, [], 28⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614059282 2415919104 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 67176 (mod 262144): B = 619100434 (mod 2415919104), clock 28, endpoint 33093299 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨619100434, 2415919104⟩, 28, [], 28⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 619100434 2415919104 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 67461 (mod 262144): B = 621726994 (mod 2415919104), clock 28, endpoint 33233699 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨621726994, 2415919104⟩, 28, [], 28⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621726994 2415919104 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 67471 (mod 262144): B = 621819154 (mod 2415919104), clock 28, endpoint 11079542 + 43046721 z. -/
def route409 : Chain :=
  ⟨⟨621819154, 2415919104⟩, 28, [], 28⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621819154 2415919104 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 67866 (mod 262144): B = 625459474 (mod 2415919104), clock 28, endpoint 11144405 + 43046721 z. -/
def route410 : Chain :=
  ⟨⟨625459474, 2415919104⟩, 28, [], 28⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625459474 2415919104 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 68288 (mod 262144): B = 629348626 (mod 2415919104), clock 28, endpoint 100923311 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨629348626, 2415919104⟩, 28, [], 28⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629348626 2415919104 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 68421 (mod 262144): B = 630574354 (mod 2415919104), clock 28, endpoint 101119871 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨630574354, 2415919104⟩, 28, [], 28⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630574354 2415919104 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 68646 (mod 262144): B = 632647954 (mod 2415919104), clock 28, endpoint 33817466 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨632647954, 2415919104⟩, 28, [], 28⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632647954 2415919104 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 68748 (mod 262144): B = 633587986 (mod 2415919104), clock 28, endpoint 101603141 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨633587986, 2415919104⟩, 28, [], 28⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633587986 2415919104 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 68832 (mod 262144): B = 634362130 (mod 2415919104), clock 28, endpoint 33909095 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨634362130, 2415919104⟩, 28, [], 28⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634362130 2415919104 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 68873 (mod 262144): B = 634739986 (mod 2415919104), clock 28, endpoint 101787878 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨634739986, 2415919104⟩, 28, [], 28⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634739986 2415919104 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 69249 (mod 262144): B = 638205202 (mod 2415919104), clock 28, endpoint 102343565 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨638205202, 2415919104⟩, 28, [], 28⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638205202 2415919104 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 69279 (mod 262144): B = 638481682 (mod 2415919104), clock 28, endpoint 11376434 + 43046721 z. -/
def route418 : Chain :=
  ⟨⟨638481682, 2415919104⟩, 28, [], 28⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638481682 2415919104 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 69377 (mod 262144): B = 639384850 (mod 2415919104), clock 28, endpoint 102532736 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨639384850, 2415919104⟩, 28, [], 28⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639384850 2415919104 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 69793 (mod 262144): B = 643218706 (mod 2415919104), clock 28, endpoint 34382513 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨643218706, 2415919104⟩, 28, [], 28⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643218706 2415919104 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 69896 (mod 262144): B = 644167954 (mod 2415919104), clock 28, endpoint 103299761 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨644167954, 2415919104⟩, 28, [], 28⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644167954 2415919104 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 70073 (mod 262144): B = 645799186 (mod 2415919104), clock 28, endpoint 11506817 + 43046721 z. -/
def route422 : Chain :=
  ⟨⟨645799186, 2415919104⟩, 28, [], 28⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645799186 2415919104 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 70275 (mod 262144): B = 647660818 (mod 2415919104), clock 28, endpoint 103859882 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨647660818, 2415919104⟩, 28, [], 28⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 647660818 2415919104 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 70473 (mod 262144): B = 649485586 (mod 2415919104), clock 28, endpoint 34717502 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨649485586, 2415919104⟩, 28, [], 28⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649485586 2415919104 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 70638 (mod 262144): B = 651006226 (mod 2415919104), clock 28, endpoint 104396357 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨651006226, 2415919104⟩, 28, [], 28⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651006226 2415919104 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 70749 (mod 262144): B = 652029202 (mod 2415919104), clock 28, endpoint 11617823 + 43046721 z. -/
def route426 : Chain :=
  ⟨⟨652029202, 2415919104⟩, 28, [], 28⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652029202 2415919104 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 71337 (mod 262144): B = 657448210 (mod 2415919104), clock 28, endpoint 105429404 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨657448210, 2415919104⟩, 28, [], 28⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657448210 2415919104 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 71531 (mod 262144): B = 659236114 (mod 2415919104), clock 28, endpoint 105716117 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨659236114, 2415919104⟩, 28, [], 28⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659236114 2415919104 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 71539 (mod 262144): B = 659309842 (mod 2415919104), clock 28, endpoint 11747549 + 43046721 z. -/
def route429 : Chain :=
  ⟨⟨659309842, 2415919104⟩, 28, [], 28⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659309842 2415919104 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 71730 (mod 262144): B = 661070098 (mod 2415919104), clock 28, endpoint 318030644 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨661070098, 2415919104⟩, 28, [], 28⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661070098 2415919104 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 71805 (mod 262144): B = 661761298 (mod 2415919104), clock 28, endpoint 3930410 + 14348907 z. -/
def route431 : Chain :=
  ⟨⟨661761298, 2415919104⟩, 28, [], 28⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661761298 2415919104 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 71824 (mod 262144): B = 661936402 (mod 2415919104), clock 28, endpoint 11794349 + 43046721 z. -/
def route432 : Chain :=
  ⟨⟨661936402, 2415919104⟩, 28, [], 28⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661936402 2415919104 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 71871 (mod 262144): B = 662369554 (mod 2415919104), clock 28, endpoint 35406200 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨662369554, 2415919104⟩, 28, [], 28⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662369554 2415919104 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 71977 (mod 262144): B = 663346450 (mod 2415919104), clock 28, endpoint 319125764 + 1162261467 z. -/
def route434 : Chain :=
  ⟨⟨663346450, 2415919104⟩, 28, [], 28⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663346450 2415919104 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 72089 (mod 262144): B = 664378642 (mod 2415919104), clock 28, endpoint 106540778 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨664378642, 2415919104⟩, 28, [], 28⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664378642 2415919104 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 72216 (mod 262144): B = 665549074 (mod 2415919104), clock 28, endpoint 106728470 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨665549074, 2415919104⟩, 28, [], 28⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665549074 2415919104 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 72693 (mod 262144): B = 669945106 (mod 2415919104), clock 28, endpoint 107433425 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨669945106, 2415919104⟩, 28, [], 28⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669945106 2415919104 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 72893 (mod 262144): B = 671788306 (mod 2415919104), clock 28, endpoint 35909669 + 129140163 z. -/
def route438 : Chain :=
  ⟨⟨671788306, 2415919104⟩, 28, [], 28⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671788306 2415919104 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 73356 (mod 262144): B = 676055314 (mod 2415919104), clock 28, endpoint 36137756 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨676055314, 2415919104⟩, 28, [], 28⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676055314 2415919104 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 73402 (mod 262144): B = 676479250 (mod 2415919104), clock 28, endpoint 108481250 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨676479250, 2415919104⟩, 28, [], 28⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676479250 2415919104 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 73579 (mod 262144): B = 678110482 (mod 2415919104), clock 28, endpoint 12082538 + 43046721 z. -/
def route441 : Chain :=
  ⟨⟨678110482, 2415919104⟩, 28, [], 28⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678110482 2415919104 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 74021 (mod 262144): B = 682183954 (mod 2415919104), clock 28, endpoint 36465356 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨682183954, 2415919104⟩, 28, [], 28⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682183954 2415919104 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 74131 (mod 262144): B = 683197714 (mod 2415919104), clock 28, endpoint 36519545 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨683197714, 2415919104⟩, 28, [], 28⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683197714 2415919104 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 74407 (mod 262144): B = 685741330 (mod 2415919104), clock 28, endpoint 4072835 + 14348907 z. -/
def route444 : Chain :=
  ⟨⟨685741330, 2415919104⟩, 28, [], 28⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685741330 2415919104 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 74581 (mod 262144): B = 687344914 (mod 2415919104), clock 28, endpoint 110223686 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨687344914, 2415919104⟩, 28, [], 28⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687344914 2415919104 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 74640 (mod 262144): B = 687888658 (mod 2415919104), clock 28, endpoint 36770294 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨687888658, 2415919104⟩, 28, [], 28⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687888658 2415919104 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 74769 (mod 262144): B = 689077522 (mod 2415919104), clock 28, endpoint 36833843 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨689077522, 2415919104⟩, 28, [], 28⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689077522 2415919104 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 74862 (mod 262144): B = 689934610 (mod 2415919104), clock 28, endpoint 110638973 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨689934610, 2415919104⟩, 28, [], 28⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689934610 2415919104 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 75092 (mod 262144): B = 692054290 (mod 2415919104), clock 28, endpoint 36992963 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨692054290, 2415919104⟩, 28, [], 28⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692054290 2415919104 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 75181 (mod 262144): B = 692874514 (mod 2415919104), clock 28, endpoint 111110420 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨692874514, 2415919104⟩, 28, [], 28⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692874514 2415919104 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 75186 (mod 262144): B = 692920594 (mod 2415919104), clock 28, endpoint 111117809 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨692920594, 2415919104⟩, 28, [], 28⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692920594 2415919104 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 75332 (mod 262144): B = 694266130 (mod 2415919104), clock 28, endpoint 111333581 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨694266130, 2415919104⟩, 28, [], 28⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694266130 2415919104 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 75393 (mod 262144): B = 694828306 (mod 2415919104), clock 28, endpoint 334271198 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨694828306, 2415919104⟩, 28, [], 28⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694828306 2415919104 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 75449 (mod 262144): B = 695344402 (mod 2415919104), clock 28, endpoint 37168832 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨695344402, 2415919104⟩, 28, [], 28⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695344402 2415919104 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 75501 (mod 262144): B = 695823634 (mod 2415919104), clock 28, endpoint 12398150 + 43046721 z. -/
def route455 : Chain :=
  ⟨⟨695823634, 2415919104⟩, 28, [], 28⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695823634 2415919104 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 76410 (mod 262144): B = 704200978 (mod 2415919104), clock 28, endpoint 37642250 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨704200978, 2415919104⟩, 28, [], 28⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704200978 2415919104 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 76658 (mod 262144): B = 706486546 (mod 2415919104), clock 28, endpoint 339879797 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨706486546, 2415919104⟩, 28, [], 28⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706486546 2415919104 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 76674 (mod 262144): B = 706634002 (mod 2415919104), clock 28, endpoint 113316914 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨706634002, 2415919104⟩, 28, [], 28⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706634002 2415919104 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 76805 (mod 262144): B = 707841298 (mod 2415919104), clock 28, endpoint 37836839 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨707841298, 2415919104⟩, 28, [], 28⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707841298 2415919104 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 76841 (mod 262144): B = 708173074 (mod 2415919104), clock 28, endpoint 113563721 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨708173074, 2415919104⟩, 28, [], 28⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708173074 2415919104 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 76857 (mod 262144): B = 708320530 (mod 2415919104), clock 28, endpoint 12620819 + 43046721 z. -/
def route461 : Chain :=
  ⟨⟨708320530, 2415919104⟩, 28, [], 28⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708320530 2415919104 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 77160 (mod 262144): B = 711112978 (mod 2415919104), clock 28, endpoint 114035168 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨711112978, 2415919104⟩, 28, [], 28⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711112978 2415919104 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 77195 (mod 262144): B = 711435538 (mod 2415919104), clock 28, endpoint 12676322 + 43046721 z. -/
def route463 : Chain :=
  ⟨⟨711435538, 2415919104⟩, 28, [], 28⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711435538 2415919104 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 77274 (mod 262144): B = 712163602 (mod 2415919104), clock 28, endpoint 114203648 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨712163602, 2415919104⟩, 28, [], 28⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 712163602 2415919104 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 77371 (mod 262144): B = 713057554 (mod 2415919104), clock 28, endpoint 38115668 + 129140163 z. -/
def route465 : Chain :=
  ⟨⟨713057554, 2415919104⟩, 28, [], 28⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713057554 2415919104 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 77989 (mod 262144): B = 718753042 (mod 2415919104), clock 28, endpoint 12806705 + 43046721 z. -/
def route466 : Chain :=
  ⟨⟨718753042, 2415919104⟩, 28, [], 28⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718753042 2415919104 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 77999 (mod 262144): B = 718845202 (mod 2415919104), clock 28, endpoint 38425043 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨718845202, 2415919104⟩, 28, [], 28⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718845202 2415919104 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 78023 (mod 262144): B = 719066386 (mod 2415919104), clock 28, endpoint 4270763 + 14348907 z. -/
def route468 : Chain :=
  ⟨⟨719066386, 2415919104⟩, 28, [], 28⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719066386 2415919104 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 78213 (mod 262144): B = 720817426 (mod 2415919104), clock 28, endpoint 12843488 + 43046721 z. -/
def route469 : Chain :=
  ⟨⟨720817426, 2415919104⟩, 28, [], 28⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720817426 2415919104 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 78598 (mod 262144): B = 724365586 (mod 2415919104), clock 28, endpoint 38720126 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨724365586, 2415919104⟩, 28, [], 28⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724365586 2415919104 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 78722 (mod 262144): B = 725508370 (mod 2415919104), clock 28, endpoint 12927071 + 43046721 z. -/
def route471 : Chain :=
  ⟨⟨725508370, 2415919104⟩, 28, [], 28⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725508370 2415919104 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 78837 (mod 262144): B = 726568210 (mod 2415919104), clock 28, endpoint 349540778 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨726568210, 2415919104⟩, 28, [], 28⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726568210 2415919104 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 78841 (mod 262144): B = 726605074 (mod 2415919104), clock 28, endpoint 38839835 + 129140163 z. -/
def route473 : Chain :=
  ⟨⟨726605074, 2415919104⟩, 28, [], 28⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726605074 2415919104 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 78877 (mod 262144): B = 726936850 (mod 2415919104), clock 28, endpoint 116572709 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨726936850, 2415919104⟩, 28, [], 28⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726936850 2415919104 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 78993 (mod 262144): B = 728005906 (mod 2415919104), clock 28, endpoint 38914715 + 129140163 z. -/
def route475 : Chain :=
  ⟨⟨728005906, 2415919104⟩, 28, [], 28⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728005906 2415919104 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 79003 (mod 262144): B = 728098066 (mod 2415919104), clock 28, endpoint 12973214 + 43046721 z. -/
def route476 : Chain :=
  ⟨⟨728098066, 2415919104⟩, 28, [], 28⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 728098066 2415919104 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 79453 (mod 262144): B = 732245266 (mod 2415919104), clock 28, endpoint 39141326 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨732245266, 2415919104⟩, 28, [], 28⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732245266 2415919104 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 79688 (mod 262144): B = 734411026 (mod 2415919104), clock 28, endpoint 39257093 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨734411026, 2415919104⟩, 28, [], 28⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734411026 2415919104 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 80308 (mod 262144): B = 740124946 (mod 2415919104), clock 28, endpoint 118687571 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨740124946, 2415919104⟩, 28, [], 28⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 740124946 2415919104 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 80666 (mod 262144): B = 743424274 (mod 2415919104), clock 28, endpoint 119216657 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨743424274, 2415919104⟩, 28, [], 28⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743424274 2415919104 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 80693 (mod 262144): B = 743673106 (mod 2415919104), clock 28, endpoint 119256563 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨743673106, 2415919104⟩, 28, [], 28⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743673106 2415919104 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 81118 (mod 262144): B = 747589906 (mod 2415919104), clock 28, endpoint 119884664 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨747589906, 2415919104⟩, 28, [], 28⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747589906 2415919104 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 81143 (mod 262144): B = 747820306 (mod 2415919104), clock 28, endpoint 39973871 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨747820306, 2415919104⟩, 28, [], 28⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747820306 2415919104 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 81230 (mod 262144): B = 748622098 (mod 2415919104), clock 28, endpoint 360150563 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨748622098, 2415919104⟩, 28, [], 28⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748622098 2415919104 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 81330 (mod 262144): B = 749543698 (mod 2415919104), clock 28, endpoint 360593930 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨749543698, 2415919104⟩, 28, [], 28⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749543698 2415919104 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 81356 (mod 262144): B = 749783314 (mod 2415919104), clock 28, endpoint 120236402 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨749783314, 2415919104⟩, 28, [], 28⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749783314 2415919104 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 81438 (mod 262144): B = 750539026 (mod 2415919104), clock 28, endpoint 13373066 + 43046721 z. -/
def route487 : Chain :=
  ⟨⟨750539026, 2415919104⟩, 28, [], 28⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750539026 2415919104 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 81595 (mod 262144): B = 751985938 (mod 2415919104), clock 28, endpoint 40196540 + 129140163 z. -/
def route488 : Chain :=
  ⟨⟨751985938, 2415919104⟩, 28, [], 28⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751985938 2415919104 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 81697 (mod 262144): B = 752925970 (mod 2415919104), clock 28, endpoint 120740363 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨752925970, 2415919104⟩, 28, [], 28⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752925970 2415919104 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 81874 (mod 262144): B = 754557202 (mod 2415919104), clock 28, endpoint 121001951 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨754557202, 2415919104⟩, 28, [], 28⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754557202 2415919104 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 81979 (mod 262144): B = 755524882 (mod 2415919104), clock 28, endpoint 121157129 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨755524882, 2415919104⟩, 28, [], 28⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755524882 2415919104 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 82000 (mod 262144): B = 755718418 (mod 2415919104), clock 28, endpoint 13465352 + 43046721 z. -/
def route492 : Chain :=
  ⟨⟨755718418, 2415919104⟩, 28, [], 28⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755718418 2415919104 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 82060 (mod 262144): B = 756271378 (mod 2415919104), clock 28, endpoint 121276838 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨756271378, 2415919104⟩, 28, [], 28⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756271378 2415919104 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 82218 (mod 262144): B = 757727506 (mod 2415919104), clock 28, endpoint 40503449 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨757727506, 2415919104⟩, 28, [], 28⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757727506 2415919104 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 82623 (mod 262144): B = 761459986 (mod 2415919104), clock 28, endpoint 13567655 + 43046721 z. -/
def route495 : Chain :=
  ⟨⟨761459986, 2415919104⟩, 28, [], 28⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761459986 2415919104 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 82741 (mod 262144): B = 762547474 (mod 2415919104), clock 28, endpoint 13587032 + 43046721 z. -/
def route496 : Chain :=
  ⟨⟨762547474, 2415919104⟩, 28, [], 28⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762547474 2415919104 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 82778 (mod 262144): B = 762888466 (mod 2415919104), clock 28, endpoint 122337965 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨762888466, 2415919104⟩, 28, [], 28⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762888466 2415919104 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 82809 (mod 262144): B = 763174162 (mod 2415919104), clock 28, endpoint 367151336 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨763174162, 2415919104⟩, 28, [], 28⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763174162 2415919104 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 83154 (mod 262144): B = 766353682 (mod 2415919104), clock 28, endpoint 122893652 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨766353682, 2415919104⟩, 28, [], 28⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 766353682 2415919104 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 83293 (mod 262144): B = 767634706 (mod 2415919104), clock 28, endpoint 41033027 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨767634706, 2415919104⟩, 28, [], 28⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767634706 2415919104 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 83665 (mod 262144): B = 771063058 (mod 2415919104), clock 28, endpoint 41216285 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨771063058, 2415919104⟩, 28, [], 28⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771063058 2415919104 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 83668 (mod 262144): B = 771090706 (mod 2415919104), clock 28, endpoint 123653288 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨771090706, 2415919104⟩, 28, [], 28⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 771090706 2415919104 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 84143 (mod 262144): B = 775468306 (mod 2415919104), clock 28, endpoint 4605752 + 14348907 z. -/
def route503 : Chain :=
  ⟨⟨775468306, 2415919104⟩, 28, [], 28⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 775468306 2415919104 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 84269 (mod 262144): B = 776629522 (mod 2415919104), clock 28, endpoint 41513834 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨776629522, 2415919104⟩, 28, [], 28⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 776629522 2415919104 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 84549 (mod 262144): B = 779210002 (mod 2415919104), clock 28, endpoint 13883924 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨779210002, 2415919104⟩, 28, [], 28⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779210002 2415919104 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 84624 (mod 262144): B = 779901202 (mod 2415919104), clock 28, endpoint 125066153 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨779901202, 2415919104⟩, 28, [], 28⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779901202 2415919104 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 84767 (mod 262144): B = 781219090 (mod 2415919104), clock 28, endpoint 41759165 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨781219090, 2415919104⟩, 28, [], 28⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781219090 2415919104 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 84773 (mod 262144): B = 781274386 (mod 2415919104), clock 28, endpoint 13920707 + 43046721 z. -/
def route508 : Chain :=
  ⟨⟨781274386, 2415919104⟩, 28, [], 28⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781274386 2415919104 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 84778 (mod 262144): B = 781320466 (mod 2415919104), clock 28, endpoint 41764583 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨781320466, 2415919104⟩, 28, [], 28⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781320466 2415919104 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 84925 (mod 262144): B = 782675218 (mod 2415919104), clock 28, endpoint 4648556 + 14348907 z. -/
def route510 : Chain :=
  ⟨⟨782675218, 2415919104⟩, 28, [], 28⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782675218 2415919104 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 85076 (mod 262144): B = 784066834 (mod 2415919104), clock 28, endpoint 125734160 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨784066834, 2415919104⟩, 28, [], 28⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784066834 2415919104 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 85528 (mod 262144): B = 788232466 (mod 2415919104), clock 28, endpoint 126402167 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨788232466, 2415919104⟩, 28, [], 28⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788232466 2415919104 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 85682 (mod 262144): B = 789651730 (mod 2415919104), clock 28, endpoint 42209921 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨789651730, 2415919104⟩, 28, [], 28⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789651730 2415919104 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 85697 (mod 262144): B = 789789970 (mod 2415919104), clock 28, endpoint 379955792 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨789789970, 2415919104⟩, 28, [], 28⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789789970 2415919104 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 85716 (mod 262144): B = 789965074 (mod 2415919104), clock 28, endpoint 380040032 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨789965074, 2415919104⟩, 28, [], 28⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789965074 2415919104 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 85799 (mod 262144): B = 790730002 (mod 2415919104), clock 28, endpoint 14089187 + 43046721 z. -/
def route516 : Chain :=
  ⟨⟨790730002, 2415919104⟩, 28, [], 28⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790730002 2415919104 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 85842 (mod 262144): B = 791126290 (mod 2415919104), clock 28, endpoint 42288743 + 129140163 z. -/
def route517 : Chain :=
  ⟨⟨791126290, 2415919104⟩, 28, [], 28⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 791126290 2415919104 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 86137 (mod 262144): B = 793845010 (mod 2415919104), clock 28, endpoint 127302203 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨793845010, 2415919104⟩, 28, [], 28⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 793845010 2415919104 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 86176 (mod 262144): B = 794204434 (mod 2415919104), clock 28, endpoint 42453281 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨794204434, 2415919104⟩, 28, [], 28⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794204434 2415919104 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 86248 (mod 262144): B = 794867986 (mod 2415919104), clock 28, endpoint 42488750 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨794867986, 2415919104⟩, 28, [], 28⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794867986 2415919104 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 86738 (mod 262144): B = 799383826 (mod 2415919104), clock 28, endpoint 42730139 + 129140163 z. -/
def route521 : Chain :=
  ⟨⟨799383826, 2415919104⟩, 28, [], 28⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799383826 2415919104 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 86752 (mod 262144): B = 799512850 (mod 2415919104), clock 28, endpoint 14245679 + 43046721 z. -/
def route522 : Chain :=
  ⟨⟨799512850, 2415919104⟩, 28, [], 28⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799512850 2415919104 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 86838 (mod 262144): B = 800305426 (mod 2415919104), clock 28, endpoint 42779402 + 129140163 z. -/
def route523 : Chain :=
  ⟨⟨800305426, 2415919104⟩, 28, [], 28⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800305426 2415919104 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 87182 (mod 262144): B = 803475730 (mod 2415919104), clock 28, endpoint 128846600 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨803475730, 2415919104⟩, 28, [], 28⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803475730 2415919104 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 87261 (mod 262144): B = 804203794 (mod 2415919104), clock 28, endpoint 14329262 + 43046721 z. -/
def route525 : Chain :=
  ⟨⟨804203794, 2415919104⟩, 28, [], 28⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 804203794 2415919104 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 87778 (mod 262144): B = 808968466 (mod 2415919104), clock 28, endpoint 129727424 + 387420489 z. -/
def route526 : Chain :=
  ⟨⟨808968466, 2415919104⟩, 28, [], 28⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808968466 2415919104 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 87809 (mod 262144): B = 809254162 (mod 2415919104), clock 28, endpoint 389319716 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨809254162, 2415919104⟩, 28, [], 28⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809254162 2415919104 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 87878 (mod 262144): B = 809890066 (mod 2415919104), clock 28, endpoint 129875213 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨809890066, 2415919104⟩, 28, [], 28⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809890066 2415919104 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 87925 (mod 262144): B = 810323218 (mod 2415919104), clock 28, endpoint 129944675 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨810323218, 2415919104⟩, 28, [], 28⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810323218 2415919104 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 88102 (mod 262144): B = 811954450 (mod 2415919104), clock 28, endpoint 43402088 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨811954450, 2415919104⟩, 28, [], 28⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811954450 2415919104 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 88246 (mod 262144): B = 813281554 (mod 2415919104), clock 28, endpoint 43473026 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨813281554, 2415919104⟩, 28, [], 28⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813281554 2415919104 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 88281 (mod 262144): B = 813604114 (mod 2415919104), clock 28, endpoint 130470803 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨813604114, 2415919104⟩, 28, [], 28⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813604114 2415919104 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 88660 (mod 262144): B = 817096978 (mod 2415919104), clock 28, endpoint 43676975 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨817096978, 2415919104⟩, 28, [], 28⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817096978 2415919104 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 88736 (mod 262144): B = 817797394 (mod 2415919104), clock 28, endpoint 43714415 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨817797394, 2415919104⟩, 28, [], 28⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817797394 2415919104 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 88829 (mod 262144): B = 818654482 (mod 2415919104), clock 28, endpoint 1181526203 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨818654482, 2415919104⟩, 28, [], 28⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818654482 2415919104 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 89134 (mod 262144): B = 821465362 (mod 2415919104), clock 28, endpoint 14636828 + 43046721 z. -/
def route536 : Chain :=
  ⟨⟨821465362, 2415919104⟩, 28, [], 28⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821465362 2415919104 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 89568 (mod 262144): B = 825465106 (mod 2415919104), clock 28, endpoint 44124284 + 129140163 z. -/
def route537 : Chain :=
  ⟨⟨825465106, 2415919104⟩, 28, [], 28⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825465106 2415919104 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 89697 (mod 262144): B = 826653970 (mod 2415919104), clock 28, endpoint 44187833 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨826653970, 2415919104⟩, 28, [], 28⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826653970 2415919104 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 89838 (mod 262144): B = 827953426 (mod 2415919104), clock 28, endpoint 132771881 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨827953426, 2415919104⟩, 28, [], 28⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827953426 2415919104 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 89849 (mod 262144): B = 828054802 (mod 2415919104), clock 28, endpoint 44262713 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨828054802, 2415919104⟩, 28, [], 28⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828054802 2415919104 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 89925 (mod 262144): B = 828755218 (mod 2415919104), clock 28, endpoint 44300153 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨828755218, 2415919104⟩, 28, [], 28⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 828755218 2415919104 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 90084 (mod 262144): B = 830220562 (mod 2415919104), clock 28, endpoint 133135442 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨830220562, 2415919104⟩, 28, [], 28⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830220562 2415919104 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 90206 (mod 262144): B = 831344914 (mod 2415919104), clock 28, endpoint 44438582 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨831344914, 2415919104⟩, 28, [], 28⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831344914 2415919104 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 90242 (mod 262144): B = 831676690 (mod 2415919104), clock 28, endpoint 133368950 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨831676690, 2415919104⟩, 28, [], 28⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831676690 2415919104 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 90260 (mod 262144): B = 831842578 (mod 2415919104), clock 28, endpoint 133395551 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨831842578, 2415919104⟩, 28, [], 28⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831842578 2415919104 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 90377 (mod 262144): B = 832920850 (mod 2415919104), clock 28, endpoint 44522822 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨832920850, 2415919104⟩, 28, [], 28⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 832920850 2415919104 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 90543 (mod 262144): B = 834450706 (mod 2415919104), clock 28, endpoint 14868200 + 43046721 z. -/
def route547 : Chain :=
  ⟨⟨834450706, 2415919104⟩, 28, [], 28⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834450706 2415919104 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 90561 (mod 262144): B = 834616594 (mod 2415919104), clock 28, endpoint 133840397 + 387420489 z. -/
def route548 : Chain :=
  ⟨⟨834616594, 2415919104⟩, 28, [], 28⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834616594 2415919104 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 90650 (mod 262144): B = 835436818 (mod 2415919104), clock 28, endpoint 133971929 + 387420489 z. -/
def route549 : Chain :=
  ⟨⟨835436818, 2415919104⟩, 28, [], 28⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835436818 2415919104 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 90694 (mod 262144): B = 835842322 (mod 2415919104), clock 28, endpoint 134036957 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨835842322, 2415919104⟩, 28, [], 28⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835842322 2415919104 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 90757 (mod 262144): B = 836422930 (mod 2415919104), clock 28, endpoint 44710022 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨836422930, 2415919104⟩, 28, [], 28⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836422930 2415919104 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 91109 (mod 262144): B = 839666962 (mod 2415919104), clock 28, endpoint 14961143 + 43046721 z. -/
def route552 : Chain :=
  ⟨⟨839666962, 2415919104⟩, 28, [], 28⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839666962 2415919104 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 91333 (mod 262144): B = 841731346 (mod 2415919104), clock 28, endpoint 14997926 + 43046721 z. -/
def route553 : Chain :=
  ⟨⟨841731346, 2415919104⟩, 28, [], 28⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841731346 2415919104 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 91634 (mod 262144): B = 844505362 (mod 2415919104), clock 28, endpoint 406278524 + 1162261467 z. -/
def route554 : Chain :=
  ⟨⟨844505362, 2415919104⟩, 28, [], 28⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844505362 2415919104 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 91641 (mod 262144): B = 844569874 (mod 2415919104), clock 28, endpoint 135436520 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨844569874, 2415919104⟩, 28, [], 28⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844569874 2415919104 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 91982 (mod 262144): B = 847712530 (mod 2415919104), clock 28, endpoint 135940481 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨847712530, 2415919104⟩, 28, [], 28⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847712530 2415919104 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 92281 (mod 262144): B = 850468114 (mod 2415919104), clock 28, endpoint 409147112 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨850468114, 2415919104⟩, 28, [], 28⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850468114 2415919104 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 92288 (mod 262144): B = 850532626 (mod 2415919104), clock 28, endpoint 136392716 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨850532626, 2415919104⟩, 28, [], 28⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850532626 2415919104 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 92533 (mod 262144): B = 852790546 (mod 2415919104), clock 28, endpoint 410264399 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨852790546, 2415919104⟩, 28, [], 28⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 852790546 2415919104 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 92575 (mod 262144): B = 853177618 (mod 2415919104), clock 28, endpoint 15201875 + 43046721 z. -/
def route560 : Chain :=
  ⟨⟨853177618, 2415919104⟩, 28, [], 28⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853177618 2415919104 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 92740 (mod 262144): B = 854698258 (mod 2415919104), clock 28, endpoint 137060723 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨854698258, 2415919104⟩, 28, [], 28⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854698258 2415919104 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 93013 (mod 262144): B = 857214226 (mod 2415919104), clock 28, endpoint 412392566 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨857214226, 2415919104⟩, 28, [], 28⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857214226 2415919104 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 93203 (mod 262144): B = 858965266 (mod 2415919104), clock 28, endpoint 45914996 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨858965266, 2415919104⟩, 28, [], 28⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858965266 2415919104 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 93294 (mod 262144): B = 859803922 (mod 2415919104), clock 28, endpoint 413638427 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨859803922, 2415919104⟩, 28, [], 28⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859803922 2415919104 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 93317 (mod 262144): B = 860015890 (mod 2415919104), clock 28, endpoint 45971156 + 129140163 z. -/
def route565 : Chain :=
  ⟨⟨860015890, 2415919104⟩, 28, [], 28⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860015890 2415919104 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 93655 (mod 262144): B = 863130898 (mod 2415919104), clock 28, endpoint 46137665 + 129140163 z. -/
def route566 : Chain :=
  ⟨⟨863130898, 2415919104⟩, 28, [], 28⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863130898 2415919104 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 93689 (mod 262144): B = 863444242 (mod 2415919104), clock 28, endpoint 415389728 + 1162261467 z. -/
def route567 : Chain :=
  ⟨⟨863444242, 2415919104⟩, 28, [], 28⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863444242 2415919104 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 93821 (mod 262144): B = 864660754 (mod 2415919104), clock 28, endpoint 15406481 + 43046721 z. -/
def route568 : Chain :=
  ⟨⟨864660754, 2415919104⟩, 28, [], 28⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864660754 2415919104 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 93921 (mod 262144): B = 865582354 (mod 2415919104), clock 28, endpoint 46268705 + 129140163 z. -/
def route569 : Chain :=
  ⟨⟨865582354, 2415919104⟩, 28, [], 28⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 865582354 2415919104 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 94045 (mod 262144): B = 866725138 (mod 2415919104), clock 28, endpoint 15443264 + 43046721 z. -/
def route570 : Chain :=
  ⟨⟨866725138, 2415919104⟩, 28, [], 28⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866725138 2415919104 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 94738 (mod 262144): B = 873111826 (mod 2415919104), clock 28, endpoint 140013551 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨873111826, 2415919104⟩, 28, [], 28⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873111826 2415919104 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 95009 (mod 262144): B = 875609362 (mod 2415919104), clock 28, endpoint 140414060 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨875609362, 2415919104⟩, 28, [], 28⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875609362 2415919104 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 95053 (mod 262144): B = 876014866 (mod 2415919104), clock 28, endpoint 46826363 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨876014866, 2415919104⟩, 28, [], 28⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 876014866 2415919104 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 95182 (mod 262144): B = 877203730 (mod 2415919104), clock 28, endpoint 46889912 + 129140163 z. -/
def route574 : Chain :=
  ⟨⟨877203730, 2415919104⟩, 28, [], 28⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 877203730 2415919104 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 95910 (mod 262144): B = 883912978 (mod 2415919104), clock 28, endpoint 15749516 + 43046721 z. -/
def route575 : Chain :=
  ⟨⟨883912978, 2415919104⟩, 28, [], 28⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883912978 2415919104 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 96173 (mod 262144): B = 886336786 (mod 2415919104), clock 28, endpoint 142134326 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨886336786, 2415919104⟩, 28, [], 28⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886336786 2415919104 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 96317 (mod 262144): B = 887663890 (mod 2415919104), clock 28, endpoint 15816350 + 43046721 z. -/
def route577 : Chain :=
  ⟨⟨887663890, 2415919104⟩, 28, [], 28⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887663890 2415919104 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 96346 (mod 262144): B = 887931154 (mod 2415919104), clock 28, endpoint 1281510011 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨887931154, 2415919104⟩, 28, [], 28⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887931154 2415919104 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 96485 (mod 262144): B = 889212178 (mod 2415919104), clock 28, endpoint 47531810 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨889212178, 2415919104⟩, 28, [], 28⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889212178 2415919104 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 96799 (mod 262144): B = 892106002 (mod 2415919104), clock 28, endpoint 5298500 + 14348907 z. -/
def route580 : Chain :=
  ⟨⟨892106002, 2415919104⟩, 28, [], 28⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892106002 2415919104 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 96937 (mod 262144): B = 893377810 (mod 2415919104), clock 28, endpoint 47754479 + 129140163 z. -/
def route581 : Chain :=
  ⟨⟨893377810, 2415919104⟩, 28, [], 28⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893377810 2415919104 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 97096 (mod 262144): B = 894843154 (mod 2415919104), clock 28, endpoint 143498420 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨894843154, 2415919104⟩, 28, [], 28⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894843154 2415919104 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 97146 (mod 262144): B = 895303954 (mod 2415919104), clock 28, endpoint 47857439 + 129140163 z. -/
def route583 : Chain :=
  ⟨⟨895303954, 2415919104⟩, 28, [], 28⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895303954 2415919104 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 97703 (mod 262144): B = 900437266 (mod 2415919104), clock 28, endpoint 5347982 + 14348907 z. -/
def route584 : Chain :=
  ⟨⟨900437266, 2415919104⟩, 28, [], 28⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900437266 2415919104 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 97716 (mod 262144): B = 900557074 (mod 2415919104), clock 28, endpoint 144414713 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨900557074, 2415919104⟩, 28, [], 28⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900557074 2415919104 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 97769 (mod 262144): B = 901045522 (mod 2415919104), clock 28, endpoint 48164348 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨901045522, 2415919104⟩, 28, [], 28⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901045522 2415919104 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 97893 (mod 262144): B = 902188306 (mod 2415919104), clock 28, endpoint 16075145 + 43046721 z. -/
def route587 : Chain :=
  ⟨⟨902188306, 2415919104⟩, 28, [], 28⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902188306 2415919104 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 98158 (mod 262144): B = 904630546 (mod 2415919104), clock 28, endpoint 145067942 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨904630546, 2415919104⟩, 28, [], 28⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904630546 2415919104 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 98179 (mod 262144): B = 904824082 (mod 2415919104), clock 28, endpoint 48366326 + 129140163 z. -/
def route589 : Chain :=
  ⟨⟨904824082, 2415919104⟩, 28, [], 28⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 904824082 2415919104 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 98502 (mod 262144): B = 907800850 (mod 2415919104), clock 28, endpoint 48525446 + 129140163 z. -/
def route590 : Chain :=
  ⟨⟨907800850, 2415919104⟩, 28, [], 28⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907800850 2415919104 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 98722 (mod 262144): B = 909828370 (mod 2415919104), clock 28, endpoint 437704418 + 1162261467 z. -/
def route591 : Chain :=
  ⟨⟨909828370, 2415919104⟩, 28, [], 28⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909828370 2415919104 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 98729 (mod 262144): B = 909892882 (mod 2415919104), clock 28, endpoint 145911818 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨909892882, 2415919104⟩, 28, [], 28⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909892882 2415919104 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 98859 (mod 262144): B = 911090962 (mod 2415919104), clock 28, endpoint 48701315 + 129140163 z. -/
def route593 : Chain :=
  ⟨⟨911090962, 2415919104⟩, 28, [], 28⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911090962 2415919104 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 99552 (mod 262144): B = 917477650 (mod 2415919104), clock 28, endpoint 147128123 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨917477650, 2415919104⟩, 28, [], 28⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917477650 2415919104 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 99666 (mod 262144): B = 918528274 (mod 2415919104), clock 28, endpoint 147296603 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨918528274, 2415919104⟩, 28, [], 28⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918528274 2415919104 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 99706 (mod 262144): B = 918896914 (mod 2415919104), clock 28, endpoint 49118573 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨918896914, 2415919104⟩, 28, [], 28⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918896914 2415919104 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 99752 (mod 262144): B = 919320850 (mod 2415919104), clock 28, endpoint 147423701 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨919320850, 2415919104⟩, 28, [], 28⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919320850 2415919104 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 99970 (mod 262144): B = 921329938 (mod 2415919104), clock 28, endpoint 147745883 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨921329938, 2415919104⟩, 28, [], 28⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921329938 2415919104 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 100306 (mod 262144): B = 924426514 (mod 2415919104), clock 28, endpoint 444727361 + 1162261467 z. -/
def route599 : Chain :=
  ⟨⟨924426514, 2415919104⟩, 28, [], 28⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924426514 2415919104 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 100361 (mod 262144): B = 924933394 (mod 2415919104), clock 28, endpoint 1334913635 + 3486784401 z. -/
def route600 : Chain :=
  ⟨⟨924933394, 2415919104⟩, 28, [], 28⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924933394 2415919104 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 100415 (mod 262144): B = 925431058 (mod 2415919104), clock 28, endpoint 5496428 + 14348907 z. -/
def route601 : Chain :=
  ⟨⟨925431058, 2415919104⟩, 28, [], 28⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925431058 2415919104 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 100519 (mod 262144): B = 926389522 (mod 2415919104), clock 28, endpoint 16506362 + 43046721 z. -/
def route602 : Chain :=
  ⟨⟨926389522, 2415919104⟩, 28, [], 28⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926389522 2415919104 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 100599 (mod 262144): B = 927126802 (mod 2415919104), clock 28, endpoint 49558493 + 129140163 z. -/
def route603 : Chain :=
  ⟨⟨927126802, 2415919104⟩, 28, [], 28⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927126802 2415919104 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 100667 (mod 262144): B = 927753490 (mod 2415919104), clock 28, endpoint 49591991 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨927753490, 2415919104⟩, 28, [], 28⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927753490 2415919104 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 100696 (mod 262144): B = 928020754 (mod 2415919104), clock 28, endpoint 446456492 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨928020754, 2415919104⟩, 28, [], 28⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928020754 2415919104 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 100990 (mod 262144): B = 930730258 (mod 2415919104), clock 28, endpoint 49751111 + 129140163 z. -/
def route606 : Chain :=
  ⟨⟨930730258, 2415919104⟩, 28, [], 28⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 930730258 2415919104 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 101051 (mod 262144): B = 931292434 (mod 2415919104), clock 28, endpoint 49781162 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨931292434, 2415919104⟩, 28, [], 28⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931292434 2415919104 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 101193 (mod 262144): B = 932601106 (mod 2415919104), clock 28, endpoint 149553344 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨932601106, 2415919104⟩, 28, [], 28⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932601106 2415919104 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 101823 (mod 262144): B = 938407186 (mod 2415919104), clock 28, endpoint 50161472 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨938407186, 2415919104⟩, 28, [], 28⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938407186 2415919104 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 101845 (mod 262144): B = 938609938 (mod 2415919104), clock 28, endpoint 50172311 + 129140163 z. -/
def route610 : Chain :=
  ⟨⟨938609938, 2415919104⟩, 28, [], 28⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938609938 2415919104 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 102018 (mod 262144): B = 940204306 (mod 2415919104), clock 28, endpoint 16752512 + 43046721 z. -/
def route611 : Chain :=
  ⟨⟨940204306, 2415919104⟩, 28, [], 28⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940204306 2415919104 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 102077 (mod 262144): B = 940748050 (mod 2415919104), clock 28, endpoint 50286602 + 129140163 z. -/
def route612 : Chain :=
  ⟨⟨940748050, 2415919104⟩, 28, [], 28⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940748050 2415919104 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 102110 (mod 262144): B = 941052178 (mod 2415919104), clock 28, endpoint 150908570 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨941052178, 2415919104⟩, 28, [], 28⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941052178 2415919104 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 102130 (mod 262144): B = 941236498 (mod 2415919104), clock 28, endpoint 452814383 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨941236498, 2415919104⟩, 28, [], 28⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 941236498 2415919104 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 102551 (mod 262144): B = 945116434 (mod 2415919104), clock 28, endpoint 50520107 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨945116434, 2415919104⟩, 28, [], 28⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 945116434 2415919104 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 102760 (mod 262144): B = 947042578 (mod 2415919104), clock 28, endpoint 50623067 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨947042578, 2415919104⟩, 28, [], 28⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947042578 2415919104 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 102787 (mod 262144): B = 947291410 (mod 2415919104), clock 28, endpoint 151909103 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨947291410, 2415919104⟩, 28, [], 28⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 947291410 2415919104 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 102874 (mod 262144): B = 948093202 (mod 2415919104), clock 28, endpoint 50679227 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨948093202, 2415919104⟩, 28, [], 28⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948093202 2415919104 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 102876 (mod 262144): B = 948111634 (mod 2415919104), clock 28, endpoint 152040635 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨948111634, 2415919104⟩, 28, [], 28⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948111634 2415919104 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 102877 (mod 262144): B = 948120850 (mod 2415919104), clock 28, endpoint 16893569 + 43046721 z. -/
def route620 : Chain :=
  ⟨⟨948120850, 2415919104⟩, 28, [], 28⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948120850 2415919104 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 103001 (mod 262144): B = 949263634 (mod 2415919104), clock 28, endpoint 152225372 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨949263634, 2415919104⟩, 28, [], 28⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 949263634 2415919104 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 103396 (mod 262144): B = 952903954 (mod 2415919104), clock 28, endpoint 152809139 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨952903954, 2415919104⟩, 28, [], 28⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952903954 2415919104 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 103933 (mod 262144): B = 957852946 (mod 2415919104), clock 28, endpoint 5688992 + 14348907 z. -/
def route623 : Chain :=
  ⟨⟨957852946, 2415919104⟩, 28, [], 28⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957852946 2415919104 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 103962 (mod 262144): B = 958120210 (mod 2415919104), clock 28, endpoint 153645626 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨958120210, 2415919104⟩, 28, [], 28⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 958120210 2415919104 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 104164 (mod 262144): B = 959981842 (mod 2415919104), clock 28, endpoint 461832479 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨959981842, 2415919104⟩, 28, [], 28⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959981842 2415919104 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 104239 (mod 262144): B = 960673042 (mod 2415919104), clock 28, endpoint 51351671 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨960673042, 2415919104⟩, 28, [], 28⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960673042 2415919104 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 104664 (mod 262144): B = 964589842 (mod 2415919104), clock 28, endpoint 464049317 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨964589842, 2415919104⟩, 28, [], 28⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964589842 2415919104 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 104666 (mod 262144): B = 964608274 (mod 2415919104), clock 28, endpoint 154686062 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨964608274, 2415919104⟩, 28, [], 28⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964608274 2415919104 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 104690 (mod 262144): B = 964829458 (mod 2415919104), clock 28, endpoint 154721531 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨964829458, 2415919104⟩, 28, [], 28⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964829458 2415919104 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 105003 (mod 262144): B = 967714066 (mod 2415919104), clock 28, endpoint 155184113 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨967714066, 2415919104⟩, 28, [], 28⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967714066 2415919104 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 105134 (mod 262144): B = 968921362 (mod 2415919104), clock 28, endpoint 51792572 + 129140163 z. -/
def route631 : Chain :=
  ⟨⟨968921362, 2415919104⟩, 28, [], 28⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968921362 2415919104 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 105170 (mod 262144): B = 969253138 (mod 2415919104), clock 28, endpoint 155430920 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨969253138, 2415919104⟩, 28, [], 28⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969253138 2415919104 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 105489 (mod 262144): B = 972193042 (mod 2415919104), clock 28, endpoint 155902367 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨972193042, 2415919104⟩, 28, [], 28⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972193042 2415919104 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 105601 (mod 262144): B = 973225234 (mod 2415919104), clock 28, endpoint 468203672 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨973225234, 2415919104⟩, 28, [], 28⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973225234 2415919104 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 106068 (mod 262144): B = 977529106 (mod 2415919104), clock 28, endpoint 156758066 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨977529106, 2415919104⟩, 28, [], 28⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977529106 2415919104 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 106245 (mod 262144): B = 979160338 (mod 2415919104), clock 28, endpoint 157019654 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨979160338, 2415919104⟩, 28, [], 28⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979160338 2415919104 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 106261 (mod 262144): B = 979307794 (mod 2415919104), clock 28, endpoint 17449256 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨979307794, 2415919104⟩, 28, [], 28⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979307794 2415919104 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 106352 (mod 262144): B = 980146450 (mod 2415919104), clock 28, endpoint 5821400 + 14348907 z. -/
def route638 : Chain :=
  ⟨⟨980146450, 2415919104⟩, 28, [], 28⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980146450 2415919104 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 106589 (mod 262144): B = 982330642 (mod 2415919104), clock 28, endpoint 52509350 + 129140163 z. -/
def route639 : Chain :=
  ⟨⟨982330642, 2415919104⟩, 28, [], 28⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982330642 2415919104 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 106645 (mod 262144): B = 982846738 (mod 2415919104), clock 28, endpoint 5837438 + 14348907 z. -/
def route640 : Chain :=
  ⟨⟨982846738, 2415919104⟩, 28, [], 28⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982846738 2415919104 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 107086 (mod 262144): B = 986910994 (mod 2415919104), clock 28, endpoint 158262560 + 387420489 z. -/
def route641 : Chain :=
  ⟨⟨986910994, 2415919104⟩, 28, [], 28⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986910994 2415919104 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 107113 (mod 262144): B = 987159826 (mod 2415919104), clock 28, endpoint 52767488 + 129140163 z. -/
def route642 : Chain :=
  ⟨⟨987159826, 2415919104⟩, 28, [], 28⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987159826 2415919104 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 107251 (mod 262144): B = 988431634 (mod 2415919104), clock 28, endpoint 52835471 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨988431634, 2415919104⟩, 28, [], 28⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988431634 2415919104 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 107668 (mod 262144): B = 992274706 (mod 2415919104), clock 28, endpoint 159122693 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨992274706, 2415919104⟩, 28, [], 28⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992274706 2415919104 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 107886 (mod 262144): B = 994283794 (mod 2415919104), clock 28, endpoint 159444875 + 387420489 z. -/
def route645 : Chain :=
  ⟨⟨994283794, 2415919104⟩, 28, [], 28⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 994283794 2415919104 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 108185 (mod 262144): B = 997039378 (mod 2415919104), clock 28, endpoint 159886763 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨997039378, 2415919104⟩, 28, [], 28⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997039378 2415919104 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 108221 (mod 262144): B = 997371154 (mod 2415919104), clock 28, endpoint 5923703 + 14348907 z. -/
def route647 : Chain :=
  ⟨⟨997371154, 2415919104⟩, 28, [], 28⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997371154 2415919104 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 108397 (mod 262144): B = 998993170 (mod 2415919104), clock 28, endpoint 53400026 + 129140163 z. -/
def route648 : Chain :=
  ⟨⟨998993170, 2415919104⟩, 28, [], 28⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 998993170 2415919104 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 108521 (mod 262144): B = 1000135954 (mod 2415919104), clock 28, endpoint 17820371 + 43046721 z. -/
def route649 : Chain :=
  ⟨⟨1000135954, 2415919104⟩, 28, [], 28⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000135954 2415919104 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 108640 (mod 262144): B = 1001232658 (mod 2415919104), clock 28, endpoint 53519735 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨1001232658, 2415919104⟩, 28, [], 28⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001232658 2415919104 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 109128 (mod 262144): B = 1005730066 (mod 2415919104), clock 28, endpoint 161280416 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨1005730066, 2415919104⟩, 28, [], 28⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005730066 2415919104 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 109301 (mod 262144): B = 1007324434 (mod 2415919104), clock 28, endpoint 53845364 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨1007324434, 2415919104⟩, 28, [], 28⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007324434 2415919104 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 109437 (mod 262144): B = 1008577810 (mod 2415919104), clock 28, endpoint 17970788 + 43046721 z. -/
def route653 : Chain :=
  ⟨⟨1008577810, 2415919104⟩, 28, [], 28⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008577810 2415919104 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 109485 (mod 262144): B = 1009020178 (mod 2415919104), clock 28, endpoint 161808023 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨1009020178, 2415919104⟩, 28, [], 28⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009020178 2415919104 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 109504 (mod 262144): B = 1009195282 (mod 2415919104), clock 28, endpoint 161836103 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨1009195282, 2415919104⟩, 28, [], 28⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009195282 2415919104 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 109753 (mod 262144): B = 1011490066 (mod 2415919104), clock 28, endpoint 54068033 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨1011490066, 2415919104⟩, 28, [], 28⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011490066 2415919104 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 109934 (mod 262144): B = 1013158162 (mod 2415919104), clock 28, endpoint 18052400 + 43046721 z. -/
def route657 : Chain :=
  ⟨⟨1013158162, 2415919104⟩, 28, [], 28⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013158162 2415919104 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 109996 (mod 262144): B = 1013729554 (mod 2415919104), clock 28, endpoint 54187742 + 129140163 z. -/
def route658 : Chain :=
  ⟨⟨1013729554, 2415919104⟩, 28, [], 28⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1013729554 2415919104 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 110224 (mod 262144): B = 1015830802 (mod 2415919104), clock 28, endpoint 54300062 + 129140163 z. -/
def route659 : Chain :=
  ⟨⟨1015830802, 2415919104⟩, 28, [], 28⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015830802 2415919104 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 110383 (mod 262144): B = 1017296146 (mod 2415919104), clock 28, endpoint 6042044 + 14348907 z. -/
def route660 : Chain :=
  ⟨⟨1017296146, 2415919104⟩, 28, [], 28⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017296146 2415919104 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 110408 (mod 262144): B = 1017526546 (mod 2415919104), clock 28, endpoint 163172117 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨1017526546, 2415919104⟩, 28, [], 28⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017526546 2415919104 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 110619 (mod 262144): B = 1019471122 (mod 2415919104), clock 28, endpoint 54494651 + 129140163 z. -/
def route662 : Chain :=
  ⟨⟨1019471122, 2415919104⟩, 28, [], 28⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019471122 2415919104 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 110676 (mod 262144): B = 1019996434 (mod 2415919104), clock 28, endpoint 54522731 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨1019996434, 2415919104⟩, 28, [], 28⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019996434 2415919104 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 110733 (mod 262144): B = 1020521746 (mod 2415919104), clock 28, endpoint 54550811 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨1020521746, 2415919104⟩, 28, [], 28⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020521746 2415919104 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 111086 (mod 262144): B = 1023774994 (mod 2415919104), clock 28, endpoint 492522383 + 1162261467 z. -/
def route665 : Chain :=
  ⟨⟨1023774994, 2415919104⟩, 28, [], 28⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023774994 2415919104 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 111170 (mod 262144): B = 1024549138 (mod 2415919104), clock 28, endpoint 54766091 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨1024549138, 2415919104⟩, 28, [], 28⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024549138 2415919104 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 111538 (mod 262144): B = 1027940626 (mod 2415919104), clock 28, endpoint 494526404 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨1027940626, 2415919104⟩, 28, [], 28⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027940626 2415919104 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 111730 (mod 262144): B = 1029710098 (mod 2415919104), clock 28, endpoint 495377669 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨1029710098, 2415919104⟩, 28, [], 28⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1029710098 2415919104 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 112009 (mod 262144): B = 1032281362 (mod 2415919104), clock 28, endpoint 4469531987 + 10460353203 z. -/
def route669 : Chain :=
  ⟨⟨1032281362, 2415919104⟩, 28, [], 28⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032281362 2415919104 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 112087 (mod 262144): B = 1033000210 (mod 2415919104), clock 28, endpoint 165653498 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨1033000210, 2415919104⟩, 28, [], 28⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033000210 2415919104 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 112634 (mod 262144): B = 1038041362 (mod 2415919104), clock 28, endpoint 166461905 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨1038041362, 2415919104⟩, 28, [], 28⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038041362 2415919104 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 112953 (mod 262144): B = 1040981266 (mod 2415919104), clock 28, endpoint 166933352 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨1040981266, 2415919104⟩, 28, [], 28⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040981266 2415919104 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 113050 (mod 262144): B = 1041875218 (mod 2415919104), clock 28, endpoint 55692236 + 129140163 z. -/
def route673 : Chain :=
  ⟨⟨1041875218, 2415919104⟩, 28, [], 28⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041875218 2415919104 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 113088 (mod 262144): B = 1042225426 (mod 2415919104), clock 28, endpoint 55710956 + 129140163 z. -/
def route674 : Chain :=
  ⟨⟨1042225426, 2415919104⟩, 28, [], 28⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042225426 2415919104 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 113624 (mod 262144): B = 1047165202 (mod 2415919104), clock 28, endpoint 167925017 + 387420489 z. -/
def route675 : Chain :=
  ⟨⟨1047165202, 2415919104⟩, 28, [], 28⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047165202 2415919104 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 113673 (mod 262144): B = 1047616786 (mod 2415919104), clock 28, endpoint 55999145 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨1047616786, 2415919104⟩, 28, [], 28⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047616786 2415919104 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 113709 (mod 262144): B = 1047948562 (mod 2415919104), clock 28, endpoint 168050639 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨1047948562, 2415919104⟩, 28, [], 28⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047948562 2415919104 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 113951 (mod 262144): B = 1050178834 (mod 2415919104), clock 28, endpoint 56136098 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨1050178834, 2415919104⟩, 28, [], 28⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050178834 2415919104 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 114063 (mod 262144): B = 1051211026 (mod 2415919104), clock 28, endpoint 18730424 + 43046721 z. -/
def route679 : Chain :=
  ⟨⟨1051211026, 2415919104⟩, 28, [], 28⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1051211026 2415919104 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 114334 (mod 262144): B = 1053708562 (mod 2415919104), clock 28, endpoint 56324774 + 129140163 z. -/
def route680 : Chain :=
  ⟨⟨1053708562, 2415919104⟩, 28, [], 28⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053708562 2415919104 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 114577 (mod 262144): B = 1055948050 (mod 2415919104), clock 28, endpoint 56444483 + 129140163 z. -/
def route681 : Chain :=
  ⟨⟨1055948050, 2415919104⟩, 28, [], 28⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055948050 2415919104 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 114613 (mod 262144): B = 1056279826 (mod 2415919104), clock 28, endpoint 169386653 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨1056279826, 2415919104⟩, 28, [], 28⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056279826 2415919104 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 114857 (mod 262144): B = 1058528530 (mod 2415919104), clock 28, endpoint 18860807 + 43046721 z. -/
def route683 : Chain :=
  ⟨⟨1058528530, 2415919104⟩, 28, [], 28⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1058528530 2415919104 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 114959 (mod 262144): B = 1059468562 (mod 2415919104), clock 28, endpoint 169898006 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨1059468562, 2415919104⟩, 28, [], 28⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059468562 2415919104 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 114965 (mod 262144): B = 1059523858 (mod 2415919104), clock 28, endpoint 56635625 + 129140163 z. -/
def route685 : Chain :=
  ⟨⟨1059523858, 2415919104⟩, 28, [], 28⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059523858 2415919104 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 115257 (mod 262144): B = 1062214930 (mod 2415919104), clock 28, endpoint 56779472 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨1062214930, 2415919104⟩, 28, [], 28⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062214930 2415919104 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 115422 (mod 262144): B = 1063735570 (mod 2415919104), clock 28, endpoint 170582267 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨1063735570, 2415919104⟩, 28, [], 28⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063735570 2415919104 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 116107 (mod 262144): B = 1070048530 (mod 2415919104), clock 28, endpoint 19066070 + 43046721 z. -/
def route688 : Chain :=
  ⟨⟨1070048530, 2415919104⟩, 28, [], 28⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070048530 2415919104 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 116161 (mod 262144): B = 1070546194 (mod 2415919104), clock 28, endpoint 57224810 + 129140163 z. -/
def route689 : Chain :=
  ⟨⟨1070546194, 2415919104⟩, 28, [], 28⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070546194 2415919104 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 116203 (mod 262144): B = 1070933266 (mod 2415919104), clock 28, endpoint 57245501 + 129140163 z. -/
def route690 : Chain :=
  ⟨⟨1070933266, 2415919104⟩, 28, [], 28⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070933266 2415919104 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 116402 (mod 262144): B = 1072767250 (mod 2415919104), clock 28, endpoint 172030601 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨1072767250, 2415919104⟩, 28, [], 28⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072767250 2415919104 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 116608 (mod 262144): B = 1074665746 (mod 2415919104), clock 28, endpoint 19148339 + 43046721 z. -/
def route692 : Chain :=
  ⟨⟨1074665746, 2415919104⟩, 28, [], 28⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074665746 2415919104 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 116670 (mod 262144): B = 1075237138 (mod 2415919104), clock 28, endpoint 57475559 + 129140163 z. -/
def route693 : Chain :=
  ⟨⟨1075237138, 2415919104⟩, 28, [], 28⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075237138 2415919104 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 116877 (mod 262144): B = 1077144850 (mod 2415919104), clock 28, endpoint 172732601 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨1077144850, 2415919104⟩, 28, [], 28⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077144850 2415919104 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 117007 (mod 262144): B = 1078342930 (mod 2415919104), clock 28, endpoint 19213859 + 43046721 z. -/
def route695 : Chain :=
  ⟨⟨1078342930, 2415919104⟩, 28, [], 28⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078342930 2415919104 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 117574 (mod 262144): B = 1083568402 (mod 2415919104), clock 28, endpoint 57920897 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨1083568402, 2415919104⟩, 28, [], 28⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083568402 2415919104 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 117725 (mod 262144): B = 1084960018 (mod 2415919104), clock 28, endpoint 6443921 + 14348907 z. -/
def route697 : Chain :=
  ⟨⟨1084960018, 2415919104⟩, 28, [], 28⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084960018 2415919104 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 117730 (mod 262144): B = 1085006098 (mod 2415919104), clock 28, endpoint 57997748 + 129140163 z. -/
def route698 : Chain :=
  ⟨⟨1085006098, 2415919104⟩, 28, [], 28⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085006098 2415919104 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 118137 (mod 262144): B = 1088757010 (mod 2415919104), clock 28, endpoint 174594743 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨1088757010, 2415919104⟩, 28, [], 28⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088757010 2415919104 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 118186 (mod 262144): B = 1089208594 (mod 2415919104), clock 28, endpoint 174667160 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨1089208594, 2415919104⟩, 28, [], 28⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089208594 2415919104 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 118463 (mod 262144): B = 1091761426 (mod 2415919104), clock 28, endpoint 58358846 + 129140163 z. -/
def route701 : Chain :=
  ⟨⟨1091761426, 2415919104⟩, 28, [], 28⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091761426 2415919104 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 118763 (mod 262144): B = 1094526226 (mod 2415919104), clock 28, endpoint 58506635 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨1094526226, 2415919104⟩, 28, [], 28⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1094526226 2415919104 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 119380 (mod 262144): B = 1100212498 (mod 2415919104), clock 28, endpoint 176431763 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨1100212498, 2415919104⟩, 28, [], 28⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100212498 2415919104 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 119553 (mod 262144): B = 1101806866 (mod 2415919104), clock 28, endpoint 58895813 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨1101806866, 2415919104⟩, 28, [], 28⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101806866 2415919104 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 119646 (mod 262144): B = 1102663954 (mod 2415919104), clock 28, endpoint 176824883 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨1102663954, 2415919104⟩, 28, [], 28⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1102663954 2415919104 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 119986 (mod 262144): B = 1105797394 (mod 2415919104), clock 28, endpoint 59109122 + 129140163 z. -/
def route706 : Chain :=
  ⟨⟨1105797394, 2415919104⟩, 28, [], 28⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105797394 2415919104 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 119990 (mod 262144): B = 1105834258 (mod 2415919104), clock 28, endpoint 59111093 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨1105834258, 2415919104⟩, 28, [], 28⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105834258 2415919104 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 120061 (mod 262144): B = 1106488594 (mod 2415919104), clock 28, endpoint 19715357 + 43046721 z. -/
def route708 : Chain :=
  ⟨⟨1106488594, 2415919104⟩, 28, [], 28⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106488594 2415919104 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 120095 (mod 262144): B = 1106801938 (mod 2415919104), clock 28, endpoint 6573647 + 14348907 z. -/
def route709 : Chain :=
  ⟨⟨1106801938, 2415919104⟩, 28, [], 28⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106801938 2415919104 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 120171 (mod 262144): B = 1107502354 (mod 2415919104), clock 28, endpoint 19733420 + 43046721 z. -/
def route710 : Chain :=
  ⟨⟨1107502354, 2415919104⟩, 28, [], 28⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107502354 2415919104 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 120233 (mod 262144): B = 1108073746 (mod 2415919104), clock 28, endpoint 59230802 + 129140163 z. -/
def route711 : Chain :=
  ⟨⟨1108073746, 2415919104⟩, 28, [], 28⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108073746 2415919104 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 120290 (mod 262144): B = 1108599058 (mod 2415919104), clock 28, endpoint 59258882 + 129140163 z. -/
def route712 : Chain :=
  ⟨⟨1108599058, 2415919104⟩, 28, [], 28⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108599058 2415919104 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 121065 (mod 262144): B = 1115741458 (mod 2415919104), clock 28, endpoint 59640671 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨1115741458, 2415919104⟩, 28, [], 28⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115741458 2415919104 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 121075 (mod 262144): B = 1115833618 (mod 2415919104), clock 28, endpoint 19881866 + 43046721 z. -/
def route714 : Chain :=
  ⟨⟨1115833618, 2415919104⟩, 28, [], 28⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115833618 2415919104 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 121122 (mod 262144): B = 1116266770 (mod 2415919104), clock 28, endpoint 59668751 + 129140163 z. -/
def route715 : Chain :=
  ⟨⟨1116266770, 2415919104⟩, 28, [], 28⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116266770 2415919104 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 121403 (mod 262144): B = 1118856466 (mod 2415919104), clock 28, endpoint 59807180 + 129140163 z. -/
def route716 : Chain :=
  ⟨⟨1118856466, 2415919104⟩, 28, [], 28⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118856466 2415919104 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 121490 (mod 262144): B = 1119658258 (mod 2415919104), clock 28, endpoint 538650344 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨1119658258, 2415919104⟩, 28, [], 28⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1119658258 2415919104 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 121641 (mod 262144): B = 1121049874 (mod 2415919104), clock 28, endpoint 19974809 + 43046721 z. -/
def route718 : Chain :=
  ⟨⟨1121049874, 2415919104⟩, 28, [], 28⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121049874 2415919104 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 121838 (mod 262144): B = 1122865426 (mod 2415919104), clock 28, endpoint 180064421 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨1122865426, 2415919104⟩, 28, [], 28⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122865426 2415919104 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 122144 (mod 262144): B = 1125685522 (mod 2415919104), clock 28, endpoint 180516656 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨1125685522, 2415919104⟩, 28, [], 28⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125685522 2415919104 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 122529 (mod 262144): B = 1129233682 (mod 2415919104), clock 28, endpoint 181085645 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨1129233682, 2415919104⟩, 28, [], 28⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129233682 2415919104 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 122557 (mod 262144): B = 1129491730 (mod 2415919104), clock 28, endpoint 20125226 + 43046721 z. -/
def route722 : Chain :=
  ⟨⟨1129491730, 2415919104⟩, 28, [], 28⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129491730 2415919104 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 122753 (mod 262144): B = 1131298066 (mod 2415919104), clock 28, endpoint 1632750230 + 3486784401 z. -/
def route723 : Chain :=
  ⟨⟨1131298066, 2415919104⟩, 28, [], 28⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131298066 2415919104 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 122814 (mod 262144): B = 1131860242 (mod 2415919104), clock 28, endpoint 181506845 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨1131860242, 2415919104⟩, 28, [], 28⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131860242 2415919104 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 123496 (mod 262144): B = 1138145554 (mod 2415919104), clock 28, endpoint 60838256 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨1138145554, 2415919104⟩, 28, [], 28⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138145554 2415919104 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 123625 (mod 262144): B = 1139334418 (mod 2415919104), clock 28, endpoint 60901805 + 129140163 z. -/
def route726 : Chain :=
  ⟨⟨1139334418, 2415919104⟩, 28, [], 28⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139334418 2415919104 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 123923 (mod 262144): B = 1142080786 (mod 2415919104), clock 28, endpoint 183145826 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨1142080786, 2415919104⟩, 28, [], 28⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1142080786 2415919104 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 124229 (mod 262144): B = 1144900882 (mod 2415919104), clock 28, endpoint 61199354 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨1144900882, 2415919104⟩, 28, [], 28⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144900882 2415919104 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 124285 (mod 262144): B = 1145416978 (mod 2415919104), clock 28, endpoint 6802994 + 14348907 z. -/
def route729 : Chain :=
  ⟨⟨1145416978, 2415919104⟩, 28, [], 28⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145416978 2415919104 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 124677 (mod 262144): B = 1149029650 (mod 2415919104), clock 28, endpoint 552780470 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨1149029650, 2415919104⟩, 28, [], 28⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149029650 2415919104 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 124681 (mod 262144): B = 1149066514 (mod 2415919104), clock 28, endpoint 61422023 + 129140163 z. -/
def route731 : Chain :=
  ⟨⟨1149066514, 2415919104⟩, 28, [], 28⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149066514 2415919104 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 124946 (mod 262144): B = 1151508754 (mod 2415919104), clock 28, endpoint 184657709 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨1151508754, 2415919104⟩, 28, [], 28⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1151508754 2415919104 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 125038 (mod 262144): B = 1152356626 (mod 2415919104), clock 28, endpoint 61597892 + 129140163 z. -/
def route733 : Chain :=
  ⟨⟨1152356626, 2415919104⟩, 28, [], 28⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152356626 2415919104 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 125152 (mod 262144): B = 1153407250 (mod 2415919104), clock 28, endpoint 61654052 + 129140163 z. -/
def route734 : Chain :=
  ⟨⟨1153407250, 2415919104⟩, 28, [], 28⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1153407250 2415919104 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 125266 (mod 262144): B = 1154457874 (mod 2415919104), clock 28, endpoint 61710212 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨1154457874, 2415919104⟩, 28, [], 28⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154457874 2415919104 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 125400 (mod 262144): B = 1155692818 (mod 2415919104), clock 28, endpoint 555986015 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨1155692818, 2415919104⟩, 28, [], 28⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155692818 2415919104 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 125593 (mod 262144): B = 1157471506 (mod 2415919104), clock 28, endpoint 185613905 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨1157471506, 2415919104⟩, 28, [], 28⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157471506 2415919104 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 126016 (mod 262144): B = 1161369874 (mod 2415919104), clock 28, endpoint 186239054 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨1161369874, 2415919104⟩, 28, [], 28⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161369874 2415919104 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 126045 (mod 262144): B = 1161637138 (mod 2415919104), clock 28, endpoint 62093972 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨1161637138, 2415919104⟩, 28, [], 28⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161637138 2415919104 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 126056 (mod 262144): B = 1161738514 (mod 2415919104), clock 28, endpoint 62099390 + 129140163 z. -/
def route740 : Chain :=
  ⟨⟨1161738514, 2415919104⟩, 28, [], 28⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161738514 2415919104 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 126066 (mod 262144): B = 1161830674 (mod 2415919104), clock 28, endpoint 558938843 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨1161830674, 2415919104⟩, 28, [], 28⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161830674 2415919104 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 126173 (mod 262144): B = 1162816786 (mod 2415919104), clock 28, endpoint 20719010 + 43046721 z. -/
def route742 : Chain :=
  ⟨⟨1162816786, 2415919104⟩, 28, [], 28⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162816786 2415919104 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 126340 (mod 262144): B = 1164355858 (mod 2415919104), clock 28, endpoint 186717890 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨1164355858, 2415919104⟩, 28, [], 28⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164355858 2415919104 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 126354 (mod 262144): B = 1164484882 (mod 2415919104), clock 28, endpoint 186738581 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨1164484882, 2415919104⟩, 28, [], 28⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164484882 2415919104 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 126473 (mod 262144): B = 1165581586 (mod 2415919104), clock 28, endpoint 186914450 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨1165581586, 2415919104⟩, 28, [], 28⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165581586 2415919104 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 126481 (mod 262144): B = 1165655314 (mod 2415919104), clock 28, endpoint 186926273 + 387420489 z. -/
def route746 : Chain :=
  ⟨⟨1165655314, 2415919104⟩, 28, [], 28⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165655314 2415919104 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 126613 (mod 262144): B = 1166871826 (mod 2415919104), clock 28, endpoint 187121360 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨1166871826, 2415919104⟩, 28, [], 28⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166871826 2415919104 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 126658 (mod 262144): B = 1167286546 (mod 2415919104), clock 28, endpoint 187187861 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨1167286546, 2415919104⟩, 28, [], 28⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167286546 2415919104 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 126735 (mod 262144): B = 1167996178 (mod 2415919104), clock 28, endpoint 20811296 + 43046721 z. -/
def route749 : Chain :=
  ⟨⟨1167996178, 2415919104⟩, 28, [], 28⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1167996178 2415919104 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 126994 (mod 262144): B = 1170383122 (mod 2415919104), clock 28, endpoint 563053295 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨1170383122, 2415919104⟩, 28, [], 28⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170383122 2415919104 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 127058 (mod 262144): B = 1170972946 (mod 2415919104), clock 28, endpoint 187779017 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨1170972946, 2415919104⟩, 28, [], 28⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170972946 2415919104 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 127169 (mod 262144): B = 1171995922 (mod 2415919104), clock 28, endpoint 62647688 + 129140163 z. -/
def route752 : Chain :=
  ⟨⟨1171995922, 2415919104⟩, 28, [], 28⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171995922 2415919104 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 127429 (mod 262144): B = 1174392082 (mod 2415919104), clock 28, endpoint 188327315 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨1174392082, 2415919104⟩, 28, [], 28⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174392082 2415919104 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 127560 (mod 262144): B = 1175599378 (mod 2415919104), clock 28, endpoint 565562756 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨1175599378, 2415919104⟩, 28, [], 28⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175599378 2415919104 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 127625 (mod 262144): B = 1176198418 (mod 2415919104), clock 28, endpoint 62872328 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨1176198418, 2415919104⟩, 28, [], 28⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1176198418 2415919104 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 127733 (mod 262144): B = 1177193746 (mod 2415919104), clock 28, endpoint 188776595 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨1177193746, 2415919104⟩, 28, [], 28⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177193746 2415919104 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 127756 (mod 262144): B = 1177405714 (mod 2415919104), clock 28, endpoint 188810585 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨1177405714, 2415919104⟩, 28, [], 28⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177405714 2415919104 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 127938 (mod 262144): B = 1179083026 (mod 2415919104), clock 28, endpoint 189079562 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨1179083026, 2415919104⟩, 28, [], 28⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179083026 2415919104 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 128460 (mod 262144): B = 1183893778 (mod 2415919104), clock 28, endpoint 189851021 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨1183893778, 2415919104⟩, 28, [], 28⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183893778 2415919104 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 128685 (mod 262144): B = 1185967378 (mod 2415919104), clock 28, endpoint 190183547 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨1185967378, 2415919104⟩, 28, [], 28⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185967378 2415919104 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 128961 (mod 262144): B = 1188510994 (mod 2415919104), clock 28, endpoint 190591445 + 387420489 z. -/
def route761 : Chain :=
  ⟨⟨1188510994, 2415919104⟩, 28, [], 28⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188510994 2415919104 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 129053 (mod 262144): B = 1189358866 (mod 2415919104), clock 28, endpoint 63575804 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨1189358866, 2415919104⟩, 28, [], 28⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189358866 2415919104 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 129394 (mod 262144): B = 1192501522 (mod 2415919104), clock 28, endpoint 191231372 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨1192501522, 2415919104⟩, 28, [], 28⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192501522 2415919104 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 129408 (mod 262144): B = 1192630546 (mod 2415919104), clock 28, endpoint 191252063 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨1192630546, 2415919104⟩, 28, [], 28⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192630546 2415919104 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 129505 (mod 262144): B = 1193524498 (mod 2415919104), clock 28, endpoint 63798473 + 129140163 z. -/
def route765 : Chain :=
  ⟨⟨1193524498, 2415919104⟩, 28, [], 28⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193524498 2415919104 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 129551 (mod 262144): B = 1193948434 (mod 2415919104), clock 28, endpoint 63821135 + 129140163 z. -/
def route766 : Chain :=
  ⟨⟨1193948434, 2415919104⟩, 28, [], 28⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193948434 2415919104 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 129733 (mod 262144): B = 1195625746 (mod 2415919104), clock 28, endpoint 63910793 + 129140163 z. -/
def route767 : Chain :=
  ⟨⟨1195625746, 2415919104⟩, 28, [], 28⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195625746 2415919104 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 130237 (mod 262144): B = 1200270610 (mod 2415919104), clock 28, endpoint 21386360 + 43046721 z. -/
def route768 : Chain :=
  ⟨⟨1200270610, 2415919104⟩, 28, [], 28⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200270610 2415919104 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 130333 (mod 262144): B = 1201155346 (mod 2415919104), clock 28, endpoint 577857341 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨1201155346, 2415919104⟩, 28, [], 28⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201155346 2415919104 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 130347 (mod 262144): B = 1201284370 (mod 2415919104), clock 28, endpoint 21404423 + 43046721 z. -/
def route770 : Chain :=
  ⟨⟨1201284370, 2415919104⟩, 28, [], 28⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201284370 2415919104 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 130351 (mod 262144): B = 1201321234 (mod 2415919104), clock 28, endpoint 192645722 + 387420489 z. -/
def route771 : Chain :=
  ⟨⟨1201321234, 2415919104⟩, 28, [], 28⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201321234 2415919104 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 130369 (mod 262144): B = 1201487122 (mod 2415919104), clock 28, endpoint 192672317 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨1201487122, 2415919104⟩, 28, [], 28⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201487122 2415919104 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 130626 (mod 262144): B = 1203855634 (mod 2415919104), clock 28, endpoint 64350713 + 129140163 z. -/
def route773 : Chain :=
  ⟨⟨1203855634, 2415919104⟩, 28, [], 28⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1203855634 2415919104 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 130742 (mod 262144): B = 1204924690 (mod 2415919104), clock 28, endpoint 21469286 + 43046721 z. -/
def route774 : Chain :=
  ⟨⟨1204924690, 2415919104⟩, 28, [], 28⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204924690 2415919104 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 130789 (mod 262144): B = 1205357842 (mod 2415919104), clock 28, endpoint 64431011 + 129140163 z. -/
def route775 : Chain :=
  ⟨⟨1205357842, 2415919104⟩, 28, [], 28⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205357842 2415919104 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 130960 (mod 262144): B = 1206933778 (mod 2415919104), clock 28, endpoint 64515251 + 129140163 z. -/
def route776 : Chain :=
  ⟨⟨1206933778, 2415919104⟩, 28, [], 28⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206933778 2415919104 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 130978 (mod 262144): B = 1207099666 (mod 2415919104), clock 28, endpoint 193572353 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨1207099666, 2415919104⟩, 28, [], 28⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207099666 2415919104 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 131009 (mod 262144): B = 1207385362 (mod 2415919104), clock 28, endpoint 580854503 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨1207385362, 2415919104⟩, 28, [], 28⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207385362 2415919104 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 131316 (mod 262144): B = 1210214674 (mod 2415919104), clock 28, endpoint 194071880 + 387420489 z. -/
def route779 : Chain :=
  ⟨⟨1210214674, 2415919104⟩, 28, [], 28⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210214674 2415919104 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 131487 (mod 262144): B = 1211790610 (mod 2415919104), clock 28, endpoint 21591623 + 43046721 z. -/
def route780 : Chain :=
  ⟨⟨1211790610, 2415919104⟩, 28, [], 28⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211790610 2415919104 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 131520 (mod 262144): B = 1212094738 (mod 2415919104), clock 28, endpoint 194373371 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨1212094738, 2415919104⟩, 28, [], 28⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212094738 2415919104 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 131522 (mod 262144): B = 1212113170 (mod 2415919104), clock 28, endpoint 64792109 + 129140163 z. -/
def route782 : Chain :=
  ⟨⟨1212113170, 2415919104⟩, 28, [], 28⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212113170 2415919104 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 131622 (mod 262144): B = 1213034770 (mod 2415919104), clock 28, endpoint 64841372 + 129140163 z. -/
def route783 : Chain :=
  ⟨⟨1213034770, 2415919104⟩, 28, [], 28⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1213034770 2415919104 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 131631 (mod 262144): B = 1213117714 (mod 2415919104), clock 28, endpoint 2401697 + 4782969 z. -/
def route784 : Chain :=
  ⟨⟨1213117714, 2415919104⟩, 28, [], 28⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1213117714 2415919104 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 132141 (mod 262144): B = 1217817874 (mod 2415919104), clock 28, endpoint 585873425 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨1217817874, 2415919104⟩, 28, [], 28⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217817874 2415919104 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 132257 (mod 262144): B = 1218886930 (mod 2415919104), clock 28, endpoint 195462578 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨1218886930, 2415919104⟩, 28, [], 28⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218886930 2415919104 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 132733 (mod 262144): B = 1223273746 (mod 2415919104), clock 28, endpoint 21796229 + 43046721 z. -/
def route787 : Chain :=
  ⟨⟨1223273746, 2415919104⟩, 28, [], 28⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223273746 2415919104 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 132857 (mod 262144): B = 1224416530 (mod 2415919104), clock 28, endpoint 196349312 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨1224416530, 2415919104⟩, 28, [], 28⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224416530 2415919104 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 133011 (mod 262144): B = 1225835794 (mod 2415919104), clock 28, endpoint 65525636 + 129140163 z. -/
def route789 : Chain :=
  ⟨⟨1225835794, 2415919104⟩, 28, [], 28⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225835794 2415919104 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 133106 (mod 262144): B = 1226711314 (mod 2415919104), clock 28, endpoint 65572436 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨1226711314, 2415919104⟩, 28, [], 28⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226711314 2415919104 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 133509 (mod 262144): B = 1230425362 (mod 2415919104), clock 28, endpoint 65770967 + 129140163 z. -/
def route791 : Chain :=
  ⟨⟨1230425362, 2415919104⟩, 28, [], 28⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230425362 2415919104 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 133520 (mod 262144): B = 1230526738 (mod 2415919104), clock 28, endpoint 65776385 + 129140163 z. -/
def route792 : Chain :=
  ⟨⟨1230526738, 2415919104⟩, 28, [], 28⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230526738 2415919104 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 134305 (mod 262144): B = 1237761298 (mod 2415919104), clock 28, endpoint 22054367 + 43046721 z. -/
def route793 : Chain :=
  ⟨⟨1237761298, 2415919104⟩, 28, [], 28⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1237761298 2415919104 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 134431 (mod 262144): B = 1238922514 (mod 2415919104), clock 28, endpoint 22075058 + 43046721 z. -/
def route794 : Chain :=
  ⟨⟨1238922514, 2415919104⟩, 28, [], 28⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1238922514 2415919104 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 134541 (mod 262144): B = 1239936274 (mod 2415919104), clock 28, endpoint 22093121 + 43046721 z. -/
def route795 : Chain :=
  ⟨⟨1239936274, 2415919104⟩, 28, [], 28⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1239936274 2415919104 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 134557 (mod 262144): B = 1240083730 (mod 2415919104), clock 28, endpoint 66287243 + 129140163 z. -/
def route796 : Chain :=
  ⟨⟨1240083730, 2415919104⟩, 28, [], 28⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1240083730 2415919104 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 134622 (mod 262144): B = 1240682770 (mod 2415919104), clock 28, endpoint 198957791 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨1240682770, 2415919104⟩, 28, [], 28⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1240682770 2415919104 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 134637 (mod 262144): B = 1240821010 (mod 2415919104), clock 28, endpoint 66326654 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨1240821010, 2415919104⟩, 28, [], 28⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1240821010 2415919104 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 134700 (mod 262144): B = 1241401618 (mod 2415919104), clock 28, endpoint 22119230 + 43046721 z. -/
def route799 : Chain :=
  ⟨⟨1241401618, 2415919104⟩, 28, [], 28⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241401618 2415919104 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 134709 (mod 262144): B = 1241484562 (mod 2415919104), clock 28, endpoint 66362123 + 129140163 z. -/
def route800 : Chain :=
  ⟨⟨1241484562, 2415919104⟩, 28, [], 28⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241484562 2415919104 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 134749 (mod 262144): B = 1241853202 (mod 2415919104), clock 28, endpoint 199145486 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨1241853202, 2415919104⟩, 28, [], 28⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241853202 2415919104 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 135538 (mod 262144): B = 1249124626 (mod 2415919104), clock 28, endpoint 600934619 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨1249124626, 2415919104⟩, 28, [], 28⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249124626 2415919104 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 135677 (mod 262144): B = 1250405650 (mod 2415919104), clock 28, endpoint 22279664 + 43046721 z. -/
def route803 : Chain :=
  ⟨⟨1250405650, 2415919104⟩, 28, [], 28⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1250405650 2415919104 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 136553 (mod 262144): B = 1258478866 (mod 2415919104), clock 28, endpoint 201811601 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨1258478866, 2415919104⟩, 28, [], 28⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258478866 2415919104 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 136797 (mod 262144): B = 1260727570 (mod 2415919104), clock 28, endpoint 22463579 + 43046721 z. -/
def route805 : Chain :=
  ⟨⟨1260727570, 2415919104⟩, 28, [], 28⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1260727570 2415919104 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 136942 (mod 262144): B = 1262063890 (mod 2415919104), clock 28, endpoint 202386500 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨1262063890, 2415919104⟩, 28, [], 28⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262063890 2415919104 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 137005 (mod 262144): B = 1262644498 (mod 2415919104), clock 28, endpoint 202479608 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨1262644498, 2415919104⟩, 28, [], 28⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262644498 2415919104 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 137461 (mod 262144): B = 1266846994 (mod 2415919104), clock 28, endpoint 203153528 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨1266846994, 2415919104⟩, 28, [], 28⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266846994 2415919104 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 137858 (mod 262144): B = 1270505746 (mod 2415919104), clock 28, endpoint 67913417 + 129140163 z. -/
def route809 : Chain :=
  ⟨⟨1270505746, 2415919104⟩, 28, [], 28⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270505746 2415919104 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 137919 (mod 262144): B = 1271067922 (mod 2415919104), clock 28, endpoint 67943468 + 129140163 z. -/
def route810 : Chain :=
  ⟨⟨1271067922, 2415919104⟩, 28, [], 28⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1271067922 2415919104 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 138078 (mod 262144): B = 1272533266 (mod 2415919104), clock 28, endpoint 612196157 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨1272533266, 2415919104⟩, 28, [], 28⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1272533266 2415919104 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 138553 (mod 262144): B = 1276910866 (mod 2415919104), clock 28, endpoint 68255795 + 129140163 z. -/
def route812 : Chain :=
  ⟨⟨1276910866, 2415919104⟩, 28, [], 28⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276910866 2415919104 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 138872 (mod 262144): B = 1279850770 (mod 2415919104), clock 28, endpoint 68412944 + 129140163 z. -/
def route813 : Chain :=
  ⟨⟨1279850770, 2415919104⟩, 28, [], 28⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1279850770 2415919104 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 138967 (mod 262144): B = 1280726290 (mod 2415919104), clock 28, endpoint 68459744 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨1280726290, 2415919104⟩, 28, [], 28⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280726290 2415919104 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 138984 (mod 262144): B = 1280882962 (mod 2415919104), clock 28, endpoint 205404356 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨1280882962, 2415919104⟩, 28, [], 28⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280882962 2415919104 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 139271 (mod 262144): B = 1283527954 (mod 2415919104), clock 28, endpoint 68609504 + 129140163 z. -/
def route816 : Chain :=
  ⟨⟨1283527954, 2415919104⟩, 28, [], 28⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283527954 2415919104 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 139392 (mod 262144): B = 1284643090 (mod 2415919104), clock 28, endpoint 206007335 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨1284643090, 2415919104⟩, 28, [], 28⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1284643090 2415919104 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 139509 (mod 262144): B = 1285721362 (mod 2415919104), clock 28, endpoint 22908917 + 43046721 z. -/
def route818 : Chain :=
  ⟨⟨1285721362, 2415919104⟩, 28, [], 28⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1285721362 2415919104 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 139793 (mod 262144): B = 1288338706 (mod 2415919104), clock 28, endpoint 206599970 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨1288338706, 2415919104⟩, 28, [], 28⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288338706 2415919104 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 139844 (mod 262144): B = 1288808722 (mod 2415919104), clock 28, endpoint 206675342 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨1288808722, 2415919104⟩, 28, [], 28⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288808722 2415919104 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 140069 (mod 262144): B = 1290882322 (mod 2415919104), clock 28, endpoint 69002624 + 129140163 z. -/
def route821 : Chain :=
  ⟨⟨1290882322, 2415919104⟩, 28, [], 28⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290882322 2415919104 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 140289 (mod 262144): B = 1292909842 (mod 2415919104), clock 28, endpoint 69111002 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨1292909842, 2415919104⟩, 28, [], 28⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292909842 2415919104 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 140478 (mod 262144): B = 1294651666 (mod 2415919104), clock 28, endpoint 23068037 + 43046721 z. -/
def route823 : Chain :=
  ⟨⟨1294651666, 2415919104⟩, 28, [], 28⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294651666 2415919104 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 140574 (mod 262144): B = 1295536402 (mod 2415919104), clock 28, endpoint 69251402 + 129140163 z. -/
def route824 : Chain :=
  ⟨⟨1295536402, 2415919104⟩, 28, [], 28⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1295536402 2415919104 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 141401 (mod 262144): B = 1303158034 (mod 2415919104), clock 28, endpoint 208976420 + 387420489 z. -/
def route825 : Chain :=
  ⟨⟨1303158034, 2415919104⟩, 28, [], 28⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303158034 2415919104 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 141941 (mod 262144): B = 1308134674 (mod 2415919104), clock 28, endpoint 629323445 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨1308134674, 2415919104⟩, 28, [], 28⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308134674 2415919104 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 141986 (mod 262144): B = 1308549394 (mod 2415919104), clock 28, endpoint 209840987 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨1308549394, 2415919104⟩, 28, [], 28⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1308549394 2415919104 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 142101 (mod 262144): B = 1309609234 (mod 2415919104), clock 28, endpoint 70003649 + 129140163 z. -/
def route828 : Chain :=
  ⟨⟨1309609234, 2415919104⟩, 28, [], 28⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309609234 2415919104 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 142111 (mod 262144): B = 1309701394 (mod 2415919104), clock 28, endpoint 23336192 + 43046721 z. -/
def route829 : Chain :=
  ⟨⟨1309701394, 2415919104⟩, 28, [], 28⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309701394 2415919104 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 142362 (mod 262144): B = 1312014610 (mod 2415919104), clock 28, endpoint 210396674 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨1312014610, 2415919104⟩, 28, [], 28⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312014610 2415919104 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 142490 (mod 262144): B = 1313194258 (mod 2415919104), clock 28, endpoint 210585845 + 387420489 z. -/
def route831 : Chain :=
  ⟨⟨1313194258, 2415919104⟩, 28, [], 28⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313194258 2415919104 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 142885 (mod 262144): B = 1316834578 (mod 2415919104), clock 28, endpoint 1900526510 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨1316834578, 2415919104⟩, 28, [], 28⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1316834578 2415919104 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 142906 (mod 262144): B = 1317028114 (mod 2415919104), clock 28, endpoint 70400216 + 129140163 z. -/
def route833 : Chain :=
  ⟨⟨1317028114, 2415919104⟩, 28, [], 28⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317028114 2415919104 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 142942 (mod 262144): B = 1317359890 (mod 2415919104), clock 28, endpoint 211253852 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨1317359890, 2415919104⟩, 28, [], 28⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317359890 2415919104 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 142958 (mod 262144): B = 1317507346 (mod 2415919104), clock 28, endpoint 23475278 + 43046721 z. -/
def route835 : Chain :=
  ⟨⟨1317507346, 2415919104⟩, 28, [], 28⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317507346 2415919104 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 143186 (mod 262144): B = 1319608594 (mod 2415919104), clock 28, endpoint 23512718 + 43046721 z. -/
def route836 : Chain :=
  ⟨⟨1319608594, 2415919104⟩, 28, [], 28⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1319608594 2415919104 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 143586 (mod 262144): B = 1323294994 (mod 2415919104), clock 28, endpoint 70735205 + 129140163 z. -/
def route837 : Chain :=
  ⟨⟨1323294994, 2415919104⟩, 28, [], 28⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1323294994 2415919104 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 143981 (mod 262144): B = 1326935314 (mod 2415919104), clock 28, endpoint 70929794 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨1326935314, 2415919104⟩, 28, [], 28⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326935314 2415919104 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 144017 (mod 262144): B = 1327267090 (mod 2415919104), clock 28, endpoint 212842586 + 387420489 z. -/
def route839 : Chain :=
  ⟨⟨1327267090, 2415919104⟩, 28, [], 28⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1327267090 2415919104 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 144393 (mod 262144): B = 1330732306 (mod 2415919104), clock 28, endpoint 213398273 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨1330732306, 2415919104⟩, 28, [], 28⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1330732306 2415919104 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 144450 (mod 262144): B = 1331257618 (mod 2415919104), clock 28, endpoint 213482513 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨1331257618, 2415919104⟩, 28, [], 28⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1331257618 2415919104 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 144551 (mod 262144): B = 1332188434 (mod 2415919104), clock 28, endpoint 7912289 + 14348907 z. -/
def route842 : Chain :=
  ⟨⟨1332188434, 2415919104⟩, 28, [], 28⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1332188434 2415919104 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 144820 (mod 262144): B = 1334667538 (mod 2415919104), clock 28, endpoint 214029332 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨1334667538, 2415919104⟩, 28, [], 28⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334667538 2415919104 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 145088 (mod 262144): B = 1337137426 (mod 2415919104), clock 28, endpoint 1929828665 + 3486784401 z. -/
def route844 : Chain :=
  ⟨⟨1337137426, 2415919104⟩, 28, [], 28⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1337137426 2415919104 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 145090 (mod 262144): B = 1337155858 (mod 2415919104), clock 28, endpoint 643285091 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨1337155858, 2415919104⟩, 28, [], 28⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1337155858 2415919104 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 145202 (mod 262144): B = 1338188050 (mod 2415919104), clock 28, endpoint 214593887 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨1338188050, 2415919104⟩, 28, [], 28⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338188050 2415919104 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 145383 (mod 262144): B = 1339856146 (mod 2415919104), clock 28, endpoint 71620463 + 129140163 z. -/
def route847 : Chain :=
  ⟨⟨1339856146, 2415919104⟩, 28, [], 28⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339856146 2415919104 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 145389 (mod 262144): B = 1339911442 (mod 2415919104), clock 28, endpoint 23874473 + 43046721 z. -/
def route848 : Chain :=
  ⟨⟨1339911442, 2415919104⟩, 28, [], 28⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339911442 2415919104 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 145446 (mod 262144): B = 1340436754 (mod 2415919104), clock 28, endpoint 23883833 + 43046721 z. -/
def route849 : Chain :=
  ⟨⟨1340436754, 2415919104⟩, 28, [], 28⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340436754 2415919104 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 145493 (mod 262144): B = 1340869906 (mod 2415919104), clock 28, endpoint 71674652 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨1340869906, 2415919104⟩, 28, [], 28⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340869906 2415919104 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 145774 (mod 262144): B = 1343459602 (mod 2415919104), clock 28, endpoint 71813081 + 129140163 z. -/
def route851 : Chain :=
  ⟨⟨1343459602, 2415919104⟩, 28, [], 28⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343459602 2415919104 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 145888 (mod 262144): B = 1344510226 (mod 2415919104), clock 28, endpoint 71869241 + 129140163 z. -/
def route852 : Chain :=
  ⟨⟨1344510226, 2415919104⟩, 28, [], 28⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344510226 2415919104 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 146017 (mod 262144): B = 1345699090 (mod 2415919104), clock 28, endpoint 71932790 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨1345699090, 2415919104⟩, 28, [], 28⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345699090 2415919104 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 146209 (mod 262144): B = 1347468562 (mod 2415919104), clock 28, endpoint 216082124 + 387420489 z. -/
def route854 : Chain :=
  ⟨⟨1347468562, 2415919104⟩, 28, [], 28⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347468562 2415919104 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 146733 (mod 262144): B = 1352297746 (mod 2415919104), clock 28, endpoint 216856541 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨1352297746, 2415919104⟩, 28, [], 28⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1352297746 2415919104 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 146863 (mod 262144): B = 1353495826 (mod 2415919104), clock 28, endpoint 24116519 + 43046721 z. -/
def route856 : Chain :=
  ⟨⟨1353495826, 2415919104⟩, 28, [], 28⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1353495826 2415919104 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 147081 (mod 262144): B = 1355504914 (mod 2415919104), clock 28, endpoint 72456950 + 129140163 z. -/
def route857 : Chain :=
  ⟨⟨1355504914, 2415919104⟩, 28, [], 28⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355504914 2415919104 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 147785 (mod 262144): B = 1361992978 (mod 2415919104), clock 28, endpoint 218411282 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨1361992978, 2415919104⟩, 28, [], 28⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1361992978 2415919104 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 147877 (mod 262144): B = 1362840850 (mod 2415919104), clock 28, endpoint 24283028 + 43046721 z. -/
def route859 : Chain :=
  ⟨⟨1362840850, 2415919104⟩, 28, [], 28⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362840850 2415919104 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 147882 (mod 262144): B = 1362886930 (mod 2415919104), clock 28, endpoint 72851546 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨1362886930, 2415919104⟩, 28, [], 28⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362886930 2415919104 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 148143 (mod 262144): B = 1365292306 (mod 2415919104), clock 28, endpoint 8108903 + 14348907 z. -/
def route861 : Chain :=
  ⟨⟨1365292306, 2415919104⟩, 28, [], 28⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365292306 2415919104 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 148294 (mod 262144): B = 1366683922 (mod 2415919104), clock 28, endpoint 219163529 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨1366683922, 2415919104⟩, 28, [], 28⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366683922 2415919104 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 148448 (mod 262144): B = 1368103186 (mod 2415919104), clock 28, endpoint 73130375 + 129140163 z. -/
def route863 : Chain :=
  ⟨⟨1368103186, 2415919104⟩, 28, [], 28⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368103186 2415919104 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 148494 (mod 262144): B = 1368527122 (mod 2415919104), clock 28, endpoint 219459107 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨1368527122, 2415919104⟩, 28, [], 28⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368527122 2415919104 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 148506 (mod 262144): B = 1368637714 (mod 2415919104), clock 28, endpoint 658430525 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨1368637714, 2415919104⟩, 28, [], 28⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368637714 2415919104 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 148562 (mod 262144): B = 1369153810 (mod 2415919104), clock 28, endpoint 73186535 + 129140163 z. -/
def route866 : Chain :=
  ⟨⟨1369153810, 2415919104⟩, 28, [], 28⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369153810 2415919104 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 148781 (mod 262144): B = 1371172114 (mod 2415919104), clock 28, endpoint 24431474 + 43046721 z. -/
def route867 : Chain :=
  ⟨⟨1371172114, 2415919104⟩, 28, [], 28⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371172114 2415919104 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 148865 (mod 262144): B = 1371946258 (mod 2415919104), clock 28, endpoint 220007405 + 387420489 z. -/
def route868 : Chain :=
  ⟨⟨1371946258, 2415919104⟩, 28, [], 28⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371946258 2415919104 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 148919 (mod 262144): B = 1372443922 (mod 2415919104), clock 28, endpoint 73362404 + 129140163 z. -/
def route869 : Chain :=
  ⟨⟨1372443922, 2415919104⟩, 28, [], 28⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1372443922 2415919104 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 148984 (mod 262144): B = 1373042962 (mod 2415919104), clock 28, endpoint 220183274 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨1373042962, 2415919104⟩, 28, [], 28⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1373042962 2415919104 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 149891 (mod 262144): B = 1381401874 (mod 2415919104), clock 28, endpoint 221523722 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨1381401874, 2415919104⟩, 28, [], 28⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1381401874 2415919104 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 149918 (mod 262144): B = 1381650706 (mod 2415919104), clock 28, endpoint 73854542 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨1381650706, 2415919104⟩, 28, [], 28⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1381650706 2415919104 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 149933 (mod 262144): B = 1381788946 (mod 2415919104), clock 28, endpoint 664757381 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨1381788946, 2415919104⟩, 28, [], 28⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1381788946 2415919104 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 149954 (mod 262144): B = 1381982482 (mod 2415919104), clock 28, endpoint 221616830 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨1381982482, 2415919104⟩, 28, [], 28⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1381982482 2415919104 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 149970 (mod 262144): B = 1382129938 (mod 2415919104), clock 28, endpoint 24626720 + 43046721 z. -/
def route875 : Chain :=
  ⟨⟨1382129938, 2415919104⟩, 28, [], 28⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382129938 2415919104 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 150183 (mod 262144): B = 1384092946 (mod 2415919104), clock 28, endpoint 8220566 + 14348907 z. -/
def route876 : Chain :=
  ⟨⟨1384092946, 2415919104⟩, 28, [], 28⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384092946 2415919104 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 150273 (mod 262144): B = 1384922386 (mod 2415919104), clock 28, endpoint 222088277 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨1384922386, 2415919104⟩, 28, [], 28⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384922386 2415919104 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 150855 (mod 262144): B = 1390286098 (mod 2415919104), clock 28, endpoint 8257349 + 14348907 z. -/
def route878 : Chain :=
  ⟨⟨1390286098, 2415919104⟩, 28, [], 28⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390286098 2415919104 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 150913 (mod 262144): B = 1390820626 (mod 2415919104), clock 28, endpoint 669102383 + 1162261467 z. -/
def route879 : Chain :=
  ⟨⟨1390820626, 2415919104⟩, 28, [], 28⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390820626 2415919104 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 151221 (mod 262144): B = 1393659154 (mod 2415919104), clock 28, endpoint 74496440 + 129140163 z. -/
def route880 : Chain :=
  ⟨⟨1393659154, 2415919104⟩, 28, [], 28⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1393659154 2415919104 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 151326 (mod 262144): B = 1394626834 (mod 2415919104), clock 28, endpoint 24849389 + 43046721 z. -/
def route881 : Chain :=
  ⟨⟨1394626834, 2415919104⟩, 28, [], 28⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394626834 2415919104 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 151353 (mod 262144): B = 1394875666 (mod 2415919104), clock 28, endpoint 223684400 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨1394875666, 2415919104⟩, 28, [], 28⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394875666 2415919104 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 151616 (mod 262144): B = 1397299474 (mod 2415919104), clock 28, endpoint 74691029 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨1397299474, 2415919104⟩, 28, [], 28⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1397299474 2415919104 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 151787 (mod 262144): B = 1398875410 (mod 2415919104), clock 28, endpoint 74775269 + 129140163 z. -/
def route884 : Chain :=
  ⟨⟨1398875410, 2415919104⟩, 28, [], 28⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1398875410 2415919104 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 151954 (mod 262144): B = 1400414482 (mod 2415919104), clock 28, endpoint 74857538 + 129140163 z. -/
def route885 : Chain :=
  ⟨⟨1400414482, 2415919104⟩, 28, [], 28⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1400414482 2415919104 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 152106 (mod 262144): B = 1401815314 (mod 2415919104), clock 28, endpoint 74932418 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨1401815314, 2415919104⟩, 28, [], 28⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401815314 2415919104 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 152385 (mod 262144): B = 1404386578 (mod 2415919104), clock 28, endpoint 225209585 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨1404386578, 2415919104⟩, 28, [], 28⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404386578 2415919104 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 152670 (mod 262144): B = 1407013138 (mod 2415919104), clock 28, endpoint 225630785 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨1407013138, 2415919104⟩, 28, [], 28⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407013138 2415919104 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 152704 (mod 262144): B = 1407326482 (mod 2415919104), clock 28, endpoint 225681032 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨1407326482, 2415919104⟩, 28, [], 28⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407326482 2415919104 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 152761 (mod 262144): B = 1407851794 (mod 2415919104), clock 28, endpoint 225765272 + 387420489 z. -/
def route890 : Chain :=
  ⟨⟨1407851794, 2415919104⟩, 28, [], 28⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407851794 2415919104 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 152949 (mod 262144): B = 1409584402 (mod 2415919104), clock 28, endpoint 678129347 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨1409584402, 2415919104⟩, 28, [], 28⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1409584402 2415919104 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 152975 (mod 262144): B = 1409824018 (mod 2415919104), clock 28, endpoint 25120172 + 43046721 z. -/
def route892 : Chain :=
  ⟨⟨1409824018, 2415919104⟩, 28, [], 28⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1409824018 2415919104 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 153029 (mod 262144): B = 1410321682 (mod 2415919104), clock 28, endpoint 75387116 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨1410321682, 2415919104⟩, 28, [], 28⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410321682 2415919104 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 153134 (mod 262144): B = 1411289362 (mod 2415919104), clock 28, endpoint 25146281 + 43046721 z. -/
def route894 : Chain :=
  ⟨⟨1411289362, 2415919104⟩, 28, [], 28⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1411289362 2415919104 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 153189 (mod 262144): B = 1411796242 (mod 2415919104), clock 28, endpoint 75465938 + 129140163 z. -/
def route895 : Chain :=
  ⟨⟨1411796242, 2415919104⟩, 28, [], 28⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1411796242 2415919104 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 153401 (mod 262144): B = 1413750034 (mod 2415919104), clock 28, endpoint 680133368 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨1413750034, 2415919104⟩, 28, [], 28⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413750034 2415919104 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 153408 (mod 262144): B = 1413814546 (mod 2415919104), clock 28, endpoint 226721468 + 387420489 z. -/
def route897 : Chain :=
  ⟨⟨1413814546, 2415919104⟩, 28, [], 28⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413814546 2415919104 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 153757 (mod 262144): B = 1417030930 (mod 2415919104), clock 28, endpoint 25248584 + 43046721 z. -/
def route898 : Chain :=
  ⟨⟨1417030930, 2415919104⟩, 28, [], 28⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417030930 2415919104 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 153800 (mod 262144): B = 1417427218 (mod 2415919104), clock 28, endpoint 75766934 + 129140163 z. -/
def route899 : Chain :=
  ⟨⟨1417427218, 2415919104⟩, 28, [], 28⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417427218 2415919104 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 153857 (mod 262144): B = 1417952530 (mod 2415919104), clock 28, endpoint 75795014 + 129140163 z. -/
def route900 : Chain :=
  ⟨⟨1417952530, 2415919104⟩, 28, [], 28⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417952530 2415919104 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 153929 (mod 262144): B = 1418616082 (mod 2415919104), clock 28, endpoint 682474349 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨1418616082, 2415919104⟩, 28, [], 28⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1418616082 2415919104 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 154017 (mod 262144): B = 1419427090 (mod 2415919104), clock 28, endpoint 227621504 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨1419427090, 2415919104⟩, 28, [], 28⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419427090 2415919104 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 154427 (mod 262144): B = 1423205650 (mod 2415919104), clock 28, endpoint 76075814 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨1423205650, 2415919104⟩, 28, [], 28⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423205650 2415919104 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 154537 (mod 262144): B = 1424219410 (mod 2415919104), clock 28, endpoint 76130003 + 129140163 z. -/
def route904 : Chain :=
  ⟨⟨1424219410, 2415919104⟩, 28, [], 28⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424219410 2415919104 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 154685 (mod 262144): B = 1425583378 (mod 2415919104), clock 28, endpoint 25400972 + 43046721 z. -/
def route905 : Chain :=
  ⟨⟨1425583378, 2415919104⟩, 28, [], 28⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1425583378 2415919104 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 154718 (mod 262144): B = 1425887506 (mod 2415919104), clock 28, endpoint 25406390 + 43046721 z. -/
def route906 : Chain :=
  ⟨⟨1425887506, 2415919104⟩, 28, [], 28⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1425887506 2415919104 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 154772 (mod 262144): B = 1426385170 (mod 2415919104), clock 28, endpoint 228737312 + 387420489 z. -/
def route907 : Chain :=
  ⟨⟨1426385170, 2415919104⟩, 28, [], 28⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426385170 2415919104 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 154810 (mod 262144): B = 1426735378 (mod 2415919104), clock 28, endpoint 228793472 + 387420489 z. -/
def route908 : Chain :=
  ⟨⟨1426735378, 2415919104⟩, 28, [], 28⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426735378 2415919104 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 154985 (mod 262144): B = 1428348178 (mod 2415919104), clock 28, endpoint 687156311 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨1428348178, 2415919104⟩, 28, [], 28⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428348178 2415919104 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 155758 (mod 262144): B = 1435472146 (mod 2415919104), clock 28, endpoint 230194514 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨1435472146, 2415919104⟩, 28, [], 28⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435472146 2415919104 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 155870 (mod 262144): B = 1436504338 (mod 2415919104), clock 28, endpoint 691080113 + 1162261467 z. -/
def route911 : Chain :=
  ⟨⟨1436504338, 2415919104⟩, 28, [], 28⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436504338 2415919104 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 155922 (mod 262144): B = 1436983570 (mod 2415919104), clock 28, endpoint 691310663 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨1436983570, 2415919104⟩, 28, [], 28⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436983570 2415919104 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 156280 (mod 262144): B = 1440282898 (mod 2415919104), clock 28, endpoint 230965973 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨1440282898, 2415919104⟩, 28, [], 28⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440282898 2415919104 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 156307 (mod 262144): B = 1440531730 (mod 2415919104), clock 28, endpoint 77001959 + 129140163 z. -/
def route914 : Chain :=
  ⟨⟨1440531730, 2415919104⟩, 28, [], 28⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440531730 2415919104 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 156421 (mod 262144): B = 1441582354 (mod 2415919104), clock 28, endpoint 77058119 + 129140163 z. -/
def route915 : Chain :=
  ⟨⟨1441582354, 2415919104⟩, 28, [], 28⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1441582354 2415919104 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 156778 (mod 262144): B = 1444872466 (mod 2415919104), clock 28, endpoint 77233988 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨1444872466, 2415919104⟩, 28, [], 28⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444872466 2415919104 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 156987 (mod 262144): B = 1446798610 (mod 2415919104), clock 28, endpoint 77336948 + 129140163 z. -/
def route917 : Chain :=
  ⟨⟨1446798610, 2415919104⟩, 28, [], 28⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446798610 2415919104 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 157382 (mod 262144): B = 1450438930 (mod 2415919104), clock 28, endpoint 77531537 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨1450438930, 2415919104⟩, 28, [], 28⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450438930 2415919104 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 157737 (mod 262144): B = 1453710610 (mod 2415919104), clock 28, endpoint 233119262 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨1453710610, 2415919104⟩, 28, [], 28⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1453710610 2415919104 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 157943 (mod 262144): B = 1455609106 (mod 2415919104), clock 28, endpoint 25935968 + 43046721 z. -/
def route920 : Chain :=
  ⟨⟨1455609106, 2415919104⟩, 28, [], 28⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455609106 2415919104 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 158289 (mod 262144): B = 1458797842 (mod 2415919104), clock 28, endpoint 25992785 + 43046721 z. -/
def route921 : Chain :=
  ⟨⟨1458797842, 2415919104⟩, 28, [], 28⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458797842 2415919104 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 158395 (mod 262144): B = 1459774738 (mod 2415919104), clock 28, endpoint 26010191 + 43046721 z. -/
def route922 : Chain :=
  ⟨⟨1459774738, 2415919104⟩, 28, [], 28⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459774738 2415919104 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 158493 (mod 262144): B = 1460677906 (mod 2415919104), clock 28, endpoint 234236549 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨1460677906, 2415919104⟩, 28, [], 28⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460677906 2415919104 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 158503 (mod 262144): B = 1460770066 (mod 2415919104), clock 28, endpoint 78083777 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨1460770066, 2415919104⟩, 28, [], 28⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460770066 2415919104 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 158735 (mod 262144): B = 1462908178 (mod 2415919104), clock 28, endpoint 78198068 + 129140163 z. -/
def route925 : Chain :=
  ⟨⟨1462908178, 2415919104⟩, 28, [], 28⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1462908178 2415919104 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 158810 (mod 262144): B = 1463599378 (mod 2415919104), clock 28, endpoint 704115119 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨1463599378, 2415919104⟩, 28, [], 28⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1463599378 2415919104 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 158945 (mod 262144): B = 1464843538 (mod 2415919104), clock 28, endpoint 234904556 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨1464843538, 2415919104⟩, 28, [], 28⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464843538 2415919104 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 158973 (mod 262144): B = 1465101586 (mod 2415919104), clock 28, endpoint 26105105 + 43046721 z. -/
def route928 : Chain :=
  ⟨⟨1465101586, 2415919104⟩, 28, [], 28⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465101586 2415919104 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 158993 (mod 262144): B = 1465285906 (mod 2415919104), clock 28, endpoint 234975494 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨1465285906, 2415919104⟩, 28, [], 28⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465285906 2415919104 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 159061 (mod 262144): B = 1465912594 (mod 2415919104), clock 28, endpoint 78358664 + 129140163 z. -/
def route930 : Chain :=
  ⟨⟨1465912594, 2415919104⟩, 28, [], 28⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465912594 2415919104 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 159189 (mod 262144): B = 1467092242 (mod 2415919104), clock 28, endpoint 26140574 + 43046721 z. -/
def route931 : Chain :=
  ⟨⟨1467092242, 2415919104⟩, 28, [], 28⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467092242 2415919104 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 159250 (mod 262144): B = 1467654418 (mod 2415919104), clock 28, endpoint 235355312 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨1467654418, 2415919104⟩, 28, [], 28⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467654418 2415919104 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 159289 (mod 262144): B = 1468013842 (mod 2415919104), clock 28, endpoint 78470984 + 129140163 z. -/
def route933 : Chain :=
  ⟨⟨1468013842, 2415919104⟩, 28, [], 28⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468013842 2415919104 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 159304 (mod 262144): B = 1468152082 (mod 2415919104), clock 28, endpoint 78478373 + 129140163 z. -/
def route934 : Chain :=
  ⟨⟨1468152082, 2415919104⟩, 28, [], 28⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468152082 2415919104 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 159927 (mod 262144): B = 1473893650 (mod 2415919104), clock 28, endpoint 78785282 + 129140163 z. -/
def route935 : Chain :=
  ⟨⟨1473893650, 2415919104⟩, 28, [], 28⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473893650 2415919104 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 160041 (mod 262144): B = 1474944274 (mod 2415919104), clock 28, endpoint 78841442 + 129140163 z. -/
def route936 : Chain :=
  ⟨⟨1474944274, 2415919104⟩, 28, [], 28⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474944274 2415919104 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 160472 (mod 262144): B = 1478916370 (mod 2415919104), clock 28, endpoint 711483887 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨1478916370, 2415919104⟩, 28, [], 28⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1478916370 2415919104 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 160685 (mod 262144): B = 1480879378 (mod 2415919104), clock 28, endpoint 237476087 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨1480879378, 2415919104⟩, 28, [], 28⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1480879378 2415919104 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 160701 (mod 262144): B = 1481026834 (mod 2415919104), clock 28, endpoint 8796287 + 14348907 z. -/
def route939 : Chain :=
  ⟨⟨1481026834, 2415919104⟩, 28, [], 28⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1481026834 2415919104 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 160728 (mod 262144): B = 1481275666 (mod 2415919104), clock 28, endpoint 237539636 + 387420489 z. -/
def route940 : Chain :=
  ⟨⟨1481275666, 2415919104⟩, 28, [], 28⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1481275666 2415919104 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 160922 (mod 262144): B = 1483063570 (mod 2415919104), clock 28, endpoint 713479043 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨1483063570, 2415919104⟩, 28, [], 28⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483063570 2415919104 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 161241 (mod 262144): B = 1486003474 (mod 2415919104), clock 28, endpoint 714893384 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨1486003474, 2415919104⟩, 28, [], 28⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1486003474 2415919104 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 161376 (mod 262144): B = 1487247634 (mod 2415919104), clock 28, endpoint 238497311 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨1487247634, 2415919104⟩, 28, [], 28⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1487247634 2415919104 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 161394 (mod 262144): B = 1487413522 (mod 2415919104), clock 28, endpoint 238523912 + 387420489 z. -/
def route944 : Chain :=
  ⟨⟨1487413522, 2415919104⟩, 28, [], 28⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1487413522 2415919104 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 161439 (mod 262144): B = 1487828242 (mod 2415919104), clock 28, endpoint 79530140 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨1487828242, 2415919104⟩, 28, [], 28⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1487828242 2415919104 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 161557 (mod 262144): B = 1488915730 (mod 2415919104), clock 28, endpoint 79588271 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨1488915730, 2415919104⟩, 28, [], 28⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1488915730 2415919104 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 161792 (mod 262144): B = 1491081490 (mod 2415919104), clock 28, endpoint 79704038 + 129140163 z. -/
def route947 : Chain :=
  ⟨⟨1491081490, 2415919104⟩, 28, [], 28⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1491081490 2415919104 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 162449 (mod 262144): B = 1497136402 (mod 2415919104), clock 28, endpoint 720249266 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨1497136402, 2415919104⟩, 28, [], 28⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1497136402 2415919104 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 162795 (mod 262144): B = 1500325138 (mod 2415919104), clock 28, endpoint 80198147 + 129140163 z. -/
def route949 : Chain :=
  ⟨⟨1500325138, 2415919104⟩, 28, [], 28⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500325138 2415919104 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 162810 (mod 262144): B = 1500463378 (mod 2415919104), clock 28, endpoint 80205536 + 129140163 z. -/
def route950 : Chain :=
  ⟨⟨1500463378, 2415919104⟩, 28, [], 28⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500463378 2415919104 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 162962 (mod 262144): B = 1501864210 (mod 2415919104), clock 28, endpoint 80280416 + 129140163 z. -/
def route951 : Chain :=
  ⟨⟨1501864210, 2415919104⟩, 28, [], 28⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501864210 2415919104 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 163203 (mod 262144): B = 1504085266 (mod 2415919104), clock 28, endpoint 241197419 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨1504085266, 2415919104⟩, 28, [], 28⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504085266 2415919104 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 163490 (mod 262144): B = 1506730258 (mod 2415919104), clock 28, endpoint 80540525 + 129140163 z. -/
def route953 : Chain :=
  ⟨⟨1506730258, 2415919104⟩, 28, [], 28⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1506730258 2415919104 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 163493 (mod 262144): B = 1506757906 (mod 2415919104), clock 28, endpoint 26847335 + 43046721 z. -/
def route954 : Chain :=
  ⟨⟨1506757906, 2415919104⟩, 28, [], 28⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1506757906 2415919104 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 163674 (mod 262144): B = 1508426002 (mod 2415919104), clock 28, endpoint 241893506 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨1508426002, 2415919104⟩, 28, [], 28⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1508426002 2415919104 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 163817 (mod 262144): B = 1509743890 (mod 2415919104), clock 28, endpoint 80701616 + 129140163 z. -/
def route956 : Chain :=
  ⟨⟨1509743890, 2415919104⟩, 28, [], 28⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1509743890 2415919104 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 163885 (mod 262144): B = 1510370578 (mod 2415919104), clock 28, endpoint 80735114 + 129140163 z. -/
def route957 : Chain :=
  ⟨⟨1510370578, 2415919104⟩, 28, [], 28⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1510370578 2415919104 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 164754 (mod 262144): B = 1518379282 (mod 2415919104), clock 28, endpoint 243489629 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨1518379282, 2415919104⟩, 28, [], 28⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518379282 2415919104 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 164879 (mod 262144): B = 1519531282 (mod 2415919104), clock 28, endpoint 9024977 + 14348907 z. -/
def route959 : Chain :=
  ⟨⟨1519531282, 2415919104⟩, 28, [], 28⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1519531282 2415919104 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 165295 (mod 262144): B = 1523365138 (mod 2415919104), clock 28, endpoint 81429725 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨1523365138, 2415919104⟩, 28, [], 28⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523365138 2415919104 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 165394 (mod 262144): B = 1524277522 (mod 2415919104), clock 28, endpoint 733306439 + 1162261467 z. -/
def route961 : Chain :=
  ⟨⟨1524277522, 2415919104⟩, 28, [], 28⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524277522 2415919104 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 165401 (mod 262144): B = 1524342034 (mod 2415919104), clock 28, endpoint 244445825 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨1524342034, 2415919104⟩, 28, [], 28⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524342034 2415919104 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 165829 (mod 262144): B = 1528286482 (mod 2415919104), clock 28, endpoint 245078363 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨1528286482, 2415919104⟩, 28, [], 28⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528286482 2415919104 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 165843 (mod 262144): B = 1528415506 (mod 2415919104), clock 28, endpoint 245099054 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨1528415506, 2415919104⟩, 28, [], 28⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528415506 2415919104 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 165845 (mod 262144): B = 1528433938 (mod 2415919104), clock 28, endpoint 735306032 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨1528433938, 2415919104⟩, 28, [], 28⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528433938 2415919104 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 166071 (mod 262144): B = 1530516754 (mod 2415919104), clock 28, endpoint 245436014 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨1530516754, 2415919104⟩, 28, [], 28⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1530516754 2415919104 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 166622 (mod 262144): B = 1535594770 (mod 2415919104), clock 28, endpoint 246250331 + 387420489 z. -/
def route967 : Chain :=
  ⟨⟨1535594770, 2415919104⟩, 28, [], 28⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1535594770 2415919104 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 166802 (mod 262144): B = 1537253650 (mod 2415919104), clock 28, endpoint 739549055 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨1537253650, 2415919104⟩, 28, [], 28⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1537253650 2415919104 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 166928 (mod 262144): B = 1538414866 (mod 2415919104), clock 28, endpoint 246702566 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨1538414866, 2415919104⟩, 28, [], 28⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1538414866 2415919104 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 167034 (mod 262144): B = 1539391762 (mod 2415919104), clock 28, endpoint 82286408 + 129140163 z. -/
def route970 : Chain :=
  ⟨⟨1539391762, 2415919104⟩, 28, [], 28⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539391762 2415919104 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 167237 (mod 262144): B = 1541262610 (mod 2415919104), clock 28, endpoint 247159235 + 387420489 z. -/
def route971 : Chain :=
  ⟨⟨1541262610, 2415919104⟩, 28, [], 28⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541262610 2415919104 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 167313 (mod 262144): B = 1541963026 (mod 2415919104), clock 28, endpoint 247271555 + 387420489 z. -/
def route972 : Chain :=
  ⟨⟨1541963026, 2415919104⟩, 28, [], 28⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541963026 2415919104 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 167380 (mod 262144): B = 1542580498 (mod 2415919104), clock 28, endpoint 247370573 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨1542580498, 2415919104⟩, 28, [], 28⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542580498 2415919104 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 167689 (mod 262144): B = 1545428242 (mod 2415919104), clock 28, endpoint 247827242 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨1545428242, 2415919104⟩, 28, [], 28⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1545428242 2415919104 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 167877 (mod 262144): B = 1547160850 (mod 2415919104), clock 28, endpoint 744315257 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨1547160850, 2415919104⟩, 28, [], 28⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547160850 2415919104 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 168122 (mod 262144): B = 1549418770 (mod 2415919104), clock 28, endpoint 248467169 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨1549418770, 2415919104⟩, 28, [], 28⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1549418770 2415919104 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 168221 (mod 262144): B = 1550331154 (mod 2415919104), clock 28, endpoint 248613482 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨1550331154, 2415919104⟩, 28, [], 28⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1550331154 2415919104 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 168821 (mod 262144): B = 1555860754 (mod 2415919104), clock 28, endpoint 249500216 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨1555860754, 2415919104⟩, 28, [], 28⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1555860754 2415919104 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 169256 (mod 262144): B = 1559869714 (mod 2415919104), clock 28, endpoint 83381033 + 129140163 z. -/
def route979 : Chain :=
  ⟨⟨1559869714, 2415919104⟩, 28, [], 28⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559869714 2415919104 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 169347 (mod 262144): B = 1560708370 (mod 2415919104), clock 28, endpoint 750832760 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨1560708370, 2415919104⟩, 28, [], 28⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1560708370 2415919104 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 169461 (mod 262144): B = 1561758994 (mod 2415919104), clock 28, endpoint 751338200 + 1162261467 z. -/
def route981 : Chain :=
  ⟨⟨1561758994, 2415919104⟩, 28, [], 28⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1561758994 2415919104 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 169592 (mod 262144): B = 1562966290 (mod 2415919104), clock 28, endpoint 250639670 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨1562966290, 2415919104⟩, 28, [], 28⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562966290 2415919104 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 169822 (mod 262144): B = 1565085970 (mod 2415919104), clock 28, endpoint 83659862 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨1565085970, 2415919104⟩, 28, [], 28⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1565085970 2415919104 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 170050 (mod 262144): B = 1567187218 (mod 2415919104), clock 28, endpoint 83772182 + 129140163 z. -/
def route984 : Chain :=
  ⟨⟨1567187218, 2415919104⟩, 28, [], 28⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1567187218 2415919104 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 170145 (mod 262144): B = 1568062738 (mod 2415919104), clock 28, endpoint 83818982 + 129140163 z. -/
def route985 : Chain :=
  ⟨⟨1568062738, 2415919104⟩, 28, [], 28⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568062738 2415919104 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 170177 (mod 262144): B = 1568357650 (mod 2415919104), clock 28, endpoint 251504237 + 387420489 z. -/
def route986 : Chain :=
  ⟨⟨1568357650, 2415919104⟩, 28, [], 28⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568357650 2415919104 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 170261 (mod 262144): B = 1569131794 (mod 2415919104), clock 28, endpoint 251628383 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨1569131794, 2415919104⟩, 28, [], 28⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569131794 2415919104 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 170269 (mod 262144): B = 1569205522 (mod 2415919104), clock 28, endpoint 27960023 + 43046721 z. -/
def route988 : Chain :=
  ⟨⟨1569205522, 2415919104⟩, 28, [], 28⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569205522 2415919104 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 170882 (mod 262144): B = 1574854930 (mod 2415919104), clock 28, endpoint 84182051 + 129140163 z. -/
def route989 : Chain :=
  ⟨⟨1574854930, 2415919104⟩, 28, [], 28⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574854930 2415919104 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 171032 (mod 262144): B = 1576237330 (mod 2415919104), clock 28, endpoint 252767834 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨1576237330, 2415919104⟩, 28, [], 28⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576237330 2415919104 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 171208 (mod 262144): B = 1577859346 (mod 2415919104), clock 28, endpoint 253027943 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨1577859346, 2415919104⟩, 28, [], 28⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577859346 2415919104 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 171257 (mod 262144): B = 1578310930 (mod 2415919104), clock 28, endpoint 253100360 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨1578310930, 2415919104⟩, 28, [], 28⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1578310930 2415919104 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 171265 (mod 262144): B = 1578384658 (mod 2415919104), clock 28, endpoint 253112183 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨1578384658, 2415919104⟩, 28, [], 28⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1578384658 2415919104 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 171547 (mod 262144): B = 1580983570 (mod 2415919104), clock 28, endpoint 253528949 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨1580983570, 2415919104⟩, 28, [], 28⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580983570 2415919104 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 171842 (mod 262144): B = 1583702290 (mod 2415919104), clock 28, endpoint 253964927 + 387420489 z. -/
def route995 : Chain :=
  ⟨⟨1583702290, 2415919104⟩, 28, [], 28⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1583702290 2415919104 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 172191 (mod 262144): B = 1586918674 (mod 2415919104), clock 28, endpoint 28275635 + 43046721 z. -/
def route996 : Chain :=
  ⟨⟨1586918674, 2415919104⟩, 28, [], 28⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586918674 2415919104 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 172309 (mod 262144): B = 1588006162 (mod 2415919104), clock 28, endpoint 28295012 + 43046721 z. -/
def route997 : Chain :=
  ⟨⟨1588006162, 2415919104⟩, 28, [], 28⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1588006162 2415919104 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 172529 (mod 262144): B = 1590033682 (mod 2415919104), clock 28, endpoint 28331138 + 43046721 z. -/
def route998 : Chain :=
  ⟨⟨1590033682, 2415919104⟩, 28, [], 28⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590033682 2415919104 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 172575 (mod 262144): B = 1590457618 (mod 2415919104), clock 28, endpoint 9446231 + 14348907 z. -/
def route999 : Chain :=
  ⟨⟨1590457618, 2415919104⟩, 28, [], 28⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590457618 2415919104 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 172665 (mod 262144): B = 1591287058 (mod 2415919104), clock 28, endpoint 255181232 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨1591287058, 2415919104⟩, 28, [], 28⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1591287058 2415919104 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 172697 (mod 262144): B = 1591581970 (mod 2415919104), clock 28, endpoint 255228524 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨1591581970, 2415919104⟩, 28, [], 28⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1591581970 2415919104 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 172819 (mod 262144): B = 1592706322 (mod 2415919104), clock 28, endpoint 85136276 + 129140163 z. -/
def route1002 : Chain :=
  ⟨⟨1592706322, 2415919104⟩, 28, [], 28⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1592706322 2415919104 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 172871 (mod 262144): B = 1593185554 (mod 2415919104), clock 28, endpoint 28387298 + 43046721 z. -/
def route1003 : Chain :=
  ⟨⟨1593185554, 2415919104⟩, 28, [], 28⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593185554 2415919104 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 173273 (mod 262144): B = 1596890386 (mod 2415919104), clock 28, endpoint 768239369 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨1596890386, 2415919104⟩, 28, [], 28⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596890386 2415919104 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 173307 (mod 262144): B = 1597203730 (mod 2415919104), clock 28, endpoint 256130039 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨1597203730, 2415919104⟩, 28, [], 28⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597203730 2415919104 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 173421 (mod 262144): B = 1598254354 (mod 2415919104), clock 28, endpoint 256298519 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨1598254354, 2415919104⟩, 28, [], 28⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1598254354 2415919104 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 173474 (mod 262144): B = 1598742802 (mod 2415919104), clock 28, endpoint 2307391616 + 3486784401 z. -/
def route1007 : Chain :=
  ⟨⟨1598742802, 2415919104⟩, 28, [], 28⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1598742802 2415919104 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 173765 (mod 262144): B = 1601424658 (mod 2415919104), clock 28, endpoint 85602305 + 129140163 z. -/
def route1008 : Chain :=
  ⟨⟨1601424658, 2415919104⟩, 28, [], 28⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1601424658 2415919104 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 174040 (mod 262144): B = 1603959058 (mod 2415919104), clock 28, endpoint 257213333 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨1603959058, 2415919104⟩, 28, [], 28⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603959058 2415919104 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 174117 (mod 262144): B = 1604668690 (mod 2415919104), clock 28, endpoint 28591904 + 43046721 z. -/
def route1010 : Chain :=
  ⟨⟨1604668690, 2415919104⟩, 28, [], 28⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604668690 2415919104 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 174255 (mod 262144): B = 1605940498 (mod 2415919104), clock 28, endpoint 28614566 + 43046721 z. -/
def route1011 : Chain :=
  ⟨⟨1605940498, 2415919104⟩, 28, [], 28⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605940498 2415919104 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 174289 (mod 262144): B = 1606253842 (mod 2415919104), clock 28, endpoint 85860443 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨1606253842, 2415919104⟩, 28, [], 28⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606253842 2415919104 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 174306 (mod 262144): B = 1606410514 (mod 2415919104), clock 28, endpoint 257606453 + 387420489 z. -/
def route1013 : Chain :=
  ⟨⟨1606410514, 2415919104⟩, 28, [], 28⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606410514 2415919104 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 174567 (mod 262144): B = 1608815890 (mod 2415919104), clock 28, endpoint 85997396 + 129140163 z. -/
def route1014 : Chain :=
  ⟨⟨1608815890, 2415919104⟩, 28, [], 28⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1608815890 2415919104 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 174684 (mod 262144): B = 1609894162 (mod 2415919104), clock 28, endpoint 86055032 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨1609894162, 2415919104⟩, 28, [], 28⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609894162 2415919104 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 174777 (mod 262144): B = 1610751250 (mod 2415919104), clock 28, endpoint 258302540 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨1610751250, 2415919104⟩, 28, [], 28⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1610751250 2415919104 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 174808 (mod 262144): B = 1611036946 (mod 2415919104), clock 28, endpoint 775045061 + 1162261467 z. -/
def route1017 : Chain :=
  ⟨⟨1611036946, 2415919104⟩, 28, [], 28⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611036946 2415919104 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 175581 (mod 262144): B = 1618160914 (mod 2415919104), clock 28, endpoint 86496923 + 129140163 z. -/
def route1018 : Chain :=
  ⟨⟨1618160914, 2415919104⟩, 28, [], 28⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618160914 2415919104 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 175748 (mod 262144): B = 1619699986 (mod 2415919104), clock 28, endpoint 259737572 + 387420489 z. -/
def route1019 : Chain :=
  ⟨⟨1619699986, 2415919104⟩, 28, [], 28⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619699986 2415919104 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 175789 (mod 262144): B = 1620077842 (mod 2415919104), clock 28, endpoint 259798166 + 387420489 z. -/
def route1020 : Chain :=
  ⟨⟨1620077842, 2415919104⟩, 28, [], 28⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620077842 2415919104 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 175801 (mod 262144): B = 1620188434 (mod 2415919104), clock 28, endpoint 86605301 + 129140163 z. -/
def route1021 : Chain :=
  ⟨⟨1620188434, 2415919104⟩, 28, [], 28⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620188434 2415919104 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 175873 (mod 262144): B = 1620851986 (mod 2415919104), clock 28, endpoint 86640770 + 129140163 z. -/
def route1022 : Chain :=
  ⟨⟨1620851986, 2415919104⟩, 28, [], 28⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620851986 2415919104 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 176114 (mod 262144): B = 1623073042 (mod 2415919104), clock 28, endpoint 260278481 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨1623073042, 2415919104⟩, 28, [], 28⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1623073042 2415919104 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 176829 (mod 262144): B = 1629662482 (mod 2415919104), clock 28, endpoint 29037242 + 43046721 z. -/
def route1024 : Chain :=
  ⟨⟨1629662482, 2415919104⟩, 28, [], 28⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1629662482 2415919104 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 177041 (mod 262144): B = 1631616274 (mod 2415919104), clock 28, endpoint 261648488 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨1631616274, 2415919104⟩, 28, [], 28⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631616274 2415919104 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 177157 (mod 262144): B = 1632685330 (mod 2415919104), clock 28, endpoint 87273308 + 129140163 z. -/
def route1026 : Chain :=
  ⟨⟨1632685330, 2415919104⟩, 28, [], 28⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632685330 2415919104 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 177164 (mod 262144): B = 1632749842 (mod 2415919104), clock 28, endpoint 261830267 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨1632749842, 2415919104⟩, 28, [], 28⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632749842 2415919104 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 177377 (mod 262144): B = 1634712850 (mod 2415919104), clock 28, endpoint 786435176 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨1634712850, 2415919104⟩, 28, [], 28⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634712850 2415919104 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 177427 (mod 262144): B = 1635173650 (mod 2415919104), clock 28, endpoint 262218953 + 387420489 z. -/
def route1029 : Chain :=
  ⟨⟨1635173650, 2415919104⟩, 28, [], 28⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1635173650 2415919104 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 177493 (mod 262144): B = 1635781906 (mod 2415919104), clock 28, endpoint 262316495 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨1635781906, 2415919104⟩, 28, [], 28⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1635781906 2415919104 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 178602 (mod 262144): B = 1646002450 (mod 2415919104), clock 28, endpoint 263955476 + 387420489 z. -/
def route1031 : Chain :=
  ⟨⟨1646002450, 2415919104⟩, 28, [], 28⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646002450 2415919104 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 178714 (mod 262144): B = 1647034642 (mod 2415919104), clock 28, endpoint 792362999 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨1647034642, 2415919104⟩, 28, [], 28⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1647034642 2415919104 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 179089 (mod 262144): B = 1650490642 (mod 2415919104), clock 28, endpoint 29408357 + 43046721 z. -/
def route1033 : Chain :=
  ⟨⟨1650490642, 2415919104⟩, 28, [], 28⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650490642 2415919104 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 179215 (mod 262144): B = 1651651858 (mod 2415919104), clock 28, endpoint 29429048 + 43046721 z. -/
def route1034 : Chain :=
  ⟨⟨1651651858, 2415919104⟩, 28, [], 28⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651651858 2415919104 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 179341 (mod 262144): B = 1652813074 (mod 2415919104), clock 28, endpoint 88349213 + 129140163 z. -/
def route1035 : Chain :=
  ⟨⟨1652813074, 2415919104⟩, 28, [], 28⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652813074 2415919104 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 179358 (mod 262144): B = 1652969746 (mod 2415919104), clock 28, endpoint 265072763 + 387420489 z. -/
def route1036 : Chain :=
  ⟨⟨1652969746, 2415919104⟩, 28, [], 28⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652969746 2415919104 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 179652 (mod 262144): B = 1655679250 (mod 2415919104), clock 28, endpoint 265507262 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨1655679250, 2415919104⟩, 28, [], 28⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655679250 2415919104 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 180226 (mod 262144): B = 1660969234 (mod 2415919104), clock 28, endpoint 88785191 + 129140163 z. -/
def route1038 : Chain :=
  ⟨⟨1660969234, 2415919104⟩, 28, [], 28⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660969234 2415919104 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 180241 (mod 262144): B = 1661107474 (mod 2415919104), clock 28, endpoint 799133222 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨1661107474, 2415919104⟩, 28, [], 28⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661107474 2415919104 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 180669 (mod 262144): B = 1665051922 (mod 2415919104), clock 28, endpoint 267010283 + 387420489 z. -/
def route1040 : Chain :=
  ⟨⟨1665051922, 2415919104⟩, 28, [], 28⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665051922 2415919104 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 180678 (mod 262144): B = 1665134866 (mod 2415919104), clock 28, endpoint 89007860 + 129140163 z. -/
def route1041 : Chain :=
  ⟨⟨1665134866, 2415919104⟩, 28, [], 28⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665134866 2415919104 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 180711 (mod 262144): B = 1665438994 (mod 2415919104), clock 28, endpoint 9891569 + 14348907 z. -/
def route1042 : Chain :=
  ⟨⟨1665438994, 2415919104⟩, 28, [], 28⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665438994 2415919104 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 180724 (mod 262144): B = 1665558802 (mod 2415919104), clock 28, endpoint 267091562 + 387420489 z. -/
def route1043 : Chain :=
  ⟨⟨1665558802, 2415919104⟩, 28, [], 28⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665558802 2415919104 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 180895 (mod 262144): B = 1667134738 (mod 2415919104), clock 28, endpoint 89114762 + 129140163 z. -/
def route1044 : Chain :=
  ⟨⟨1667134738, 2415919104⟩, 28, [], 28⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667134738 2415919104 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 181077 (mod 262144): B = 1668812050 (mod 2415919104), clock 28, endpoint 89204420 + 129140163 z. -/
def route1045 : Chain :=
  ⟨⟨1668812050, 2415919104⟩, 28, [], 28⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668812050 2415919104 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 181160 (mod 262144): B = 1669576978 (mod 2415919104), clock 28, endpoint 267735923 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨1669576978, 2415919104⟩, 28, [], 28⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669576978 2415919104 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 181298 (mod 262144): B = 1670848786 (mod 2415919104), clock 28, endpoint 267939872 + 387420489 z. -/
def route1047 : Chain :=
  ⟨⟨1670848786, 2415919104⟩, 28, [], 28⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670848786 2415919104 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 181358 (mod 262144): B = 1671401746 (mod 2415919104), clock 28, endpoint 89342849 + 129140163 z. -/
def route1048 : Chain :=
  ⟨⟨1671401746, 2415919104⟩, 28, [], 28⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1671401746 2415919104 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 181634 (mod 262144): B = 1673945362 (mod 2415919104), clock 28, endpoint 29826272 + 43046721 z. -/
def route1049 : Chain :=
  ⟨⟨1673945362, 2415919104⟩, 28, [], 28⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673945362 2415919104 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 181726 (mod 262144): B = 1674793234 (mod 2415919104), clock 28, endpoint 268572410 + 387420489 z. -/
def route1050 : Chain :=
  ⟨⟨1674793234, 2415919104⟩, 28, [], 28⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1674793234 2415919104 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 181805 (mod 262144): B = 1675521298 (mod 2415919104), clock 28, endpoint 29854352 + 43046721 z. -/
def route1051 : Chain :=
  ⟨⟨1675521298, 2415919104⟩, 28, [], 28⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1675521298 2415919104 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 181867 (mod 262144): B = 1676092690 (mod 2415919104), clock 28, endpoint 89593598 + 129140163 z. -/
def route1052 : Chain :=
  ⟨⟨1676092690, 2415919104⟩, 28, [], 28⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676092690 2415919104 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 181927 (mod 262144): B = 1676645650 (mod 2415919104), clock 28, endpoint 29874386 + 43046721 z. -/
def route1053 : Chain :=
  ⟨⟨1676645650, 2415919104⟩, 28, [], 28⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676645650 2415919104 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 182141 (mod 262144): B = 1678617874 (mod 2415919104), clock 28, endpoint 89728580 + 129140163 z. -/
def route1054 : Chain :=
  ⟨⟨1678617874, 2415919104⟩, 28, [], 28⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678617874 2415919104 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 182241 (mod 262144): B = 1679539474 (mod 2415919104), clock 28, endpoint 269333525 + 387420489 z. -/
def route1055 : Chain :=
  ⟨⟨1679539474, 2415919104⟩, 28, [], 28⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1679539474 2415919104 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 182373 (mod 262144): B = 1680755986 (mod 2415919104), clock 28, endpoint 89842871 + 129140163 z. -/
def route1056 : Chain :=
  ⟨⟨1680755986, 2415919104⟩, 28, [], 28⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680755986 2415919104 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 182649 (mod 262144): B = 1683299602 (mod 2415919104), clock 28, endpoint 269936504 + 387420489 z. -/
def route1057 : Chain :=
  ⟨⟨1683299602, 2415919104⟩, 28, [], 28⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683299602 2415919104 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 182866 (mod 262144): B = 1685299474 (mod 2415919104), clock 28, endpoint 90085736 + 129140163 z. -/
def route1058 : Chain :=
  ⟨⟨1685299474, 2415919104⟩, 28, [], 28⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685299474 2415919104 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 183047 (mod 262144): B = 1686967570 (mod 2415919104), clock 28, endpoint 30058301 + 43046721 z. -/
def route1059 : Chain :=
  ⟨⟨1686967570, 2415919104⟩, 28, [], 28⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686967570 2415919104 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 183337 (mod 262144): B = 1689640210 (mod 2415919104), clock 28, endpoint 90317765 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨1689640210, 2415919104⟩, 28, [], 28⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689640210 2415919104 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 183389 (mod 262144): B = 1690119442 (mod 2415919104), clock 28, endpoint 30114461 + 43046721 z. -/
def route1061 : Chain :=
  ⟨⟨1690119442, 2415919104⟩, 28, [], 28⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1690119442 2415919104 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 184393 (mod 262144): B = 1699372306 (mod 2415919104), clock 28, endpoint 90837983 + 129140163 z. -/
def route1062 : Chain :=
  ⟨⟨1699372306, 2415919104⟩, 28, [], 28⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1699372306 2415919104 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 184520 (mod 262144): B = 1700542738 (mod 2415919104), clock 28, endpoint 272701640 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨1700542738, 2415919104⟩, 28, [], 28⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1700542738 2415919104 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 184577 (mod 262144): B = 1701068050 (mod 2415919104), clock 28, endpoint 272785880 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨1701068050, 2415919104⟩, 28, [], 28⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701068050 2415919104 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 184621 (mod 262144): B = 1701473554 (mod 2415919104), clock 28, endpoint 90950303 + 129140163 z. -/
def route1065 : Chain :=
  ⟨⟨1701473554, 2415919104⟩, 28, [], 28⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701473554 2415919104 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 184628 (mod 262144): B = 1701538066 (mod 2415919104), clock 28, endpoint 272861252 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨1701538066, 2415919104⟩, 28, [], 28⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701538066 2415919104 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 185122 (mod 262144): B = 1706090770 (mod 2415919104), clock 28, endpoint 7386965930 + 10460353203 z. -/
def route1067 : Chain :=
  ⟨⟨1706090770, 2415919104⟩, 28, [], 28⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706090770 2415919104 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 185278 (mod 262144): B = 1707528466 (mod 2415919104), clock 28, endpoint 91273961 + 129140163 z. -/
def route1068 : Chain :=
  ⟨⟨1707528466, 2415919104⟩, 28, [], 28⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1707528466 2415919104 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 185373 (mod 262144): B = 1708403986 (mod 2415919104), clock 28, endpoint 91320761 + 129140163 z. -/
def route1069 : Chain :=
  ⟨⟨1708403986, 2415919104⟩, 28, [], 28⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708403986 2415919104 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 185409 (mod 262144): B = 1708735762 (mod 2415919104), clock 28, endpoint 274015487 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨1708735762, 2415919104⟩, 28, [], 28⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708735762 2415919104 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 185747 (mod 262144): B = 1711850770 (mod 2415919104), clock 28, endpoint 274515014 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨1711850770, 2415919104⟩, 28, [], 28⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711850770 2415919104 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 185775 (mod 262144): B = 1712108818 (mod 2415919104), clock 28, endpoint 30506267 + 43046721 z. -/
def route1072 : Chain :=
  ⟨⟨1712108818, 2415919104⟩, 28, [], 28⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1712108818 2415919104 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 186066 (mod 262144): B = 1714790674 (mod 2415919104), clock 28, endpoint 274986461 + 387420489 z. -/
def route1073 : Chain :=
  ⟨⟨1714790674, 2415919104⟩, 28, [], 28⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714790674 2415919104 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 186091 (mod 262144): B = 1715021074 (mod 2415919104), clock 28, endpoint 91674470 + 129140163 z. -/
def route1074 : Chain :=
  ⟨⟨1715021074, 2415919104⟩, 28, [], 28⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1715021074 2415919104 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 186729 (mod 262144): B = 1720900882 (mod 2415919104), clock 28, endpoint 91988768 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨1720900882, 2415919104⟩, 28, [], 28⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1720900882 2415919104 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 186786 (mod 262144): B = 1721426194 (mod 2415919104), clock 28, endpoint 92016848 + 129140163 z. -/
def route1076 : Chain :=
  ⟨⟨1721426194, 2415919104⟩, 28, [], 28⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721426194 2415919104 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 186789 (mod 262144): B = 1721453842 (mod 2415919104), clock 28, endpoint 30672776 + 43046721 z. -/
def route1077 : Chain :=
  ⟨⟨1721453842, 2415919104⟩, 28, [], 28⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721453842 2415919104 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 186895 (mod 262144): B = 1722430738 (mod 2415919104), clock 28, endpoint 30690182 + 43046721 z. -/
def route1078 : Chain :=
  ⟨⟨1722430738, 2415919104⟩, 28, [], 28⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722430738 2415919104 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 187141 (mod 262144): B = 1724697874 (mod 2415919104), clock 28, endpoint 276575195 + 387420489 z. -/
def route1079 : Chain :=
  ⟨⟨1724697874, 2415919104⟩, 28, [], 28⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724697874 2415919104 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 187690 (mod 262144): B = 1729757458 (mod 2415919104), clock 28, endpoint 92462186 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨1729757458, 2415919104⟩, 28, [], 28⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729757458 2415919104 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 187742 (mod 262144): B = 1730236690 (mod 2415919104), clock 28, endpoint 30829268 + 43046721 z. -/
def route1081 : Chain :=
  ⟨⟨1730236690, 2415919104⟩, 28, [], 28⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1730236690 2415919104 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 187970 (mod 262144): B = 1732337938 (mod 2415919104), clock 28, endpoint 30866708 + 43046721 z. -/
def route1082 : Chain :=
  ⟨⟨1732337938, 2415919104⟩, 28, [], 28⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732337938 2415919104 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 188011 (mod 262144): B = 1732715794 (mod 2415919104), clock 28, endpoint 277860962 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨1732715794, 2415919104⟩, 28, [], 28⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1732715794 2415919104 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 188370 (mod 262144): B = 1736024338 (mod 2415919104), clock 28, endpoint 92797175 + 129140163 z. -/
def route1084 : Chain :=
  ⟨⟨1736024338, 2415919104⟩, 28, [], 28⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736024338 2415919104 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 188517 (mod 262144): B = 1737379090 (mod 2415919104), clock 28, endpoint 10318844 + 14348907 z. -/
def route1085 : Chain :=
  ⟨⟨1737379090, 2415919104⟩, 28, [], 28⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737379090 2415919104 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 188703 (mod 262144): B = 1739093266 (mod 2415919104), clock 28, endpoint 30987074 + 43046721 z. -/
def route1086 : Chain :=
  ⟨⟨1739093266, 2415919104⟩, 28, [], 28⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1739093266 2415919104 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 188811 (mod 262144): B = 1740088594 (mod 2415919104), clock 28, endpoint 93014426 + 129140163 z. -/
def route1087 : Chain :=
  ⟨⟨1740088594, 2415919104⟩, 28, [], 28⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1740088594 2415919104 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 189045 (mod 262144): B = 1742245138 (mod 2415919104), clock 28, endpoint 838167302 + 1162261467 z. -/
def route1088 : Chain :=
  ⟨⟨1742245138, 2415919104⟩, 28, [], 28⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1742245138 2415919104 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 189160 (mod 262144): B = 1743304978 (mod 2415919104), clock 28, endpoint 93186353 + 129140163 z. -/
def route1089 : Chain :=
  ⟨⟨1743304978, 2415919104⟩, 28, [], 28⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743304978 2415919104 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 189253 (mod 262144): B = 1744162066 (mod 2415919104), clock 28, endpoint 279696503 + 387420489 z. -/
def route1090 : Chain :=
  ⟨⟨1744162066, 2415919104⟩, 28, [], 28⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744162066 2415919104 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 189274 (mod 262144): B = 1744355602 (mod 2415919104), clock 28, endpoint 93242513 + 129140163 z. -/
def route1091 : Chain :=
  ⟨⟨1744355602, 2415919104⟩, 28, [], 28⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744355602 2415919104 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 189365 (mod 262144): B = 1745194258 (mod 2415919104), clock 28, endpoint 839586080 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨1745194258, 2415919104⟩, 28, [], 28⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745194258 2415919104 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 189597 (mod 262144): B = 1747332370 (mod 2415919104), clock 28, endpoint 93401633 + 129140163 z. -/
def route1093 : Chain :=
  ⟨⟨1747332370, 2415919104⟩, 28, [], 28⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747332370 2415919104 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 189705 (mod 262144): B = 1748327698 (mod 2415919104), clock 28, endpoint 280364510 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨1748327698, 2415919104⟩, 28, [], 28⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748327698 2415919104 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 189772 (mod 262144): B = 1748945170 (mod 2415919104), clock 28, endpoint 280463528 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨1748945170, 2415919104⟩, 28, [], 28⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748945170 2415919104 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 189981 (mod 262144): B = 1750871314 (mod 2415919104), clock 28, endpoint 280772408 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨1750871314, 2415919104⟩, 28, [], 28⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750871314 2415919104 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 190024 (mod 262144): B = 1751267602 (mod 2415919104), clock 28, endpoint 280835957 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨1751267602, 2415919104⟩, 28, [], 28⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751267602 2415919104 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 190049 (mod 262144): B = 1751498002 (mod 2415919104), clock 28, endpoint 93624302 + 129140163 z. -/
def route1098 : Chain :=
  ⟨⟨1751498002, 2415919104⟩, 28, [], 28⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751498002 2415919104 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 190214 (mod 262144): B = 1753018642 (mod 2415919104), clock 28, endpoint 281116757 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨1753018642, 2415919104⟩, 28, [], 28⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753018642 2415919104 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 190259 (mod 262144): B = 1753433362 (mod 2415919104), clock 28, endpoint 93727754 + 129140163 z. -/
def route1100 : Chain :=
  ⟨⟨1753433362, 2415919104⟩, 28, [], 28⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753433362 2415919104 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 190277 (mod 262144): B = 1753599250 (mod 2415919104), clock 28, endpoint 93736622 + 129140163 z. -/
def route1101 : Chain :=
  ⟨⟨1753599250, 2415919104⟩, 28, [], 28⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753599250 2415919104 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 190558 (mod 262144): B = 1756188946 (mod 2415919104), clock 28, endpoint 93875051 + 129140163 z. -/
def route1102 : Chain :=
  ⟨⟨1756188946, 2415919104⟩, 28, [], 28⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1756188946 2415919104 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 190725 (mod 262144): B = 1757728018 (mod 2415919104), clock 28, endpoint 93957320 + 129140163 z. -/
def route1103 : Chain :=
  ⟨⟨1757728018, 2415919104⟩, 28, [], 28⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1757728018 2415919104 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 190729 (mod 262144): B = 1757764882 (mod 2415919104), clock 28, endpoint 93959291 + 129140163 z. -/
def route1104 : Chain :=
  ⟨⟨1757764882, 2415919104⟩, 28, [], 28⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1757764882 2415919104 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 190853 (mod 262144): B = 1758907666 (mod 2415919104), clock 28, endpoint 31340126 + 43046721 z. -/
def route1105 : Chain :=
  ⟨⟨1758907666, 2415919104⟩, 28, [], 28⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1758907666 2415919104 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 190993 (mod 262144): B = 1760197906 (mod 2415919104), clock 28, endpoint 282268034 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨1760197906, 2415919104⟩, 28, [], 28⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760197906 2415919104 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 191104 (mod 262144): B = 1761220882 (mod 2415919104), clock 28, endpoint 282432080 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨1761220882, 2415919104⟩, 28, [], 28⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761220882 2415919104 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 191232 (mod 262144): B = 1762400530 (mod 2415919104), clock 28, endpoint 282621251 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨1762400530, 2415919104⟩, 28, [], 28⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762400530 2415919104 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 191250 (mod 262144): B = 1762566418 (mod 2415919104), clock 28, endpoint 282647852 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨1762566418, 2415919104⟩, 28, [], 28⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762566418 2415919104 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 191648 (mod 262144): B = 1766234386 (mod 2415919104), clock 28, endpoint 94412018 + 129140163 z. -/
def route1110 : Chain :=
  ⟨⟨1766234386, 2415919104⟩, 28, [], 28⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766234386 2415919104 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 191700 (mod 262144): B = 1766713618 (mod 2415919104), clock 28, endpoint 31479212 + 43046721 z. -/
def route1111 : Chain :=
  ⟨⟨1766713618, 2415919104⟩, 28, [], 28⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766713618 2415919104 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 191853 (mod 262144): B = 1768123666 (mod 2415919104), clock 28, endpoint 850617065 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨1768123666, 2415919104⟩, 28, [], 28⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768123666 2415919104 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 191969 (mod 262144): B = 1769192722 (mod 2415919104), clock 28, endpoint 283710458 + 387420489 z. -/
def route1113 : Chain :=
  ⟨⟨1769192722, 2415919104⟩, 28, [], 28⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769192722 2415919104 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 192092 (mod 262144): B = 1770326290 (mod 2415919104), clock 28, endpoint 283892237 + 387420489 z. -/
def route1114 : Chain :=
  ⟨⟨1770326290, 2415919104⟩, 28, [], 28⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770326290 2415919104 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 192345 (mod 262144): B = 1772657938 (mod 2415919104), clock 28, endpoint 852798431 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨1772657938, 2415919104⟩, 28, [], 28⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1772657938 2415919104 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 192543 (mod 262144): B = 1774482706 (mod 2415919104), clock 28, endpoint 284558771 + 387420489 z. -/
def route1116 : Chain :=
  ⟨⟨1774482706, 2415919104⟩, 28, [], 28⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774482706 2415919104 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 192666 (mod 262144): B = 1775616274 (mod 2415919104), clock 28, endpoint 94913516 + 129140163 z. -/
def route1117 : Chain :=
  ⟨⟨1775616274, 2415919104⟩, 28, [], 28⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1775616274 2415919104 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 193346 (mod 262144): B = 1781883154 (mod 2415919104), clock 28, endpoint 95248505 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨1781883154, 2415919104⟩, 28, [], 28⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781883154 2415919104 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 193384 (mod 262144): B = 1782233362 (mod 2415919104), clock 28, endpoint 95267225 + 129140163 z. -/
def route1119 : Chain :=
  ⟨⟨1782233362, 2415919104⟩, 28, [], 28⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1782233362 2415919104 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 193608 (mod 262144): B = 1784297746 (mod 2415919104), clock 28, endpoint 95377574 + 129140163 z. -/
def route1120 : Chain :=
  ⟨⟨1784297746, 2415919104⟩, 28, [], 28⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784297746 2415919104 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 194017 (mod 262144): B = 1788067090 (mod 2415919104), clock 28, endpoint 31859687 + 43046721 z. -/
def route1121 : Chain :=
  ⟨⟨1788067090, 2415919104⟩, 28, [], 28⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788067090 2415919104 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 194045 (mod 262144): B = 1788325138 (mod 2415919104), clock 28, endpoint 31864286 + 43046721 z. -/
def route1122 : Chain :=
  ⟨⟨1788325138, 2415919104⟩, 28, [], 28⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788325138 2415919104 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 194178 (mod 262144): B = 1789550866 (mod 2415919104), clock 28, endpoint 95658374 + 129140163 z. -/
def route1123 : Chain :=
  ⟨⟨1789550866, 2415919104⟩, 28, [], 28⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789550866 2415919104 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 194193 (mod 262144): B = 1789689106 (mod 2415919104), clock 28, endpoint 95665763 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨1789689106, 2415919104⟩, 28, [], 28⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789689106 2415919104 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 194421 (mod 262144): B = 1791790354 (mod 2415919104), clock 28, endpoint 95778083 + 129140163 z. -/
def route1125 : Chain :=
  ⟨⟨1791790354, 2415919104⟩, 28, [], 28⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791790354 2415919104 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 194472 (mod 262144): B = 1792260370 (mod 2415919104), clock 28, endpoint 287409620 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨1792260370, 2415919104⟩, 28, [], 28⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792260370 2415919104 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 194580 (mod 262144): B = 1793255698 (mod 2415919104), clock 28, endpoint 287569232 + 387420489 z. -/
def route1127 : Chain :=
  ⟨⟨1793255698, 2415919104⟩, 28, [], 28⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793255698 2415919104 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 194605 (mod 262144): B = 1793486098 (mod 2415919104), clock 28, endpoint 287606180 + 387420489 z. -/
def route1128 : Chain :=
  ⟨⟨1793486098, 2415919104⟩, 28, [], 28⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793486098 2415919104 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 194754 (mod 262144): B = 1794859282 (mod 2415919104), clock 28, endpoint 31980710 + 43046721 z. -/
def route1129 : Chain :=
  ⟨⟨1794859282, 2415919104⟩, 28, [], 28⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1794859282 2415919104 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 195047 (mod 262144): B = 1797559570 (mod 2415919104), clock 28, endpoint 32028824 + 43046721 z. -/
def route1130 : Chain :=
  ⟨⟨1797559570, 2415919104⟩, 28, [], 28⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797559570 2415919104 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 195253 (mod 262144): B = 1799458066 (mod 2415919104), clock 28, endpoint 96187952 + 129140163 z. -/
def route1131 : Chain :=
  ⟨⟨1799458066, 2415919104⟩, 28, [], 28⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799458066 2415919104 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 195263 (mod 262144): B = 1799550226 (mod 2415919104), clock 28, endpoint 32064293 + 43046721 z. -/
def route1132 : Chain :=
  ⟨⟨1799550226, 2415919104⟩, 28, [], 28⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799550226 2415919104 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 195642 (mod 262144): B = 1803043090 (mod 2415919104), clock 28, endpoint 289138754 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨1803043090, 2415919104⟩, 28, [], 28⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1803043090 2415919104 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 195866 (mod 262144): B = 1805107474 (mod 2415919104), clock 28, endpoint 2605228211 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨1805107474, 2415919104⟩, 28, [], 28⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805107474 2415919104 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 195912 (mod 262144): B = 1805531410 (mod 2415919104), clock 28, endpoint 289537784 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨1805531410, 2415919104⟩, 28, [], 28⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805531410 2415919104 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 196137 (mod 262144): B = 1807605010 (mod 2415919104), clock 28, endpoint 289870310 + 387420489 z. -/
def route1136 : Chain :=
  ⟨⟨1807605010, 2415919104⟩, 28, [], 28⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807605010 2415919104 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 196213 (mod 262144): B = 1808305426 (mod 2415919104), clock 28, endpoint 289982630 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨1808305426, 2415919104⟩, 28, [], 28⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808305426 2415919104 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 196229 (mod 262144): B = 1808452882 (mod 2415919104), clock 28, endpoint 96668759 + 129140163 z. -/
def route1138 : Chain :=
  ⟨⟨1808452882, 2415919104⟩, 28, [], 28⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808452882 2415919104 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 196343 (mod 262144): B = 1809503506 (mod 2415919104), clock 28, endpoint 96724919 + 129140163 z. -/
def route1139 : Chain :=
  ⟨⟨1809503506, 2415919104⟩, 28, [], 28⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809503506 2415919104 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 196624 (mod 262144): B = 1812093202 (mod 2415919104), clock 28, endpoint 96863348 + 129140163 z. -/
def route1140 : Chain :=
  ⟨⟨1812093202, 2415919104⟩, 28, [], 28⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1812093202 2415919104 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 196717 (mod 262144): B = 1812950290 (mod 2415919104), clock 28, endpoint 290727488 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨1812950290, 2415919104⟩, 28, [], 28⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1812950290 2415919104 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 196738 (mod 262144): B = 1813143826 (mod 2415919104), clock 28, endpoint 96919508 + 129140163 z. -/
def route1142 : Chain :=
  ⟨⟨1813143826, 2415919104⟩, 28, [], 28⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813143826 2415919104 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 196743 (mod 262144): B = 1813189906 (mod 2415919104), clock 28, endpoint 96921971 + 129140163 z. -/
def route1143 : Chain :=
  ⟨⟨1813189906, 2415919104⟩, 28, [], 28⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813189906 2415919104 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 196757 (mod 262144): B = 1813318930 (mod 2415919104), clock 28, endpoint 32309624 + 43046721 z. -/
def route1144 : Chain :=
  ⟨⟨1813318930, 2415919104⟩, 28, [], 28⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813318930 2415919104 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 196837 (mod 262144): B = 1814056210 (mod 2415919104), clock 28, endpoint 96968279 + 129140163 z. -/
def route1145 : Chain :=
  ⟨⟨1814056210, 2415919104⟩, 28, [], 28⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814056210 2415919104 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 197129 (mod 262144): B = 1816747282 (mod 2415919104), clock 28, endpoint 874009136 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨1816747282, 2415919104⟩, 28, [], 28⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816747282 2415919104 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 197173 (mod 262144): B = 1817152786 (mod 2415919104), clock 28, endpoint 291401408 + 387420489 z. -/
def route1147 : Chain :=
  ⟨⟨1817152786, 2415919104⟩, 28, [], 28⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817152786 2415919104 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 197190 (mod 262144): B = 1817309458 (mod 2415919104), clock 28, endpoint 97142177 + 129140163 z. -/
def route1148 : Chain :=
  ⟨⟨1817309458, 2415919104⟩, 28, [], 28⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817309458 2415919104 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 197248 (mod 262144): B = 1817843986 (mod 2415919104), clock 28, endpoint 874536743 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨1817843986, 2415919104⟩, 28, [], 28⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817843986 2415919104 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 197413 (mod 262144): B = 1819364626 (mod 2415919104), clock 28, endpoint 32417345 + 43046721 z. -/
def route1150 : Chain :=
  ⟨⟨1819364626, 2415919104⟩, 28, [], 28⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819364626 2415919104 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 197509 (mod 262144): B = 1820249362 (mod 2415919104), clock 28, endpoint 875693936 + 1162261467 z. -/
def route1151 : Chain :=
  ⟨⟨1820249362, 2415919104⟩, 28, [], 28⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820249362 2415919104 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 197545 (mod 262144): B = 1820581138 (mod 2415919104), clock 28, endpoint 291951182 + 387420489 z. -/
def route1152 : Chain :=
  ⟨⟨1820581138, 2415919104⟩, 28, [], 28⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820581138 2415919104 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 197679 (mod 262144): B = 1821816082 (mod 2415919104), clock 28, endpoint 10820342 + 14348907 z. -/
def route1153 : Chain :=
  ⟨⟨1821816082, 2415919104⟩, 28, [], 28⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1821816082 2415919104 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 197700 (mod 262144): B = 1822009618 (mod 2415919104), clock 28, endpoint 876540764 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨1822009618, 2415919104⟩, 28, [], 28⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822009618 2415919104 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 197790 (mod 262144): B = 1822839058 (mod 2415919104), clock 28, endpoint 876939797 + 1162261467 z. -/
def route1155 : Chain :=
  ⟨⟨1822839058, 2415919104⟩, 28, [], 28⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822839058 2415919104 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 197794 (mod 262144): B = 1822875922 (mod 2415919104), clock 28, endpoint 97439726 + 129140163 z. -/
def route1156 : Chain :=
  ⟨⟨1822875922, 2415919104⟩, 28, [], 28⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822875922 2415919104 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 197899 (mod 262144): B = 1823843602 (mod 2415919104), clock 28, endpoint 10832384 + 14348907 z. -/
def route1157 : Chain :=
  ⟨⟨1823843602, 2415919104⟩, 28, [], 28⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823843602 2415919104 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 198185 (mod 262144): B = 1826479378 (mod 2415919104), clock 28, endpoint 878691098 + 1162261467 z. -/
def route1158 : Chain :=
  ⟨⟨1826479378, 2415919104⟩, 28, [], 28⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826479378 2415919104 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 198541 (mod 262144): B = 1829760274 (mod 2415919104), clock 28, endpoint 32602574 + 43046721 z. -/
def route1159 : Chain :=
  ⟨⟨1829760274, 2415919104⟩, 28, [], 28⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829760274 2415919104 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 198675 (mod 262144): B = 1830995218 (mod 2415919104), clock 28, endpoint 880863599 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨1830995218, 2415919104⟩, 28, [], 28⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1830995218 2415919104 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 198706 (mod 262144): B = 1831280914 (mod 2415919104), clock 28, endpoint 293667014 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨1831280914, 2415919104⟩, 28, [], 28⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1831280914 2415919104 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 199211 (mod 262144): B = 1835934994 (mod 2415919104), clock 28, endpoint 98137784 + 129140163 z. -/
def route1162 : Chain :=
  ⟨⟨1835934994, 2415919104⟩, 28, [], 28⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1835934994 2415919104 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 199221 (mod 262144): B = 1836027154 (mod 2415919104), clock 28, endpoint 32714237 + 43046721 z. -/
def route1163 : Chain :=
  ⟨⟨1836027154, 2415919104⟩, 28, [], 28⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836027154 2415919104 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 199564 (mod 262144): B = 1839188242 (mod 2415919104), clock 28, endpoint 98311682 + 129140163 z. -/
def route1164 : Chain :=
  ⟨⟨1839188242, 2415919104⟩, 28, [], 28⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839188242 2415919104 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 199586 (mod 262144): B = 1839390994 (mod 2415919104), clock 28, endpoint 294967559 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨1839390994, 2415919104⟩, 28, [], 28⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839390994 2415919104 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 199594 (mod 262144): B = 1839464722 (mod 2415919104), clock 28, endpoint 294979382 + 387420489 z. -/
def route1166 : Chain :=
  ⟨⟨1839464722, 2415919104⟩, 28, [], 28⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1839464722 2415919104 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 200282 (mod 262144): B = 1845805330 (mod 2415919104), clock 28, endpoint 98665391 + 129140163 z. -/
def route1167 : Chain :=
  ⟨⟨1845805330, 2415919104⟩, 28, [], 28⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845805330 2415919104 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 200495 (mod 262144): B = 1847768338 (mod 2415919104), clock 28, endpoint 32923442 + 43046721 z. -/
def route1168 : Chain :=
  ⟨⟨1847768338, 2415919104⟩, 28, [], 28⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1847768338 2415919104 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 200542 (mod 262144): B = 1848201490 (mod 2415919104), clock 28, endpoint 296380424 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨1848201490, 2415919104⟩, 28, [], 28⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1848201490 2415919104 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 200685 (mod 262144): B = 1849519378 (mod 2415919104), clock 28, endpoint 98863922 + 129140163 z. -/
def route1170 : Chain :=
  ⟨⟨1849519378, 2415919104⟩, 28, [], 28⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1849519378 2415919104 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 200738 (mod 262144): B = 1850007826 (mod 2415919104), clock 28, endpoint 98890031 + 129140163 z. -/
def route1171 : Chain :=
  ⟨⟨1850007826, 2415919104⟩, 28, [], 28⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850007826 2415919104 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 200848 (mod 262144): B = 1851021586 (mod 2415919104), clock 28, endpoint 98944220 + 129140163 z. -/
def route1172 : Chain :=
  ⟨⟨1851021586, 2415919104⟩, 28, [], 28⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1851021586 2415919104 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 201019 (mod 262144): B = 1852597522 (mod 2415919104), clock 28, endpoint 99028460 + 129140163 z. -/
def route1173 : Chain :=
  ⟨⟨1852597522, 2415919104⟩, 28, [], 28⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852597522 2415919104 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 201121 (mod 262144): B = 1853537554 (mod 2415919104), clock 28, endpoint 297236123 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨1853537554, 2415919104⟩, 28, [], 28⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853537554 2415919104 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 201717 (mod 262144): B = 1859030290 (mod 2415919104), clock 28, endpoint 298116947 + 387420489 z. -/
def route1175 : Chain :=
  ⟨⟨1859030290, 2415919104⟩, 28, [], 28⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1859030290 2415919104 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 201798 (mod 262144): B = 1859776786 (mod 2415919104), clock 28, endpoint 298236656 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨1859776786, 2415919104⟩, 28, [], 28⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1859776786 2415919104 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 202074 (mod 262144): B = 1862320402 (mod 2415919104), clock 28, endpoint 298644554 + 387420489 z. -/
def route1177 : Chain :=
  ⟨⟨1862320402, 2415919104⟩, 28, [], 28⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862320402 2415919104 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 202094 (mod 262144): B = 1862504722 (mod 2415919104), clock 28, endpoint 99558038 + 129140163 z. -/
def route1178 : Chain :=
  ⟨⟨1862504722, 2415919104⟩, 28, [], 28⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862504722 2415919104 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 202487 (mod 262144): B = 1866126610 (mod 2415919104), clock 28, endpoint 299254925 + 387420489 z. -/
def route1179 : Chain :=
  ⟨⟨1866126610, 2415919104⟩, 28, [], 28⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1866126610 2415919104 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 202618 (mod 262144): B = 1867333906 (mod 2415919104), clock 28, endpoint 99816176 + 129140163 z. -/
def route1180 : Chain :=
  ⟨⟨1867333906, 2415919104⟩, 28, [], 28⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1867333906 2415919104 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 202654 (mod 262144): B = 1867665682 (mod 2415919104), clock 28, endpoint 299501732 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨1867665682, 2415919104⟩, 28, [], 28⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1867665682 2415919104 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 202676 (mod 262144): B = 1867868434 (mod 2415919104), clock 28, endpoint 898602734 + 1162261467 z. -/
def route1182 : Chain :=
  ⟨⟨1867868434, 2415919104⟩, 28, [], 28⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1867868434 2415919104 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 202727 (mod 262144): B = 1868338450 (mod 2415919104), clock 28, endpoint 33289958 + 43046721 z. -/
def route1183 : Chain :=
  ⟨⟨1868338450, 2415919104⟩, 28, [], 28⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1868338450 2415919104 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 202825 (mod 262144): B = 1869241618 (mod 2415919104), clock 28, endpoint 299754452 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨1869241618, 2415919104⟩, 28, [], 28⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869241618 2415919104 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 202853 (mod 262144): B = 1869499666 (mod 2415919104), clock 28, endpoint 33310649 + 43046721 z. -/
def route1185 : Chain :=
  ⟨⟨1869499666, 2415919104⟩, 28, [], 28⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1869499666 2415919104 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 203179 (mod 262144): B = 1872504082 (mod 2415919104), clock 28, endpoint 33364181 + 43046721 z. -/
def route1186 : Chain :=
  ⟨⟨1872504082, 2415919104⟩, 28, [], 28⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1872504082 2415919104 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 203482 (mod 262144): B = 1875296530 (mod 2415919104), clock 28, endpoint 300725426 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨1875296530, 2415919104⟩, 28, [], 28⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1875296530 2415919104 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 203501 (mod 262144): B = 1875471634 (mod 2415919104), clock 28, endpoint 2706781556 + 3486784401 z. -/
def route1188 : Chain :=
  ⟨⟨1875471634, 2415919104⟩, 28, [], 28⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1875471634 2415919104 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 203552 (mod 262144): B = 1875941650 (mod 2415919104), clock 28, endpoint 300828878 + 387420489 z. -/
def route1189 : Chain :=
  ⟨⟨1875941650, 2415919104⟩, 28, [], 28⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1875941650 2415919104 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 203733 (mod 262144): B = 1877609746 (mod 2415919104), clock 28, endpoint 301096379 + 387420489 z. -/
def route1190 : Chain :=
  ⟨⟨1877609746, 2415919104⟩, 28, [], 28⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1877609746 2415919104 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 204067 (mod 262144): B = 1880687890 (mod 2415919104), clock 28, endpoint 301589993 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨1880687890, 2415919104⟩, 28, [], 28⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880687890 2415919104 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 204069 (mod 262144): B = 1880706322 (mod 2415919104), clock 28, endpoint 904778849 + 1162261467 z. -/
def route1192 : Chain :=
  ⟨⟨1880706322, 2415919104⟩, 28, [], 28⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880706322 2415919104 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 204073 (mod 262144): B = 1880743186 (mod 2415919104), clock 28, endpoint 100532954 + 129140163 z. -/
def route1193 : Chain :=
  ⟨⟨1880743186, 2415919104⟩, 28, [], 28⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880743186 2415919104 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 204122 (mod 262144): B = 1881194770 (mod 2415919104), clock 28, endpoint 905013830 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨1881194770, 2415919104⟩, 28, [], 28⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881194770 2415919104 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 204425 (mod 262144): B = 1883987218 (mod 2415919104), clock 28, endpoint 33568787 + 43046721 z. -/
def route1195 : Chain :=
  ⟨⟨1883987218, 2415919104⟩, 28, [], 28⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883987218 2415919104 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 204478 (mod 262144): B = 1884475666 (mod 2415919104), clock 28, endpoint 33577490 + 43046721 z. -/
def route1196 : Chain :=
  ⟨⟨1884475666, 2415919104⟩, 28, [], 28⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884475666 2415919104 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 204500 (mod 262144): B = 1884678418 (mod 2415919104), clock 28, endpoint 302229920 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨1884678418, 2415919104⟩, 28, [], 28⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1884678418 2415919104 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 204654 (mod 262144): B = 1886097682 (mod 2415919104), clock 28, endpoint 100819172 + 129140163 z. -/
def route1198 : Chain :=
  ⟨⟨1886097682, 2415919104⟩, 28, [], 28⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886097682 2415919104 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 204857 (mod 262144): B = 1887968530 (mod 2415919104), clock 28, endpoint 2724817745 + 3486784401 z. -/
def route1199 : Chain :=
  ⟨⟨1887968530, 2415919104⟩, 28, [], 28⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887968530 2415919104 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 205370 (mod 262144): B = 1892696338 (mod 2415919104), clock 28, endpoint 303515687 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨1892696338, 2415919104⟩, 28, [], 28⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892696338 2415919104 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 205404 (mod 262144): B = 1893009682 (mod 2415919104), clock 28, endpoint 303565934 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨1893009682, 2415919104⟩, 28, [], 28⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1893009682 2415919104 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 205520 (mod 262144): B = 1894078738 (mod 2415919104), clock 28, endpoint 101245790 + 129140163 z. -/
def route1202 : Chain :=
  ⟨⟨1894078738, 2415919104⟩, 28, [], 28⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894078738 2415919104 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 205675 (mod 262144): B = 1895507218 (mod 2415919104), clock 28, endpoint 33774050 + 43046721 z. -/
def route1203 : Chain :=
  ⟨⟨1895507218, 2415919104⟩, 28, [], 28⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895507218 2415919104 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 205781 (mod 262144): B = 1896484114 (mod 2415919104), clock 28, endpoint 33791456 + 43046721 z. -/
def route1204 : Chain :=
  ⟨⟨1896484114, 2415919104⟩, 28, [], 28⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896484114 2415919104 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 205970 (mod 262144): B = 1898225938 (mod 2415919104), clock 28, endpoint 304402421 + 387420489 z. -/
def route1205 : Chain :=
  ⟨⟨1898225938, 2415919104⟩, 28, [], 28⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898225938 2415919104 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 206097 (mod 262144): B = 1899396370 (mod 2415919104), clock 28, endpoint 304590113 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨1899396370, 2415919104⟩, 28, [], 28⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899396370 2415919104 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 206445 (mod 262144): B = 1902603538 (mod 2415919104), clock 28, endpoint 305104421 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨1902603538, 2415919104⟩, 28, [], 28⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902603538 2415919104 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 206622 (mod 262144): B = 1904234770 (mod 2415919104), clock 28, endpoint 101788670 + 129140163 z. -/
def route1208 : Chain :=
  ⟨⟨1904234770, 2415919104⟩, 28, [], 28⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1904234770 2415919104 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 206669 (mod 262144): B = 1904667922 (mod 2415919104), clock 28, endpoint 305435468 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨1904667922, 2415919104⟩, 28, [], 28⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1904667922 2415919104 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 207245 (mod 262144): B = 1909976338 (mod 2415919104), clock 28, endpoint 102095579 + 129140163 z. -/
def route1210 : Chain :=
  ⟨⟨1909976338, 2415919104⟩, 28, [], 28⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1909976338 2415919104 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 207418 (mod 262144): B = 1911570706 (mod 2415919104), clock 28, endpoint 34060268 + 43046721 z. -/
def route1211 : Chain :=
  ⟨⟨1911570706, 2415919104⟩, 28, [], 28⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1911570706 2415919104 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 207465 (mod 262144): B = 1912003858 (mod 2415919104), clock 28, endpoint 102203957 + 129140163 z. -/
def route1212 : Chain :=
  ⟨⟨1912003858, 2415919104⟩, 28, [], 28⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1912003858 2415919104 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 207552 (mod 262144): B = 1912805650 (mod 2415919104), clock 28, endpoint 920221337 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨1912805650, 2415919104⟩, 28, [], 28⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1912805650 2415919104 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 207801 (mod 262144): B = 1915100434 (mod 2415919104), clock 28, endpoint 307108442 + 387420489 z. -/
def route1214 : Chain :=
  ⟨⟨1915100434, 2415919104⟩, 28, [], 28⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915100434 2415919104 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 208133 (mod 262144): B = 1918160146 (mod 2415919104), clock 28, endpoint 307599101 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨1918160146, 2415919104⟩, 28, [], 28⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1918160146 2415919104 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 208206 (mod 262144): B = 1918832914 (mod 2415919104), clock 28, endpoint 307706987 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨1918832914, 2415919104⟩, 28, [], 28⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1918832914 2415919104 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 208493 (mod 262144): B = 1921477906 (mod 2415919104), clock 28, endpoint 34236794 + 43046721 z. -/
def route1217 : Chain :=
  ⟨⟨1921477906, 2415919104⟩, 28, [], 28⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921477906 2415919104 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 208577 (mod 262144): B = 1922252050 (mod 2415919104), clock 28, endpoint 308255285 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨1922252050, 2415919104⟩, 28, [], 28⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1922252050 2415919104 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 208669 (mod 262144): B = 1923099922 (mod 2415919104), clock 28, endpoint 102797084 + 129140163 z. -/
def route1219 : Chain :=
  ⟨⟨1923099922, 2415919104⟩, 28, [], 28⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1923099922 2415919104 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 209053 (mod 262144): B = 1926638866 (mod 2415919104), clock 28, endpoint 102986255 + 129140163 z. -/
def route1220 : Chain :=
  ⟨⟨1926638866, 2415919104⟩, 28, [], 28⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1926638866 2415919104 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 209121 (mod 262144): B = 1927265554 (mod 2415919104), clock 28, endpoint 103019753 + 129140163 z. -/
def route1221 : Chain :=
  ⟨⟨1927265554, 2415919104⟩, 28, [], 28⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1927265554 2415919104 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 209438 (mod 262144): B = 1930187026 (mod 2415919104), clock 28, endpoint 2785749752 + 3486784401 z. -/
def route1222 : Chain :=
  ⟨⟨1930187026, 2415919104⟩, 28, [], 28⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1930187026 2415919104 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 209664 (mod 262144): B = 1932269842 (mod 2415919104), clock 28, endpoint 929585261 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨1932269842, 2415919104⟩, 28, [], 28⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932269842 2415919104 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 209666 (mod 262144): B = 1932288274 (mod 2415919104), clock 28, endpoint 309864710 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨1932288274, 2415919104⟩, 28, [], 28⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932288274 2415919104 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 209801 (mod 262144): B = 1933532434 (mod 2415919104), clock 28, endpoint 103354742 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨1933532434, 2415919104⟩, 28, [], 28⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933532434 2415919104 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 209963 (mod 262144): B = 1935025426 (mod 2415919104), clock 28, endpoint 34478183 + 43046721 z. -/
def route1226 : Chain :=
  ⟨⟨1935025426, 2415919104⟩, 28, [], 28⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935025426 2415919104 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 210118 (mod 262144): B = 1936453906 (mod 2415919104), clock 28, endpoint 310532717 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨1936453906, 2415919104⟩, 28, [], 28⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1936453906 2415919104 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 210136 (mod 262144): B = 1936619794 (mod 2415919104), clock 28, endpoint 310559318 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨1936619794, 2415919104⟩, 28, [], 28⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1936619794 2415919104 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 210191 (mod 262144): B = 1937126674 (mod 2415919104), clock 28, endpoint 34515623 + 43046721 z. -/
def route1229 : Chain :=
  ⟨⟨1937126674, 2415919104⟩, 28, [], 28⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937126674 2415919104 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 210404 (mod 262144): B = 1939089682 (mod 2415919104), clock 28, endpoint 310955393 + 387420489 z. -/
def route1230 : Chain :=
  ⟨⟨1939089682, 2415919104⟩, 28, [], 28⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939089682 2415919104 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 210533 (mod 262144): B = 1940278546 (mod 2415919104), clock 28, endpoint 34571783 + 43046721 z. -/
def route1231 : Chain :=
  ⟨⟨1940278546, 2415919104⟩, 28, [], 28⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1940278546 2415919104 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 211016 (mod 262144): B = 1944729874 (mod 2415919104), clock 28, endpoint 311859863 + 387420489 z. -/
def route1232 : Chain :=
  ⟨⟨1944729874, 2415919104⟩, 28, [], 28⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944729874 2415919104 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 211085 (mod 262144): B = 1945365778 (mod 2415919104), clock 28, endpoint 103987280 + 129140163 z. -/
def route1233 : Chain :=
  ⟨⟨1945365778, 2415919104⟩, 28, [], 28⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945365778 2415919104 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 211552 (mod 262144): B = 1949669650 (mod 2415919104), clock 28, endpoint 104217338 + 129140163 z. -/
def route1234 : Chain :=
  ⟨⟨1949669650, 2415919104⟩, 28, [], 28⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949669650 2415919104 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 211666 (mod 262144): B = 1950720274 (mod 2415919104), clock 28, endpoint 104273498 + 129140163 z. -/
def route1235 : Chain :=
  ⟨⟨1950720274, 2415919104⟩, 28, [], 28⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1950720274 2415919104 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 212113 (mod 262144): B = 1954839826 (mod 2415919104), clock 28, endpoint 34831235 + 43046721 z. -/
def route1236 : Chain :=
  ⟨⟨1954839826, 2415919104⟩, 28, [], 28⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954839826 2415919104 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 212382 (mod 262144): B = 1957318930 (mod 2415919104), clock 28, endpoint 313878665 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨1957318930, 2415919104⟩, 28, [], 28⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957318930 2415919104 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 212416 (mod 262144): B = 1957632274 (mod 2415919104), clock 28, endpoint 313928912 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨1957632274, 2415919104⟩, 28, [], 28⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957632274 2415919104 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 212473 (mod 262144): B = 1958157586 (mod 2415919104), clock 28, endpoint 314013152 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨1958157586, 2415919104⟩, 28, [], 28⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958157586 2415919104 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 212505 (mod 262144): B = 1958452498 (mod 2415919104), clock 28, endpoint 314060444 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨1958452498, 2415919104⟩, 28, [], 28⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958452498 2415919104 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 212553 (mod 262144): B = 1958894866 (mod 2415919104), clock 28, endpoint 314131385 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨1958894866, 2415919104⟩, 28, [], 28⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958894866 2415919104 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 212606 (mod 262144): B = 1959383314 (mod 2415919104), clock 28, endpoint 314209712 + 387420489 z. -/
def route1242 : Chain :=
  ⟨⟨1959383314, 2415919104⟩, 28, [], 28⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959383314 2415919104 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 212628 (mod 262144): B = 1959586066 (mod 2415919104), clock 28, endpoint 942726674 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨1959586066, 2415919104⟩, 28, [], 28⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959586066 2415919104 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 212741 (mod 262144): B = 1960627474 (mod 2415919104), clock 28, endpoint 104803076 + 129140163 z. -/
def route1244 : Chain :=
  ⟨⟨1960627474, 2415919104⟩, 28, [], 28⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960627474 2415919104 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 212906 (mod 262144): B = 1962148114 (mod 2415919104), clock 28, endpoint 314653079 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨1962148114, 2415919104⟩, 28, [], 28⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962148114 2415919104 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 213029 (mod 262144): B = 1963281682 (mod 2415919104), clock 28, endpoint 34981652 + 43046721 z. -/
def route1246 : Chain :=
  ⟨⟨1963281682, 2415919104⟩, 28, [], 28⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1963281682 2415919104 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 213182 (mod 262144): B = 1964691730 (mod 2415919104), clock 28, endpoint 105020327 + 129140163 z. -/
def route1247 : Chain :=
  ⟨⟨1964691730, 2415919104⟩, 28, [], 28⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1964691730 2415919104 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 213402 (mod 262144): B = 1966719250 (mod 2415919104), clock 28, endpoint 105128705 + 129140163 z. -/
def route1248 : Chain :=
  ⟨⟨1966719250, 2415919104⟩, 28, [], 28⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966719250 2415919104 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 213531 (mod 262144): B = 1967908114 (mod 2415919104), clock 28, endpoint 105192254 + 129140163 z. -/
def route1249 : Chain :=
  ⟨⟨1967908114, 2415919104⟩, 28, [], 28⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967908114 2415919104 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 214363 (mod 262144): B = 1975575826 (mod 2415919104), clock 28, endpoint 105602123 + 129140163 z. -/
def route1250 : Chain :=
  ⟨⟨1975575826, 2415919104⟩, 28, [], 28⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975575826 2415919104 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 214430 (mod 262144): B = 1976193298 (mod 2415919104), clock 28, endpoint 35211710 + 43046721 z. -/
def route1251 : Chain :=
  ⟨⟨1976193298, 2415919104⟩, 28, [], 28⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976193298 2415919104 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 214439 (mod 262144): B = 1976276242 (mod 2415919104), clock 28, endpoint 11737730 + 14348907 z. -/
def route1252 : Chain :=
  ⟨⟨1976276242, 2415919104⟩, 28, [], 28⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976276242 2415919104 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 214484 (mod 262144): B = 1976690962 (mod 2415919104), clock 28, endpoint 316985192 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨1976690962, 2415919104⟩, 28, [], 28⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976690962 2415919104 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 214514 (mod 262144): B = 1976967442 (mod 2415919104), clock 28, endpoint 317029529 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨1976967442, 2415919104⟩, 28, [], 28⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976967442 2415919104 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 214601 (mod 262144): B = 1977769234 (mod 2415919104), clock 28, endpoint 35239790 + 43046721 z. -/
def route1255 : Chain :=
  ⟨⟨1977769234, 2415919104⟩, 28, [], 28⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1977769234 2415919104 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 214630 (mod 262144): B = 1978036498 (mod 2415919104), clock 28, endpoint 105733655 + 129140163 z. -/
def route1256 : Chain :=
  ⟨⟨1978036498, 2415919104⟩, 28, [], 28⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978036498 2415919104 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 214837 (mod 262144): B = 1979944210 (mod 2415919104), clock 28, endpoint 35278544 + 43046721 z. -/
def route1257 : Chain :=
  ⟨⟨1979944210, 2415919104⟩, 28, [], 28⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979944210 2415919104 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 214929 (mod 262144): B = 1980792082 (mod 2415919104), clock 28, endpoint 105880952 + 129140163 z. -/
def route1258 : Chain :=
  ⟨⟨1980792082, 2415919104⟩, 28, [], 28⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980792082 2415919104 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 214963 (mod 262144): B = 1981105426 (mod 2415919104), clock 28, endpoint 105897701 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨1981105426, 2415919104⟩, 28, [], 28⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1981105426 2415919104 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 215624 (mod 262144): B = 1987197202 (mod 2415919104), clock 28, endpoint 106223330 + 129140163 z. -/
def route1260 : Chain :=
  ⟨⟨1987197202, 2415919104⟩, 28, [], 28⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1987197202 2415919104 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 215741 (mod 262144): B = 1988275474 (mod 2415919104), clock 28, endpoint 35426990 + 43046721 z. -/
def route1261 : Chain :=
  ⟨⟨1988275474, 2415919104⟩, 28, [], 28⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1988275474 2415919104 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 215776 (mod 262144): B = 1988598034 (mod 2415919104), clock 28, endpoint 106298210 + 129140163 z. -/
def route1262 : Chain :=
  ⟨⟨1988598034, 2415919104⟩, 28, [], 28⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1988598034 2415919104 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 215847 (mod 262144): B = 1989252370 (mod 2415919104), clock 28, endpoint 35444396 + 43046721 z. -/
def route1263 : Chain :=
  ⟨⟨1989252370, 2415919104⟩, 28, [], 28⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989252370 2415919104 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 216019 (mod 262144): B = 1990837522 (mod 2415919104), clock 28, endpoint 106417919 + 129140163 z. -/
def route1264 : Chain :=
  ⟨⟨1990837522, 2415919104⟩, 28, [], 28⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990837522 2415919104 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 216057 (mod 262144): B = 1991187730 (mod 2415919104), clock 28, endpoint 106436639 + 129140163 z. -/
def route1265 : Chain :=
  ⟨⟨1991187730, 2415919104⟩, 28, [], 28⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991187730 2415919104 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 216299 (mod 262144): B = 1993418002 (mod 2415919104), clock 28, endpoint 35518619 + 43046721 z. -/
def route1266 : Chain :=
  ⟨⟨1993418002, 2415919104⟩, 28, [], 28⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993418002 2415919104 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 216333 (mod 262144): B = 1993731346 (mod 2415919104), clock 28, endpoint 11841401 + 14348907 z. -/
def route1267 : Chain :=
  ⟨⟨1993731346, 2415919104⟩, 28, [], 28⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1993731346 2415919104 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 216864 (mod 262144): B = 1998625042 (mod 2415919104), clock 28, endpoint 320502575 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨1998625042, 2415919104⟩, 28, [], 28⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1998625042 2415919104 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 216972 (mod 262144): B = 1999620370 (mod 2415919104), clock 28, endpoint 320662187 + 387420489 z. -/
def route1269 : Chain :=
  ⟨⟨1999620370, 2415919104⟩, 28, [], 28⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999620370 2415919104 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 217022 (mod 262144): B = 2000081170 (mod 2415919104), clock 28, endpoint 106912028 + 129140163 z. -/
def route1270 : Chain :=
  ⟨⟨2000081170, 2415919104⟩, 28, [], 28⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000081170 2415919104 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 217130 (mod 262144): B = 2001076498 (mod 2415919104), clock 28, endpoint 320895695 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨2001076498, 2415919104⟩, 28, [], 28⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001076498 2415919104 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 217449 (mod 262144): B = 2004016402 (mod 2415919104), clock 28, endpoint 321367142 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨2004016402, 2415919104⟩, 28, [], 28⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004016402 2415919104 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 217506 (mod 262144): B = 2004541714 (mod 2415919104), clock 28, endpoint 321451382 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨2004541714, 2415919104⟩, 28, [], 28⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004541714 2415919104 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 218031 (mod 262144): B = 2009380114 (mod 2415919104), clock 28, endpoint 11934344 + 14348907 z. -/
def route1274 : Chain :=
  ⟨⟨2009380114, 2415919104⟩, 28, [], 28⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2009380114 2415919104 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 218201 (mod 262144): B = 2010946834 (mod 2415919104), clock 28, endpoint 2902306646 + 3486784401 z. -/
def route1275 : Chain :=
  ⟨⟨2010946834, 2415919104⟩, 28, [], 28⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010946834 2415919104 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 218287 (mod 262144): B = 2011739410 (mod 2415919104), clock 28, endpoint 11948357 + 14348907 z. -/
def route1276 : Chain :=
  ⟨⟨2011739410, 2415919104⟩, 28, [], 28⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011739410 2415919104 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 218901 (mod 262144): B = 2017398034 (mod 2415919104), clock 28, endpoint 35945894 + 43046721 z. -/
def route1277 : Chain :=
  ⟨⟨2017398034, 2415919104⟩, 28, [], 28⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017398034 2415919104 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 219130 (mod 262144): B = 2019508498 (mod 2415919104), clock 28, endpoint 107950493 + 129140163 z. -/
def route1278 : Chain :=
  ⟨⟨2019508498, 2415919104⟩, 28, [], 28⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019508498 2415919104 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 219322 (mod 262144): B = 2021277970 (mod 2415919104), clock 28, endpoint 324135233 + 387420489 z. -/
def route1279 : Chain :=
  ⟨⟨2021277970, 2415919104⟩, 28, [], 28⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021277970 2415919104 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 219333 (mod 262144): B = 2021379346 (mod 2415919104), clock 28, endpoint 2917363412 + 3486784401 z. -/
def route1280 : Chain :=
  ⟨⟨2021379346, 2415919104⟩, 28, [], 28⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021379346 2415919104 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 219561 (mod 262144): B = 2023480594 (mod 2415919104), clock 28, endpoint 324488450 + 387420489 z. -/
def route1281 : Chain :=
  ⟨⟨2023480594, 2415919104⟩, 28, [], 28⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2023480594 2415919104 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 220194 (mod 262144): B = 2029314322 (mod 2415919104), clock 28, endpoint 108474653 + 129140163 z. -/
def route1282 : Chain :=
  ⟨⟨2029314322, 2415919104⟩, 28, [], 28⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029314322 2415919104 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 220205 (mod 262144): B = 2029415698 (mod 2415919104), clock 28, endpoint 108480071 + 129140163 z. -/
def route1283 : Chain :=
  ⟨⟨2029415698, 2415919104⟩, 28, [], 28⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029415698 2415919104 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 220585 (mod 262144): B = 2032917778 (mod 2415919104), clock 28, endpoint 108667271 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨2032917778, 2415919104⟩, 28, [], 28⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2032917778 2415919104 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 220898 (mod 262144): B = 2035802386 (mod 2415919104), clock 28, endpoint 326464391 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨2035802386, 2415919104⟩, 28, [], 28⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035802386 2415919104 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 221033 (mod 262144): B = 2037046546 (mod 2415919104), clock 28, endpoint 108887969 + 129140163 z. -/
def route1286 : Chain :=
  ⟨⟨2037046546, 2415919104⟩, 28, [], 28⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2037046546 2415919104 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 221060 (mod 262144): B = 2037295378 (mod 2415919104), clock 28, endpoint 326703809 + 387420489 z. -/
def route1287 : Chain :=
  ⟨⟨2037295378, 2415919104⟩, 28, [], 28⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2037295378 2415919104 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 221161 (mod 262144): B = 2038226194 (mod 2415919104), clock 28, endpoint 36317009 + 43046721 z. -/
def route1288 : Chain :=
  ⟨⟨2038226194, 2415919104⟩, 28, [], 28⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038226194 2415919104 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 221271 (mod 262144): B = 2039239954 (mod 2415919104), clock 28, endpoint 36335072 + 43046721 z. -/
def route1289 : Chain :=
  ⟨⟨2039239954, 2415919104⟩, 28, [], 28⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2039239954 2415919104 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 221445 (mod 262144): B = 2040843538 (mod 2415919104), clock 28, endpoint 327272798 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨2040843538, 2415919104⟩, 28, [], 28⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040843538 2415919104 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 221837 (mod 262144): B = 2044456210 (mod 2415919104), clock 28, endpoint 36428015 + 43046721 z. -/
def route1291 : Chain :=
  ⟨⟨2044456210, 2415919104⟩, 28, [], 28⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044456210 2415919104 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 221978 (mod 262144): B = 2045755666 (mod 2415919104), clock 28, endpoint 328060514 + 387420489 z. -/
def route1292 : Chain :=
  ⟨⟨2045755666, 2415919104⟩, 28, [], 28⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2045755666 2415919104 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 221992 (mod 262144): B = 2045884690 (mod 2415919104), clock 28, endpoint 328081205 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨2045884690, 2415919104⟩, 28, [], 28⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2045884690 2415919104 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 222270 (mod 262144): B = 2048446738 (mod 2415919104), clock 28, endpoint 12166373 + 14348907 z. -/
def route1294 : Chain :=
  ⟨⟨2048446738, 2415919104⟩, 28, [], 28⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048446738 2415919104 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 222277 (mod 262144): B = 2048511250 (mod 2415919104), clock 28, endpoint 328502405 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨2048511250, 2415919104⟩, 28, [], 28⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048511250 2415919104 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 222289 (mod 262144): B = 2048621842 (mod 2415919104), clock 28, endpoint 36502238 + 43046721 z. -/
def route1296 : Chain :=
  ⟨⟨2048621842, 2415919104⟩, 28, [], 28⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048621842 2415919104 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 222507 (mod 262144): B = 2050630930 (mod 2415919104), clock 28, endpoint 109614107 + 129140163 z. -/
def route1297 : Chain :=
  ⟨⟨2050630930, 2415919104⟩, 28, [], 28⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050630930 2415919104 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 222973 (mod 262144): B = 2054925586 (mod 2415919104), clock 28, endpoint 36614558 + 43046721 z. -/
def route1298 : Chain :=
  ⟨⟨2054925586, 2415919104⟩, 28, [], 28⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054925586 2415919104 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 223046 (mod 262144): B = 2055598354 (mod 2415919104), clock 28, endpoint 988916708 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨2055598354, 2415919104⟩, 28, [], 28⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055598354 2415919104 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 223386 (mod 262144): B = 2058731794 (mod 2415919104), clock 28, endpoint 330141386 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨2058731794, 2415919104⟩, 28, [], 28⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058731794 2415919104 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 223483 (mod 262144): B = 2059625746 (mod 2415919104), clock 28, endpoint 110094914 + 129140163 z. -/
def route1301 : Chain :=
  ⟨⟨2059625746, 2415919104⟩, 28, [], 28⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2059625746 2415919104 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 223597 (mod 262144): B = 2060676370 (mod 2415919104), clock 28, endpoint 110151074 + 129140163 z. -/
def route1302 : Chain :=
  ⟨⟨2060676370, 2415919104⟩, 28, [], 28⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2060676370 2415919104 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 223624 (mod 262144): B = 2060925202 (mod 2415919104), clock 28, endpoint 330493124 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨2060925202, 2415919104⟩, 28, [], 28⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2060925202 2415919104 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 223919 (mod 262144): B = 2063643922 (mod 2415919104), clock 28, endpoint 12256634 + 14348907 z. -/
def route1304 : Chain :=
  ⟨⟨2063643922, 2415919104⟩, 28, [], 28⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063643922 2415919104 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 224026 (mod 262144): B = 2064630034 (mod 2415919104), clock 28, endpoint 993261710 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨2064630034, 2415919104⟩, 28, [], 28⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064630034 2415919104 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 224328 (mod 262144): B = 2067413266 (mod 2415919104), clock 28, endpoint 331533560 + 387420489 z. -/
def route1306 : Chain :=
  ⟨⟨2067413266, 2415919104⟩, 28, [], 28⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2067413266 2415919104 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 224415 (mod 262144): B = 2068215058 (mod 2415919104), clock 28, endpoint 110554046 + 129140163 z. -/
def route1307 : Chain :=
  ⟨⟨2068215058, 2415919104⟩, 28, [], 28⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2068215058 2415919104 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 224466 (mod 262144): B = 2068685074 (mod 2415919104), clock 28, endpoint 331737509 + 387420489 z. -/
def route1308 : Chain :=
  ⟨⟨2068685074, 2415919104⟩, 28, [], 28⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2068685074 2415919104 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 224531 (mod 262144): B = 2069284114 (mod 2415919104), clock 28, endpoint 331833572 + 387420489 z. -/
def route1309 : Chain :=
  ⟨⟨2069284114, 2415919104⟩, 28, [], 28⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069284114 2415919104 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 224913 (mod 262144): B = 2072804626 (mod 2415919104), clock 28, endpoint 332398127 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨2072804626, 2415919104⟩, 28, [], 28⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072804626 2415919104 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 225109 (mod 262144): B = 2074610962 (mod 2415919104), clock 28, endpoint 110895932 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨2074610962, 2415919104⟩, 28, [], 28⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074610962 2415919104 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 225498 (mod 262144): B = 2078195986 (mod 2415919104), clock 28, endpoint 333262694 + 387420489 z. -/
def route1312 : Chain :=
  ⟨⟨2078195986, 2415919104⟩, 28, [], 28⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078195986 2415919104 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 225679 (mod 262144): B = 2079864082 (mod 2415919104), clock 28, endpoint 111176732 + 129140163 z. -/
def route1313 : Chain :=
  ⟨⟨2079864082, 2415919104⟩, 28, [], 28⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2079864082 2415919104 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 225817 (mod 262144): B = 2081135890 (mod 2415919104), clock 28, endpoint 333734141 + 387420489 z. -/
def route1314 : Chain :=
  ⟨⟨2081135890, 2415919104⟩, 28, [], 28⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081135890 2415919104 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 225874 (mod 262144): B = 2081661202 (mod 2415919104), clock 28, endpoint 333818381 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨2081661202, 2415919104⟩, 28, [], 28⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081661202 2415919104 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 226036 (mod 262144): B = 2083154194 (mod 2415919104), clock 28, endpoint 334057799 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨2083154194, 2415919104⟩, 28, [], 28⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083154194 2415919104 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 226142 (mod 262144): B = 2084131090 (mod 2415919104), clock 28, endpoint 111404819 + 129140163 z. -/
def route1317 : Chain :=
  ⟨⟨2084131090, 2415919104⟩, 28, [], 28⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084131090 2415919104 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 226465 (mod 262144): B = 2087107858 (mod 2415919104), clock 28, endpoint 111563939 + 129140163 z. -/
def route1318 : Chain :=
  ⟨⟨2087107858, 2415919104⟩, 28, [], 28⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087107858 2415919104 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 226514 (mod 262144): B = 2087559442 (mod 2415919104), clock 28, endpoint 1004292695 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨2087559442, 2415919104⟩, 28, [], 28⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087559442 2415919104 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 226537 (mod 262144): B = 2087771410 (mod 2415919104), clock 28, endpoint 111599408 + 129140163 z. -/
def route1320 : Chain :=
  ⟨⟨2087771410, 2415919104⟩, 28, [], 28⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2087771410 2415919104 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 226631 (mod 262144): B = 2088637714 (mod 2415919104), clock 28, endpoint 12405080 + 14348907 z. -/
def route1321 : Chain :=
  ⟨⟨2088637714, 2415919104⟩, 28, [], 28⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2088637714 2415919104 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 226970 (mod 262144): B = 2091761938 (mod 2415919104), clock 28, endpoint 111812717 + 129140163 z. -/
def route1322 : Chain :=
  ⟨⟨2091761938, 2415919104⟩, 28, [], 28⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091761938 2415919104 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 227041 (mod 262144): B = 2092416274 (mod 2415919104), clock 28, endpoint 37282565 + 43046721 z. -/
def route1323 : Chain :=
  ⟨⟨2092416274, 2415919104⟩, 28, [], 28⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092416274 2415919104 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 227042 (mod 262144): B = 2092425490 (mod 2415919104), clock 28, endpoint 1006633676 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨2092425490, 2415919104⟩, 28, [], 28⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092425490 2415919104 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 227127 (mod 262144): B = 2093208850 (mod 2415919104), clock 28, endpoint 111890060 + 129140163 z. -/
def route1325 : Chain :=
  ⟨⟨2093208850, 2415919104⟩, 28, [], 28⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2093208850 2415919104 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 227130 (mod 262144): B = 2093236498 (mod 2415919104), clock 28, endpoint 335674613 + 387420489 z. -/
def route1326 : Chain :=
  ⟨⟨2093236498, 2415919104⟩, 28, [], 28⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2093236498 2415919104 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 227344 (mod 262144): B = 2095208722 (mod 2415919104), clock 28, endpoint 335990882 + 387420489 z. -/
def route1327 : Chain :=
  ⟨⟨2095208722, 2415919104⟩, 28, [], 28⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2095208722 2415919104 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 227456 (mod 262144): B = 2096240914 (mod 2415919104), clock 28, endpoint 1008469217 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨2096240914, 2415919104⟩, 28, [], 28⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096240914 2415919104 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 227493 (mod 262144): B = 2096581906 (mod 2415919104), clock 28, endpoint 37356788 + 43046721 z. -/
def route1329 : Chain :=
  ⟨⟨2096581906, 2415919104⟩, 28, [], 28⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096581906 2415919104 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 227615 (mod 262144): B = 2097706258 (mod 2415919104), clock 28, endpoint 37376822 + 43046721 z. -/
def route1330 : Chain :=
  ⟨⟨2097706258, 2415919104⟩, 28, [], 28⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2097706258 2415919104 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 227650 (mod 262144): B = 2098028818 (mod 2415919104), clock 28, endpoint 112147706 + 129140163 z. -/
def route1331 : Chain :=
  ⟨⟨2098028818, 2415919104⟩, 28, [], 28⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2098028818 2415919104 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 227774 (mod 262144): B = 2099171602 (mod 2415919104), clock 28, endpoint 37402931 + 43046721 z. -/
def route1332 : Chain :=
  ⟨⟨2099171602, 2415919104⟩, 28, [], 28⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099171602 2415919104 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 227796 (mod 262144): B = 2099374354 (mod 2415919104), clock 28, endpoint 336658889 + 387420489 z. -/
def route1333 : Chain :=
  ⟨⟨2099374354, 2415919104⟩, 28, [], 28⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099374354 2415919104 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 227817 (mod 262144): B = 2099567890 (mod 2415919104), clock 28, endpoint 1010069777 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨2099567890, 2415919104⟩, 28, [], 28⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099567890 2415919104 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 227831 (mod 262144): B = 2099696914 (mod 2415919104), clock 28, endpoint 37412291 + 43046721 z. -/
def route1335 : Chain :=
  ⟨⟨2099696914, 2415919104⟩, 28, [], 28⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099696914 2415919104 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 227908 (mod 262144): B = 2100406546 (mod 2415919104), clock 28, endpoint 1010473238 + 1162261467 z. -/
def route1336 : Chain :=
  ⟨⟨2100406546, 2415919104⟩, 28, [], 28⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100406546 2415919104 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 228098 (mod 262144): B = 2102157586 (mod 2415919104), clock 28, endpoint 1011315638 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨2102157586, 2415919104⟩, 28, [], 28⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2102157586 2415919104 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 228535 (mod 262144): B = 2106184978 (mod 2415919104), clock 28, endpoint 112583684 + 129140163 z. -/
def route1338 : Chain :=
  ⟨⟨2106184978, 2415919104⟩, 28, [], 28⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2106184978 2415919104 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 228968 (mod 262144): B = 2110175506 (mod 2415919104), clock 28, endpoint 112796993 + 129140163 z. -/
def route1339 : Chain :=
  ⟨⟨2110175506, 2415919104⟩, 28, [], 28⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110175506 2415919104 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 229004 (mod 262144): B = 2110507282 (mod 2415919104), clock 28, endpoint 338444183 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨2110507282, 2415919104⟩, 28, [], 28⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110507282 2415919104 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 229025 (mod 262144): B = 2110700818 (mod 2415919104), clock 28, endpoint 112825073 + 129140163 z. -/
def route1341 : Chain :=
  ⟨⟨2110700818, 2415919104⟩, 28, [], 28⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110700818 2415919104 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 229405 (mod 262144): B = 2114202898 (mod 2415919104), clock 28, endpoint 113012273 + 129140163 z. -/
def route1342 : Chain :=
  ⟨⟨2114202898, 2415919104⟩, 28, [], 28⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2114202898 2415919104 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 229534 (mod 262144): B = 2115391762 (mod 2415919104), clock 28, endpoint 113075822 + 129140163 z. -/
def route1343 : Chain :=
  ⟨⟨2115391762, 2415919104⟩, 28, [], 28⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2115391762 2415919104 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 229857 (mod 262144): B = 2118368530 (mod 2415919104), clock 28, endpoint 113234942 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨2118368530, 2415919104⟩, 28, [], 28⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118368530 2415919104 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 229891 (mod 262144): B = 2118681874 (mod 2415919104), clock 28, endpoint 113251691 + 129140163 z. -/
def route1345 : Chain :=
  ⟨⟨2118681874, 2415919104⟩, 28, [], 28⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118681874 2415919104 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 230284 (mod 262144): B = 2122303762 (mod 2415919104), clock 28, endpoint 340335884 + 387420489 z. -/
def route1346 : Chain :=
  ⟨⟨2122303762, 2415919104⟩, 28, [], 28⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2122303762 2415919104 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 230850 (mod 262144): B = 2127520018 (mod 2415919104), clock 28, endpoint 341172371 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨2127520018, 2415919104⟩, 28, [], 28⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127520018 2415919104 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 230877 (mod 262144): B = 2127768850 (mod 2415919104), clock 28, endpoint 341212277 + 387420489 z. -/
def route1348 : Chain :=
  ⟨⟨2127768850, 2415919104⟩, 28, [], 28⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127768850 2415919104 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 231402 (mod 262144): B = 2132607250 (mod 2415919104), clock 28, endpoint 37998686 + 43046721 z. -/
def route1349 : Chain :=
  ⟨⟨2132607250, 2415919104⟩, 28, [], 28⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2132607250 2415919104 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 231669 (mod 262144): B = 2135067922 (mod 2415919104), clock 28, endpoint 114127589 + 129140163 z. -/
def route1350 : Chain :=
  ⟨⟨2135067922, 2415919104⟩, 28, [], 28⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135067922 2415919104 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 231720 (mod 262144): B = 2135537938 (mod 2415919104), clock 28, endpoint 342458138 + 387420489 z. -/
def route1351 : Chain :=
  ⟨⟨2135537938, 2415919104⟩, 28, [], 28⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135537938 2415919104 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 231963 (mod 262144): B = 2137777426 (mod 2415919104), clock 28, endpoint 342817265 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨2137777426, 2415919104⟩, 28, [], 28⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2137777426 2415919104 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 232058 (mod 262144): B = 2138652946 (mod 2415919104), clock 28, endpoint 342957665 + 387420489 z. -/
def route1353 : Chain :=
  ⟨⟨2138652946, 2415919104⟩, 28, [], 28⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2138652946 2415919104 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 232106 (mod 262144): B = 2139095314 (mod 2415919104), clock 28, endpoint 343028603 + 387420489 z. -/
def route1354 : Chain :=
  ⟨⟨2139095314, 2415919104⟩, 28, [], 28⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2139095314 2415919104 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 232402 (mod 262144): B = 2141823250 (mod 2415919104), clock 28, endpoint 114488687 + 129140163 z. -/
def route1355 : Chain :=
  ⟨⟨2141823250, 2415919104⟩, 28, [], 28⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141823250 2415919104 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 232577 (mod 262144): B = 2143436050 (mod 2415919104), clock 28, endpoint 343724690 + 387420489 z. -/
def route1356 : Chain :=
  ⟨⟨2143436050, 2415919104⟩, 28, [], 28⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143436050 2415919104 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 232807 (mod 262144): B = 2145555730 (mod 2415919104), clock 28, endpoint 38229401 + 43046721 z. -/
def route1357 : Chain :=
  ⟨⟨2145555730, 2415919104⟩, 28, [], 28⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2145555730 2415919104 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 232836 (mod 262144): B = 2145822994 (mod 2415919104), clock 28, endpoint 1032322391 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨2145822994, 2415919104⟩, 28, [], 28⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2145822994 2415919104 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 232884 (mod 262144): B = 2146265362 (mod 2415919104), clock 28, endpoint 1032535208 + 1162261467 z. -/
def route1359 : Chain :=
  ⟨⟨2146265362, 2415919104⟩, 28, [], 28⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2146265362 2415919104 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 232925 (mod 262144): B = 2146643218 (mod 2415919104), clock 28, endpoint 38248778 + 43046721 z. -/
def route1360 : Chain :=
  ⟨⟨2146643218, 2415919104⟩, 28, [], 28⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2146643218 2415919104 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 233019 (mod 262144): B = 2147509522 (mod 2415919104), clock 28, endpoint 344377919 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨2147509522, 2415919104⟩, 28, [], 28⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147509522 2415919104 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 233154 (mod 262144): B = 2148753682 (mod 2415919104), clock 28, endpoint 114859145 + 129140163 z. -/
def route1362 : Chain :=
  ⟨⟨2148753682, 2415919104⟩, 28, [], 28⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148753682 2415919104 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 233487 (mod 262144): B = 2151822610 (mod 2415919104), clock 28, endpoint 38341064 + 43046721 z. -/
def route1363 : Chain :=
  ⟨⟨2151822610, 2415919104⟩, 28, [], 28⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2151822610 2415919104 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 233663 (mod 262144): B = 2153444626 (mod 2415919104), clock 28, endpoint 115109894 + 129140163 z. -/
def route1364 : Chain :=
  ⟨⟨2153444626, 2415919104⟩, 28, [], 28⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153444626 2415919104 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 233768 (mod 262144): B = 2154412306 (mod 2415919104), clock 28, endpoint 38387207 + 43046721 z. -/
def route1365 : Chain :=
  ⟨⟨2154412306, 2415919104⟩, 28, [], 28⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154412306 2415919104 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 234229 (mod 262144): B = 2158660882 (mod 2415919104), clock 28, endpoint 115388723 + 129140163 z. -/
def route1366 : Chain :=
  ⟨⟨2158660882, 2415919104⟩, 28, [], 28⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2158660882 2415919104 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 234354 (mod 262144): B = 2159812882 (mod 2415919104), clock 28, endpoint 1039052711 + 1162261467 z. -/
def route1367 : Chain :=
  ⟨⟨2159812882, 2415919104⟩, 28, [], 28⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159812882 2415919104 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 234381 (mod 262144): B = 2160061714 (mod 2415919104), clock 28, endpoint 115463603 + 129140163 z. -/
def route1368 : Chain :=
  ⟨⟨2160061714, 2415919104⟩, 28, [], 28⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160061714 2415919104 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 234489 (mod 262144): B = 2161057042 (mod 2415919104), clock 28, endpoint 346550420 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨2161057042, 2415919104⟩, 28, [], 28⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161057042 2415919104 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 234733 (mod 262144): B = 2163305746 (mod 2415919104), clock 28, endpoint 38545670 + 43046721 z. -/
def route1370 : Chain :=
  ⟨⟨2163305746, 2415919104⟩, 28, [], 28⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163305746 2415919104 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 235061 (mod 262144): B = 2166328594 (mod 2415919104), clock 28, endpoint 115798592 + 129140163 z. -/
def route1371 : Chain :=
  ⟨⟨2166328594, 2415919104⟩, 28, [], 28⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2166328594 2415919104 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 235397 (mod 262144): B = 2169425170 (mod 2415919104), clock 28, endpoint 347892347 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨2169425170, 2415919104⟩, 28, [], 28⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2169425170 2415919104 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 235562 (mod 262144): B = 2170945810 (mod 2415919104), clock 28, endpoint 1044408593 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨2170945810, 2415919104⟩, 28, [], 28⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2170945810 2415919104 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 235567 (mod 262144): B = 2170991890 (mod 2415919104), clock 28, endpoint 38682623 + 43046721 z. -/
def route1374 : Chain :=
  ⟨⟨2170991890, 2415919104⟩, 28, [], 28⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2170991890 2415919104 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 235923 (mod 262144): B = 2174272786 (mod 2415919104), clock 28, endpoint 116223239 + 129140163 z. -/
def route1375 : Chain :=
  ⟨⟨2174272786, 2415919104⟩, 28, [], 28⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174272786 2415919104 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 236191 (mod 262144): B = 2176742674 (mod 2415919104), clock 28, endpoint 349065794 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨2176742674, 2415919104⟩, 28, [], 28⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176742674 2415919104 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 236197 (mod 262144): B = 2176797970 (mod 2415919104), clock 28, endpoint 116358221 + 129140163 z. -/
def route1377 : Chain :=
  ⟨⟨2176797970, 2415919104⟩, 28, [], 28⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176797970 2415919104 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 236356 (mod 262144): B = 2178263314 (mod 2415919104), clock 28, endpoint 116436548 + 129140163 z. -/
def route1378 : Chain :=
  ⟨⟨2178263314, 2415919104⟩, 28, [], 28⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178263314 2415919104 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 236432 (mod 262144): B = 2178963730 (mod 2415919104), clock 28, endpoint 116473988 + 129140163 z. -/
def route1379 : Chain :=
  ⟨⟨2178963730, 2415919104⟩, 28, [], 28⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178963730 2415919104 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 236884 (mod 262144): B = 2183129362 (mod 2415919104), clock 28, endpoint 116696657 + 129140163 z. -/
def route1380 : Chain :=
  ⟨⟨2183129362, 2415919104⟩, 28, [], 28⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2183129362 2415919104 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 236930 (mod 262144): B = 2183553298 (mod 2415919104), clock 28, endpoint 116719319 + 129140163 z. -/
def route1381 : Chain :=
  ⟨⟨2183553298, 2415919104⟩, 28, [], 28⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2183553298 2415919104 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 237437 (mod 262144): B = 2188225810 (mod 2415919104), clock 28, endpoint 350907248 + 387420489 z. -/
def route1382 : Chain :=
  ⟨⟨2188225810, 2415919104⟩, 28, [], 28⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188225810 2415919104 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 237445 (mod 262144): B = 2188299538 (mod 2415919104), clock 28, endpoint 38991008 + 43046721 z. -/
def route1383 : Chain :=
  ⟨⟨2188299538, 2415919104⟩, 28, [], 28⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188299538 2415919104 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 237812 (mod 262144): B = 2191681810 (mod 2415919104), clock 28, endpoint 1054384361 + 1162261467 z. -/
def route1384 : Chain :=
  ⟨⟨2191681810, 2415919104⟩, 28, [], 28⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2191681810 2415919104 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 237843 (mod 262144): B = 2191967506 (mod 2415919104), clock 28, endpoint 351507269 + 387420489 z. -/
def route1385 : Chain :=
  ⟨⟨2191967506, 2415919104⟩, 28, [], 28⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2191967506 2415919104 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 237902 (mod 262144): B = 2192511250 (mod 2415919104), clock 28, endpoint 117198155 + 129140163 z. -/
def route1386 : Chain :=
  ⟨⟨2192511250, 2415919104⟩, 28, [], 28⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2192511250 2415919104 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 238016 (mod 262144): B = 2193561874 (mod 2415919104), clock 28, endpoint 117254315 + 129140163 z. -/
def route1387 : Chain :=
  ⟨⟨2193561874, 2415919104⟩, 28, [], 28⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193561874 2415919104 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 238062 (mod 262144): B = 2193985810 (mod 2415919104), clock 28, endpoint 351830927 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨2193985810, 2415919104⟩, 28, [], 28⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193985810 2415919104 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 238239 (mod 262144): B = 2195617042 (mod 2415919104), clock 28, endpoint 39121391 + 43046721 z. -/
def route1389 : Chain :=
  ⟨⟨2195617042, 2415919104⟩, 28, [], 28⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2195617042 2415919104 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 238441 (mod 262144): B = 2197478674 (mod 2415919104), clock 28, endpoint 352391048 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨2197478674, 2415919104⟩, 28, [], 28⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2197478674 2415919104 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 238514 (mod 262144): B = 2198151442 (mod 2415919104), clock 28, endpoint 352498934 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨2198151442, 2415919104⟩, 28, [], 28⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198151442 2415919104 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 239334 (mod 262144): B = 2205708562 (mod 2415919104), clock 28, endpoint 117903602 + 129140163 z. -/
def route1392 : Chain :=
  ⟨⟨2205708562, 2415919104⟩, 28, [], 28⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2205708562 2415919104 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 239485 (mod 262144): B = 2207100178 (mod 2415919104), clock 28, endpoint 39325997 + 43046721 z. -/
def route1393 : Chain :=
  ⟨⟨2207100178, 2415919104⟩, 28, [], 28⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207100178 2415919104 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 239581 (mod 262144): B = 2207984914 (mod 2415919104), clock 28, endpoint 1062227540 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨2207984914, 2415919104⟩, 28, [], 28⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207984914 2415919104 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 239807 (mod 262144): B = 2210067730 (mod 2415919104), clock 28, endpoint 354409850 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨2210067730, 2415919104⟩, 28, [], 28⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210067730 2415919104 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 239841 (mod 262144): B = 2210381074 (mod 2415919104), clock 28, endpoint 354460097 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨2210381074, 2415919104⟩, 28, [], 28⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210381074 2415919104 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 240147 (mod 262144): B = 2213201170 (mod 2415919104), clock 28, endpoint 118304111 + 129140163 z. -/
def route1397 : Chain :=
  ⟨⟨2213201170, 2415919104⟩, 28, [], 28⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2213201170 2415919104 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 240277 (mod 262144): B = 2214399250 (mod 2415919104), clock 28, endpoint 118368155 + 129140163 z. -/
def route1398 : Chain :=
  ⟨⟨2214399250, 2415919104⟩, 28, [], 28⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2214399250 2415919104 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 240295 (mod 262144): B = 2214565138 (mod 2415919104), clock 28, endpoint 39459008 + 43046721 z. -/
def route1399 : Chain :=
  ⟨⟨2214565138, 2415919104⟩, 28, [], 28⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2214565138 2415919104 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 240318 (mod 262144): B = 2214777106 (mod 2415919104), clock 28, endpoint 118388351 + 129140163 z. -/
def route1400 : Chain :=
  ⟨⟨2214777106, 2415919104⟩, 28, [], 28⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2214777106 2415919104 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 240390 (mod 262144): B = 2215440658 (mod 2415919104), clock 28, endpoint 118423820 + 129140163 z. -/
def route1401 : Chain :=
  ⟨⟨2215440658, 2415919104⟩, 28, [], 28⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215440658 2415919104 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 240426 (mod 262144): B = 2215772434 (mod 2415919104), clock 28, endpoint 355324664 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨2215772434, 2415919104⟩, 28, [], 28⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215772434 2415919104 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 240505 (mod 262144): B = 2216500498 (mod 2415919104), clock 28, endpoint 1066324250 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨2216500498, 2415919104⟩, 28, [], 28⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2216500498 2415919104 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 240670 (mod 262144): B = 2218021138 (mod 2415919104), clock 28, endpoint 39520586 + 43046721 z. -/
def route1404 : Chain :=
  ⟨⟨2218021138, 2415919104⟩, 28, [], 28⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218021138 2415919104 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 240802 (mod 262144): B = 2219237650 (mod 2415919104), clock 28, endpoint 355880351 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨2219237650, 2415919104⟩, 28, [], 28⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2219237650 2415919104 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 240941 (mod 262144): B = 2220518674 (mod 2415919104), clock 28, endpoint 118695260 + 129140163 z. -/
def route1406 : Chain :=
  ⟨⟨2220518674, 2415919104⟩, 28, [], 28⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220518674 2415919104 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 240964 (mod 262144): B = 2220730642 (mod 2415919104), clock 28, endpoint 356119769 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨2220730642, 2415919104⟩, 28, [], 28⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220730642 2415919104 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 241332 (mod 262144): B = 2224122130 (mod 2415919104), clock 28, endpoint 118887878 + 129140163 z. -/
def route1408 : Chain :=
  ⟨⟨2224122130, 2415919104⟩, 28, [], 28⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224122130 2415919104 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 241408 (mod 262144): B = 2224822546 (mod 2415919104), clock 28, endpoint 118925318 + 129140163 z. -/
def route1409 : Chain :=
  ⟨⟨2224822546, 2415919104⟩, 28, [], 28⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224822546 2415919104 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 241517 (mod 262144): B = 2225827090 (mod 2415919104), clock 28, endpoint 39659672 + 43046721 z. -/
def route1410 : Chain :=
  ⟨⟨2225827090, 2415919104⟩, 28, [], 28⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2225827090 2415919104 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 241957 (mod 262144): B = 2229882130 (mod 2415919104), clock 28, endpoint 357587318 + 387420489 z. -/
def route1411 : Chain :=
  ⟨⟨2229882130, 2415919104⟩, 28, [], 28⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229882130 2415919104 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 242055 (mod 262144): B = 2230785298 (mod 2415919104), clock 28, endpoint 119244050 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨2230785298, 2415919104⟩, 28, [], 28⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230785298 2415919104 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 242759 (mod 262144): B = 2237273362 (mod 2415919104), clock 28, endpoint 39863621 + 43046721 z. -/
def route1413 : Chain :=
  ⟨⟨2237273362, 2415919104⟩, 28, [], 28⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237273362 2415919104 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 242836 (mod 262144): B = 2237982994 (mod 2415919104), clock 28, endpoint 1076659148 + 1162261467 z. -/
def route1414 : Chain :=
  ⟨⟨2237982994, 2415919104⟩, 28, [], 28⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237982994 2415919104 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 243049 (mod 262144): B = 2239946002 (mod 2415919104), clock 28, endpoint 119733725 + 129140163 z. -/
def route1415 : Chain :=
  ⟨⟨2239946002, 2415919104⟩, 28, [], 28⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239946002 2415919104 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 243258 (mod 262144): B = 2241872146 (mod 2415919104), clock 28, endpoint 119836685 + 129140163 z. -/
def route1416 : Chain :=
  ⟨⟨2241872146, 2415919104⟩, 28, [], 28⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241872146 2415919104 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 243290 (mod 262144): B = 2242167058 (mod 2415919104), clock 28, endpoint 359557346 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨2242167058, 2415919104⟩, 28, [], 28⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242167058 2415919104 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 243501 (mod 262144): B = 2244111634 (mod 2415919104), clock 28, endpoint 119956394 + 129140163 z. -/
def route1418 : Chain :=
  ⟨⟨2244111634, 2415919104⟩, 28, [], 28⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244111634 2415919104 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 243987 (mod 262144): B = 2248590610 (mod 2415919104), clock 28, endpoint 1081762310 + 1162261467 z. -/
def route1419 : Chain :=
  ⟨⟨2248590610, 2415919104⟩, 28, [], 28⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248590610 2415919104 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 244005 (mod 262144): B = 2248756498 (mod 2415919104), clock 28, endpoint 40068227 + 43046721 z. -/
def route1420 : Chain :=
  ⟨⟨2248756498, 2415919104⟩, 28, [], 28⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248756498 2415919104 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 244105 (mod 262144): B = 2249678098 (mod 2415919104), clock 28, endpoint 120253943 + 129140163 z. -/
def route1421 : Chain :=
  ⟨⟨2249678098, 2415919104⟩, 28, [], 28⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249678098 2415919104 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 244333 (mod 262144): B = 2251779346 (mod 2415919104), clock 28, endpoint 120366263 + 129140163 z. -/
def route1422 : Chain :=
  ⟨⟨2251779346, 2415919104⟩, 28, [], 28⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2251779346 2415919104 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 244370 (mod 262144): B = 2252120338 (mod 2415919104), clock 28, endpoint 361153469 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨2252120338, 2415919104⟩, 28, [], 28⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252120338 2415919104 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 244378 (mod 262144): B = 2252194066 (mod 2415919104), clock 28, endpoint 361165292 + 387420489 z. -/
def route1424 : Chain :=
  ⟨⟨2252194066, 2415919104⟩, 28, [], 28⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252194066 2415919104 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 244384 (mod 262144): B = 2252249362 (mod 2415919104), clock 28, endpoint 361174160 + 387420489 z. -/
def route1425 : Chain :=
  ⟨⟨2252249362, 2415919104⟩, 28, [], 28⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252249362 2415919104 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 244527 (mod 262144): B = 2253567250 (mod 2415919104), clock 28, endpoint 13384649 + 14348907 z. -/
def route1426 : Chain :=
  ⟨⟨2253567250, 2415919104⟩, 28, [], 28⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2253567250 2415919104 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 244553 (mod 262144): B = 2253806866 (mod 2415919104), clock 28, endpoint 1084271771 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨2253806866, 2415919104⟩, 28, [], 28⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2253806866 2415919104 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 244603 (mod 262144): B = 2254267666 (mod 2415919104), clock 28, endpoint 361497818 + 387420489 z. -/
def route1428 : Chain :=
  ⟨⟨2254267666, 2415919104⟩, 28, [], 28⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254267666 2415919104 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 244608 (mod 262144): B = 2254313746 (mod 2415919104), clock 28, endpoint 3253546865 + 3486784401 z. -/
def route1429 : Chain :=
  ⟨⟨2254313746, 2415919104⟩, 28, [], 28⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254313746 2415919104 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 245085 (mod 262144): B = 2258709778 (mod 2415919104), clock 28, endpoint 120736721 + 129140163 z. -/
def route1430 : Chain :=
  ⟨⟨2258709778, 2415919104⟩, 28, [], 28⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2258709778 2415919104 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 245144 (mod 262144): B = 2259253522 (mod 2415919104), clock 28, endpoint 362297357 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨2259253522, 2415919104⟩, 28, [], 28⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259253522 2415919104 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 245480 (mod 262144): B = 2262350098 (mod 2415919104), clock 28, endpoint 120931310 + 129140163 z. -/
def route1432 : Chain :=
  ⟨⟨2262350098, 2415919104⟩, 28, [], 28⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262350098 2415919104 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 245642 (mod 262144): B = 2263843090 (mod 2415919104), clock 28, endpoint 40337039 + 43046721 z. -/
def route1433 : Chain :=
  ⟨⟨2263843090, 2415919104⟩, 28, [], 28⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2263843090 2415919104 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 245672 (mod 262144): B = 2264119570 (mod 2415919104), clock 28, endpoint 363077684 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨2264119570, 2415919104⟩, 28, [], 28⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2264119570 2415919104 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 245778 (mod 262144): B = 2265096466 (mod 2415919104), clock 28, endpoint 363234341 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨2265096466, 2415919104⟩, 28, [], 28⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265096466 2415919104 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 245803 (mod 262144): B = 2265326866 (mod 2415919104), clock 28, endpoint 121090430 + 129140163 z. -/
def route1436 : Chain :=
  ⟨⟨2265326866, 2415919104⟩, 28, [], 28⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265326866 2415919104 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 245810 (mod 262144): B = 2265391378 (mod 2415919104), clock 28, endpoint 363281633 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨2265391378, 2415919104⟩, 28, [], 28⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265391378 2415919104 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 245940 (mod 262144): B = 2266589458 (mod 2415919104), clock 28, endpoint 363473759 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨2266589458, 2415919104⟩, 28, [], 28⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266589458 2415919104 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 246141 (mod 262144): B = 2268441874 (mod 2415919104), clock 28, endpoint 1091312453 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨2268441874, 2415919104⟩, 28, [], 28⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2268441874 2415919104 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 246155 (mod 262144): B = 2268570898 (mod 2415919104), clock 28, endpoint 40421279 + 43046721 z. -/
def route1440 : Chain :=
  ⟨⟨2268570898, 2415919104⟩, 28, [], 28⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2268570898 2415919104 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 246251 (mod 262144): B = 2269455634 (mod 2415919104), clock 28, endpoint 1091800154 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨2269455634, 2415919104⟩, 28, [], 28⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269455634 2415919104 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 246386 (mod 262144): B = 2270699794 (mod 2415919104), clock 28, endpoint 1092398696 + 1162261467 z. -/
def route1442 : Chain :=
  ⟨⟨2270699794, 2415919104⟩, 28, [], 28⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2270699794 2415919104 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 246421 (mod 262144): B = 2271022354 (mod 2415919104), clock 28, endpoint 13488320 + 14348907 z. -/
def route1443 : Chain :=
  ⟨⟨2271022354, 2415919104⟩, 28, [], 28⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2271022354 2415919104 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 246641 (mod 262144): B = 2273049874 (mod 2415919104), clock 28, endpoint 13500362 + 14348907 z. -/
def route1444 : Chain :=
  ⟨⟨2273049874, 2415919104⟩, 28, [], 28⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273049874 2415919104 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 246878 (mod 262144): B = 2275234066 (mod 2415919104), clock 28, endpoint 121620008 + 129140163 z. -/
def route1445 : Chain :=
  ⟨⟨2275234066, 2415919104⟩, 28, [], 28⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2275234066 2415919104 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 247305 (mod 262144): B = 2279169298 (mod 2415919104), clock 28, endpoint 365491082 + 387420489 z. -/
def route1446 : Chain :=
  ⟨⟨2279169298, 2415919104⟩, 28, [], 28⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2279169298 2415919104 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 247402 (mod 262144): B = 2280063250 (mod 2415919104), clock 28, endpoint 121878146 + 129140163 z. -/
def route1447 : Chain :=
  ⟨⟨2280063250, 2415919104⟩, 28, [], 28⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280063250 2415919104 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 247436 (mod 262144): B = 2280376594 (mod 2415919104), clock 28, endpoint 1097054057 + 1162261467 z. -/
def route1448 : Chain :=
  ⟨⟨2280376594, 2415919104⟩, 28, [], 28⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280376594 2415919104 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 247454 (mod 262144): B = 2280542482 (mod 2415919104), clock 28, endpoint 40634588 + 43046721 z. -/
def route1449 : Chain :=
  ⟨⟨2280542482, 2415919104⟩, 28, [], 28⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280542482 2415919104 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 247887 (mod 262144): B = 2284533010 (mod 2415919104), clock 28, endpoint 13568564 + 14348907 z. -/
def route1450 : Chain :=
  ⟨⟨2284533010, 2415919104⟩, 28, [], 28⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2284533010 2415919104 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 247890 (mod 262144): B = 2284560658 (mod 2415919104), clock 28, endpoint 366355649 + 387420489 z. -/
def route1451 : Chain :=
  ⟨⟨2284560658, 2415919104⟩, 28, [], 28⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2284560658 2415919104 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 248057 (mod 262144): B = 2286099730 (mod 2415919104), clock 28, endpoint 3299422106 + 3486784401 z. -/
def route1452 : Chain :=
  ⟨⟨2286099730, 2415919104⟩, 28, [], 28⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2286099730 2415919104 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 248336 (mod 262144): B = 2288670994 (mod 2415919104), clock 28, endpoint 367014788 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨2288670994, 2415919104⟩, 28, [], 28⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2288670994 2415919104 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 248902 (mod 262144): B = 2293887250 (mod 2415919104), clock 28, endpoint 367851275 + 387420489 z. -/
def route1454 : Chain :=
  ⟨⟨2293887250, 2415919104⟩, 28, [], 28⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293887250 2415919104 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 248914 (mod 262144): B = 2293997842 (mod 2415919104), clock 28, endpoint 122623004 + 129140163 z. -/
def route1455 : Chain :=
  ⟨⟨2293997842, 2415919104⟩, 28, [], 28⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293997842 2415919104 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 248929 (mod 262144): B = 2294136082 (mod 2415919104), clock 28, endpoint 122630393 + 129140163 z. -/
def route1456 : Chain :=
  ⟨⟨2294136082, 2415919104⟩, 28, [], 28⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294136082 2415919104 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 248965 (mod 262144): B = 2294467858 (mod 2415919104), clock 28, endpoint 367944383 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨2294467858, 2415919104⟩, 28, [], 28⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294467858 2415919104 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 248986 (mod 262144): B = 2294661394 (mod 2415919104), clock 28, endpoint 122658473 + 129140163 z. -/
def route1458 : Chain :=
  ⟨⟨2294661394, 2415919104⟩, 28, [], 28⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294661394 2415919104 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 249024 (mod 262144): B = 2295011602 (mod 2415919104), clock 28, endpoint 122677193 + 129140163 z. -/
def route1459 : Chain :=
  ⟨⟨2295011602, 2415919104⟩, 28, [], 28⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2295011602 2415919104 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 249319 (mod 262144): B = 2297730322 (mod 2415919104), clock 28, endpoint 40940840 + 43046721 z. -/
def route1460 : Chain :=
  ⟨⟨2297730322, 2415919104⟩, 28, [], 28⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297730322 2415919104 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 249438 (mod 262144): B = 2298827026 (mod 2415919104), clock 28, endpoint 122881142 + 129140163 z. -/
def route1461 : Chain :=
  ⟨⟨2298827026, 2415919104⟩, 28, [], 28⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2298827026 2415919104 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 249641 (mod 262144): B = 2300697874 (mod 2415919104), clock 28, endpoint 3320490935 + 3486784401 z. -/
def route1462 : Chain :=
  ⟨⟨2300697874, 2415919104⟩, 28, [], 28⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300697874 2415919104 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 249695 (mod 262144): B = 2301195538 (mod 2415919104), clock 28, endpoint 13667528 + 14348907 z. -/
def route1463 : Chain :=
  ⟨⟨2301195538, 2415919104⟩, 28, [], 28⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301195538 2415919104 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 249793 (mod 262144): B = 2302098706 (mod 2415919104), clock 28, endpoint 369168077 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨2302098706, 2415919104⟩, 28, [], 28⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302098706 2415919104 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 250154 (mod 262144): B = 2305425682 (mod 2415919104), clock 28, endpoint 369701597 + 387420489 z. -/
def route1465 : Chain :=
  ⟨⟨2305425682, 2415919104⟩, 28, [], 28⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2305425682 2415919104 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 250270 (mod 262144): B = 2306494738 (mod 2415919104), clock 28, endpoint 123291011 + 129140163 z. -/
def route1466 : Chain :=
  ⟨⟨2306494738, 2415919104⟩, 28, [], 28⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2306494738 2415919104 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 250475 (mod 262144): B = 2308384018 (mod 2415919104), clock 28, endpoint 123392000 + 129140163 z. -/
def route1467 : Chain :=
  ⟨⟨2308384018, 2415919104⟩, 28, [], 28⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308384018 2415919104 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 250490 (mod 262144): B = 2308522258 (mod 2415919104), clock 28, endpoint 1110594503 + 1162261467 z. -/
def route1468 : Chain :=
  ⟨⟨2308522258, 2415919104⟩, 28, [], 28⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308522258 2415919104 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 250513 (mod 262144): B = 2308734226 (mod 2415919104), clock 28, endpoint 123410720 + 129140163 z. -/
def route1469 : Chain :=
  ⟨⟨2308734226, 2415919104⟩, 28, [], 28⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308734226 2415919104 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 250813 (mod 262144): B = 2311499026 (mod 2415919104), clock 28, endpoint 41186171 + 43046721 z. -/
def route1470 : Chain :=
  ⟨⟨2311499026, 2415919104⟩, 28, [], 28⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311499026 2415919104 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 250816 (mod 262144): B = 2311526674 (mod 2415919104), clock 28, endpoint 370679960 + 387420489 z. -/
def route1471 : Chain :=
  ⟨⟨2311526674, 2415919104⟩, 28, [], 28⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311526674 2415919104 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 250830 (mod 262144): B = 2311655698 (mod 2415919104), clock 28, endpoint 370700651 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨2311655698, 2415919104⟩, 28, [], 28⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311655698 2415919104 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 250941 (mod 262144): B = 2312678674 (mod 2415919104), clock 28, endpoint 13735730 + 14348907 z. -/
def route1473 : Chain :=
  ⟨⟨2312678674, 2415919104⟩, 28, [], 28⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312678674 2415919104 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 251225 (mod 262144): B = 2315296018 (mod 2415919104), clock 28, endpoint 371284418 + 387420489 z. -/
def route1474 : Chain :=
  ⟨⟨2315296018, 2415919104⟩, 28, [], 28⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315296018 2415919104 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 251229 (mod 262144): B = 2315332882 (mod 2415919104), clock 28, endpoint 371290331 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨2315332882, 2415919104⟩, 28, [], 28⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315332882 2415919104 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 251284 (mod 262144): B = 2315839762 (mod 2415919104), clock 28, endpoint 123790538 + 129140163 z. -/
def route1476 : Chain :=
  ⟨⟨2315839762, 2415919104⟩, 28, [], 28⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315839762 2415919104 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 251360 (mod 262144): B = 2316540178 (mod 2415919104), clock 28, endpoint 123827978 + 129140163 z. -/
def route1477 : Chain :=
  ⟨⟨2316540178, 2415919104⟩, 28, [], 28⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316540178 2415919104 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 251753 (mod 262144): B = 2320162066 (mod 2415919104), clock 28, endpoint 372064745 + 387420489 z. -/
def route1478 : Chain :=
  ⟨⟨2320162066, 2415919104⟩, 28, [], 28⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320162066 2415919104 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 252139 (mod 262144): B = 2323719442 (mod 2415919104), clock 28, endpoint 124211738 + 129140163 z. -/
def route1479 : Chain :=
  ⟨⟨2323719442, 2415919104⟩, 28, [], 28⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323719442 2415919104 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 252202 (mod 262144): B = 2324300050 (mod 2415919104), clock 28, endpoint 41414258 + 43046721 z. -/
def route1480 : Chain :=
  ⟨⟨2324300050, 2415919104⟩, 28, [], 28⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324300050 2415919104 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 252224 (mod 262144): B = 2324502802 (mod 2415919104), clock 28, endpoint 372760832 + 387420489 z. -/
def route1481 : Chain :=
  ⟨⟨2324502802, 2415919104⟩, 28, [], 28⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324502802 2415919104 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 252283 (mod 262144): B = 2325046546 (mod 2415919104), clock 28, endpoint 124282676 + 129140163 z. -/
def route1482 : Chain :=
  ⟨⟨2325046546, 2415919104⟩, 28, [], 28⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2325046546 2415919104 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 252585 (mod 262144): B = 2327829778 (mod 2415919104), clock 28, endpoint 373294352 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨2327829778, 2415919104⟩, 28, [], 28⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327829778 2415919104 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 252864 (mod 262144): B = 2330401042 (mod 2415919104), clock 28, endpoint 1121120048 + 1162261467 z. -/
def route1484 : Chain :=
  ⟨⟨2330401042, 2415919104⟩, 28, [], 28⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330401042 2415919104 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 252887 (mod 262144): B = 2330613010 (mod 2415919104), clock 28, endpoint 124580225 + 129140163 z. -/
def route1485 : Chain :=
  ⟨⟨2330613010, 2415919104⟩, 28, [], 28⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330613010 2415919104 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 253354 (mod 262144): B = 2334916882 (mod 2415919104), clock 28, endpoint 1123292549 + 1162261467 z. -/
def route1486 : Chain :=
  ⟨⟨2334916882, 2415919104⟩, 28, [], 28⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2334916882 2415919104 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 253377 (mod 262144): B = 2335128850 (mod 2415919104), clock 28, endpoint 124821614 + 129140163 z. -/
def route1487 : Chain :=
  ⟨⟨2335128850, 2415919104⟩, 28, [], 28⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335128850 2415919104 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 253480 (mod 262144): B = 2336078098 (mod 2415919104), clock 28, endpoint 374617064 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨2336078098, 2415919104⟩, 28, [], 28⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2336078098 2415919104 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 253827 (mod 262144): B = 2339276050 (mod 2415919104), clock 28, endpoint 375129893 + 387420489 z. -/
def route1489 : Chain :=
  ⟨⟨2339276050, 2415919104⟩, 28, [], 28⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339276050 2415919104 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 253837 (mod 262144): B = 2339368210 (mod 2415919104), clock 28, endpoint 125048225 + 129140163 z. -/
def route1490 : Chain :=
  ⟨⟨2339368210, 2415919104⟩, 28, [], 28⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339368210 2415919104 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 253913 (mod 262144): B = 2340068626 (mod 2415919104), clock 28, endpoint 375256991 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨2340068626, 2415919104⟩, 28, [], 28⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340068626 2415919104 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 253999 (mod 262144): B = 2340861202 (mod 2415919104), clock 28, endpoint 4634372 + 4782969 z. -/
def route1492 : Chain :=
  ⟨⟨2340861202, 2415919104⟩, 28, [], 28⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340861202 2415919104 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 254112 (mod 262144): B = 2341902610 (mod 2415919104), clock 28, endpoint 375551093 + 387420489 z. -/
def route1493 : Chain :=
  ⟨⟨2341902610, 2415919104⟩, 28, [], 28⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2341902610 2415919104 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 254317 (mod 262144): B = 2343791890 (mod 2415919104), clock 28, endpoint 375854060 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨2343791890, 2415919104⟩, 28, [], 28⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343791890 2415919104 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 255096 (mod 262144): B = 2350971154 (mod 2415919104), clock 28, endpoint 377005337 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨2350971154, 2415919104⟩, 28, [], 28⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2350971154 2415919104 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 255211 (mod 262144): B = 2352030994 (mod 2415919104), clock 28, endpoint 41908367 + 43046721 z. -/
def route1496 : Chain :=
  ⟨⟨2352030994, 2415919104⟩, 28, [], 28⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352030994 2415919104 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 255354 (mod 262144): B = 2353348882 (mod 2415919104), clock 28, endpoint 377386634 + 387420489 z. -/
def route1497 : Chain :=
  ⟨⟨2353348882, 2415919104⟩, 28, [], 28⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353348882 2415919104 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 255417 (mod 262144): B = 2353929490 (mod 2415919104), clock 28, endpoint 125826581 + 129140163 z. -/
def route1498 : Chain :=
  ⟨⟨2353929490, 2415919104⟩, 28, [], 28⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353929490 2415919104 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 255663 (mod 262144): B = 2356196626 (mod 2415919104), clock 28, endpoint 41982590 + 43046721 z. -/
def route1499 : Chain :=
  ⟨⟨2356196626, 2415919104⟩, 28, [], 28⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356196626 2415919104 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 255762 (mod 262144): B = 2357109010 (mod 2415919104), clock 28, endpoint 377989613 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨2357109010, 2415919104⟩, 28, [], 28⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357109010 2415919104 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 255892 (mod 262144): B = 2358307090 (mod 2415919104), clock 28, endpoint 378181739 + 387420489 z. -/
def route1501 : Chain :=
  ⟨⟨2358307090, 2415919104⟩, 28, [], 28⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358307090 2415919104 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 255925 (mod 262144): B = 2358611218 (mod 2415919104), clock 28, endpoint 378230510 + 387420489 z. -/
def route1502 : Chain :=
  ⟨⟨2358611218, 2415919104⟩, 28, [], 28⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358611218 2415919104 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 256160 (mod 262144): B = 2360776978 (mod 2415919104), clock 28, endpoint 42064202 + 43046721 z. -/
def route1503 : Chain :=
  ⟨⟨2360776978, 2415919104⟩, 28, [], 28⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2360776978 2415919104 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 256279 (mod 262144): B = 2361873682 (mod 2415919104), clock 28, endpoint 126251228 + 129140163 z. -/
def route1504 : Chain :=
  ⟨⟨2361873682, 2415919104⟩, 28, [], 28⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2361873682 2415919104 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 256344 (mod 262144): B = 2362472722 (mod 2415919104), clock 28, endpoint 378849746 + 387420489 z. -/
def route1505 : Chain :=
  ⟨⟨2362472722, 2415919104⟩, 28, [], 28⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362472722 2415919104 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 256450 (mod 262144): B = 2363449618 (mod 2415919104), clock 28, endpoint 126335468 + 129140163 z. -/
def route1506 : Chain :=
  ⟨⟨2363449618, 2415919104⟩, 28, [], 28⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363449618 2415919104 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 256659 (mod 262144): B = 2365375762 (mod 2415919104), clock 28, endpoint 126438428 + 129140163 z. -/
def route1507 : Chain :=
  ⟨⟨2365375762, 2415919104⟩, 28, [], 28⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365375762 2415919104 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 256845 (mod 262144): B = 2367089938 (mod 2415919104), clock 28, endpoint 126530057 + 129140163 z. -/
def route1508 : Chain :=
  ⟨⟨2367089938, 2415919104⟩, 28, [], 28⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367089938 2415919104 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 256897 (mod 262144): B = 2367569170 (mod 2415919104), clock 28, endpoint 42185225 + 43046721 z. -/
def route1509 : Chain :=
  ⟨⟨2367569170, 2415919104⟩, 28, [], 28⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367569170 2415919104 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 256959 (mod 262144): B = 2368140562 (mod 2415919104), clock 28, endpoint 126586217 + 129140163 z. -/
def route1510 : Chain :=
  ⟨⟨2368140562, 2415919104⟩, 28, [], 28⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2368140562 2415919104 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 257506 (mod 262144): B = 2373181714 (mod 2415919104), clock 28, endpoint 126855686 + 129140163 z. -/
def route1511 : Chain :=
  ⟨⟨2373181714, 2415919104⟩, 28, [], 28⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2373181714 2415919104 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 257525 (mod 262144): B = 2373356818 (mod 2415919104), clock 28, endpoint 126865046 + 129140163 z. -/
def route1512 : Chain :=
  ⟨⟨2373356818, 2415919104⟩, 28, [], 28⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2373356818 2415919104 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 257690 (mod 262144): B = 2374877458 (mod 2415919104), clock 28, endpoint 380838989 + 387420489 z. -/
def route1513 : Chain :=
  ⟨⟨2374877458, 2415919104⟩, 28, [], 28⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2374877458 2415919104 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 258029 (mod 262144): B = 2378001682 (mod 2415919104), clock 28, endpoint 42371111 + 43046721 z. -/
def route1514 : Chain :=
  ⟨⟨2378001682, 2415919104⟩, 28, [], 28⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2378001682 2415919104 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 258389 (mod 262144): B = 2381319442 (mod 2415919104), clock 28, endpoint 381872036 + 387420489 z. -/
def route1515 : Chain :=
  ⟨⟨2381319442, 2415919104⟩, 28, [], 28⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2381319442 2415919104 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 258408 (mod 262144): B = 2381494546 (mod 2415919104), clock 28, endpoint 381900116 + 387420489 z. -/
def route1516 : Chain :=
  ⟨⟨2381494546, 2415919104⟩, 28, [], 28⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2381494546 2415919104 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 258522 (mod 262144): B = 2382545170 (mod 2415919104), clock 28, endpoint 382068596 + 387420489 z. -/
def route1517 : Chain :=
  ⟨⟨2382545170, 2415919104⟩, 28, [], 28⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2382545170 2415919104 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 258693 (mod 262144): B = 2384121106 (mod 2415919104), clock 28, endpoint 382321316 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨2384121106, 2415919104⟩, 28, [], 28⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384121106 2415919104 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 258843 (mod 262144): B = 2385503506 (mod 2415919104), clock 28, endpoint 127514333 + 129140163 z. -/
def route1519 : Chain :=
  ⟨⟨2385503506, 2415919104⟩, 28, [], 28⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385503506 2415919104 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 259774 (mod 262144): B = 2394083602 (mod 2415919104), clock 28, endpoint 127972973 + 129140163 z. -/
def route1520 : Chain :=
  ⟨⟨2394083602, 2415919104⟩, 28, [], 28⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394083602 2415919104 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 259812 (mod 262144): B = 2394433810 (mod 2415919104), clock 28, endpoint 383975075 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨2394433810, 2415919104⟩, 28, [], 28⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394433810 2415919104 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 259842 (mod 262144): B = 2394710290 (mod 2415919104), clock 28, endpoint 128006471 + 129140163 z. -/
def route1522 : Chain :=
  ⟨⟨2394710290, 2415919104⟩, 28, [], 28⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394710290 2415919104 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 260254 (mod 262144): B = 2398507282 (mod 2415919104), clock 28, endpoint 384628304 + 387420489 z. -/
def route1523 : Chain :=
  ⟨⟨2398507282, 2415919104⟩, 28, [], 28⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398507282 2415919104 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 260279 (mod 262144): B = 2398737682 (mod 2415919104), clock 28, endpoint 128221751 + 129140163 z. -/
def route1524 : Chain :=
  ⟨⟨2398737682, 2415919104⟩, 28, [], 28⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398737682 2415919104 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 260294 (mod 262144): B = 2398875922 (mod 2415919104), clock 28, endpoint 128229140 + 129140163 z. -/
def route1525 : Chain :=
  ⟨⟨2398875922, 2415919104⟩, 28, [], 28⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398875922 2415919104 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 260741 (mod 262144): B = 2402995474 (mod 2415919104), clock 28, endpoint 42816449 + 43046721 z. -/
def route1526 : Chain :=
  ⟨⟨2402995474, 2415919104⟩, 28, [], 28⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402995474 2415919104 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 260757 (mod 262144): B = 2403142930 (mod 2415919104), clock 28, endpoint 42819077 + 43046721 z. -/
def route1527 : Chain :=
  ⟨⟨2403142930, 2415919104⟩, 28, [], 28⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403142930 2415919104 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 260761 (mod 262144): B = 2403179794 (mod 2415919104), clock 28, endpoint 1156132784 + 1162261467 z. -/
def route1528 : Chain :=
  ⟨⟨2403179794, 2415919104⟩, 28, [], 28⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403179794 2415919104 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 260837 (mod 262144): B = 2403880210 (mod 2415919104), clock 28, endpoint 10408227698 + 10460353203 z. -/
def route1529 : Chain :=
  ⟨⟨2403880210, 2415919104⟩, 28, [], 28⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403880210 2415919104 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 261648 (mod 262144): B = 2411354386 (mod 2415919104), clock 28, endpoint 386688485 + 387420489 z. -/
def route1530 : Chain :=
  ⟨⟨2411354386, 2415919104⟩, 28, [], 28⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411354386 2415919104 :=
  path (face J) hinv route1530 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth18
