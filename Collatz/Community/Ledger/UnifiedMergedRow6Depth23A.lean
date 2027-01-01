import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6) depth 23 A: 1514 of 46905 merged classes

Row (2,6) is `B = 1810 + 36864 n` (mali's V J map n-70e7a5cbda).
Depth <= 22 merged classes were formalized separately
(UnifiedMergedRow6Depth20 n-5399a7e7f9, UnifiedMergedRow6Depth21
n-f3cf7d77eb, UnifiedMergedRow6Depth22 n-0995ddbabd, and earlier
batches); these are the minimal equal-clock merged classes at
depth 23, excluding largest subclasses:
n = 184, 1193, 1437, 1515, 1553, 1773, 1955, 2707, 2757, 3406, 3625, 3777, 3982, 4138, 4228, 4389, 4438, 4676, 5215, 5258, 5459, 5463, 5477, 5542, 5550, 5894, 6008, 6133, 6267, 6831, 6881, 7291, 7626, 7822, 7831, 8046, 8081, 9284, 9857, 9956, 9989, 10172, 10195, 10205, 10315, 10549, 10617, 10619, 10693, 10797, 10805, 10840, 11070, 11141, 11379, 11412, 11416, 11454, 11560, 11568, 11695, 12109, 12133, 12779, 12780, 12878, 12894, 13150, 13273, 13278, 13333, 13681, 13762, 13823, 14133, 14202, 14377, 14683, 14730, 14963, 15071, 15147, 15614, 15847, 15874, 15943, 16095, 16108, 16125, 16133, 16179, 16459, 17089, 17219, 17577, 17615, 17768, 17835, 17853, 17901, 17947, 18069, 18070, 18207, 18288, 18623, 18805, 19046, 19051, 19200, 19428, 19705, 19723, 19814, 19852, 20297, 20546, 20690, 20748, 20753, 20819, 20823, 20895, 21009, 21170, 21322, 21347, 21360, 21559, 21711, 21802, 21806, 22312, 22322, 22330, 22379, 22444, 22846, 22953, 23354, 23902, 23989, 24266, 24656, 25311, 25803, 26094, 26233, 26489, 26634, 27037, 27248, 27362, 27460, 27535, 27544, 27650, 27826, 28312, 28426, 28429, 28548, 28944, 29177, 29258, 29271, 29464, 30013, 30079, 30216, 30540, 30542, 31207, 31793, 31888, 32016, 32041, 32092, 32117, 32339, 32405, 32997, 33771, 33847, 33864, 33977, 34015, 34044, 34120, 34125, 34219, 34317, 34409, 34561, 34724, 34744, 34754, 34764, 34820, 34927, 35418, 35432, 35441, 35517, 35547, 35767, 36052, 36206, 36247, 36254, 36437, 36689, 36879, 37133, 37141, 37192, 37268, 37306, 37358, 37407, 37524, 37748, 38014, 38221, 38545, 39127, 39218, 39267, 39897, 39935, 39938, 40626, 40716, 41304, 41366, 41410, 41423, 41810, 42002, 42689, 42938, 43677, 44220, 44406, 44417, 44672, 44928, 44942, 45014, 45089, 45090, 45304, 45820, 46193, 46870, 46887, 47077, 47153, 47302, 47316, 47725, 47797, 47870, 47911, 47949, 48370, 48807, 48877, 49111, 49745, 50156, 50488, 50859, 50863, 51402, 51454, 51478, 51501, 51522, 51536, 51741, 52114, 52314, 52345, 52497, 52711, 52873, 52939, 53018, 53160, 53846, 54597, 54726, 54855, 55244, 55327, 55484, 55669, 55783, 56210, 56849, 56966, 57029, 57084, 57127, 57159, 57326, 57695, 57733, 58529, 58670, 59015, 59474, 59512, 59561, 59781, 60335, 60466, 60503, 60555, 61026, 61103, 61205, 61225, 61382, 61557, 61595, 61647, 62093, 62450, 62871, 63198, 63452, 63595, 63601, 63794, 63816, 63857, 64316, 64677, 64813, 64840, 65456, 65615, 65701, 66001, 66007, 66106, 66430, 66537, 66582, 66658, 66695, 66876, 67295, 67332, 67360, 67429, 67610, 68025, 68100, 68177, 68242, 68384, 68657, 68890, 69084, 69106, 69220, 69250, 69416, 69723, 69725, 69739, 69796, 70160, 70285, 70369, 70877, 70996, 71005, 71322, 71544, 71550, 71652, 71713, 71729, 71772, 71889, 71982, 72734, 72786, 72802, 73101, 74219, 74374, 74533, 75087, 75133, 75297, 75365, 75488, 76058, 76309, 76416, 76597, 76678, 76934, 76972, 77071, 77100, 77200, 77499, 77537, 77803, 77989, 78100, 78103, 78396, 78983, 79159, 79579, 79610, 79613, 79765, 79854, 80139, 80587, 80693, 80927, 81131, 81677, 81791, 81956, 82191, 82253, 82361, 82448, 82550, 82604, 83169, 83271, 84279, 84309, 84384, 84565, 84878, 84954, 85004, 85006, 85093, 85120, 85131, 85191, 85933, 85992, 86076, 86343, 86369, 86679, 86714, 86861, 86934, 87302, 87324, 87338, 87475, 87738, 87768, 87776, 87896, 88036, 88490, 88558, 88829, 88972, 89473, 89582, 89947, 90383, 90899, 91028, 91032, 91496, 91585, 92004, 92027, 92396, 92510, 92614, 92624, 92652, 92918, 92928, 93025, 93055, 93270, 93581, 93906, 94102, 94270, 94801, 95567, 95708, 96114, 96251, 96600, 96699, 96875, 96954, 97306, 97310, 97661, 97790, 97828, 97990, 98079, 98315, 98318, 98421, 98432, 98552, 98629, 98635, 98692, 98697, 100022, 100114, 100162, 100342, 100625, 100786, 100862, 100950, 100952, 101699, 101890, 102215, 102243, 102462, 102888, 103051, 103176, 103284, 103431, 103518, 103550, 103567, 104535, 104898, 104974, 105126, 105263, 105393, 105419, 105457, 105620, 105658, 105786, 105796, 106105, 106280, 106356, 106782, 107050, 107495, 107773, 107890, 107897, 108422, 108895, 108902, 109012, 109047, 109586, 109764, 110733, 110808, 110962, 111357, 111362, 111502, 111632, 111869, 111930, 112040, 112681, 113023, 113066, 113354, 113415, 113464, 113480, 113517, 113593, 113854, 114008, 114261, 114264, 114424, 114479, 114844, 115092, 115126, 115630, 115668, 115687, 115783, 116326, 116395, 116609, 116630, 117255, 117394, 117425, 117516, 117531, 118085, 118834, 118935, 119399, 119406, 119444, 119491, 119554, 119567, 120301, 120519, 120920, 120974, 121073, 122191, 122199, 122285, 122462, 122468, 123565, 123641, 123823, 123836, 124081, 124102, 124174, 124225, 124544, 124744, 124848, 124999, 125263, 125322, 125766, 125862, 125873, 126104, 126120, 126585, 126679, 126724, 126769, 126918, 127211, 127271, 127337, 127410, 127464, 127486, 127668, 128510, 128533, 128770, 128855, 128929, 129084, 129285, 129463, 130020, 130093, 130413, 130613, 130631, 130661, 130715, 130783, 130965, 131291, 131415, 131729, 131831, 131892, 131907, 132082, 132184, 132555, 132776, 132792, 132829, 132844, 132975, 133506, 133783, 134107, 134514, 134541, 134552, 134715, 135383, 135551, 135559, 135576, 136468, 136582, 136738, 136852, 137617, 137906, 138020, 138145, 138165, 138183, 138938, 139090, 139473, 139511, 139668, 139706, 139989, 140110, 140157, 140267, 140490, 140566, 140571, 140642, 140770, 140817, 141201, 141403, 141583, 141679, 141705, 141717, 141725, 141735, 142050, 142411, 142449, 142636, 143035, 143073, 143182, 143214, 143245, 143359, 143410, 143435, 143465, 143493, 143723, 143799, 144255, 144257, 144363, 144371, 144497, 144917, 144954, 145105, 145135, 145279, 145296, 145547, 145588, 146001, 146046, 146066, 146107, 146145, 146160, 146191, 146421, 146493, 146729, 147025, 147078, 147085, 147332, 147599, 147637, 147704, 147724, 147886, 148028, 148235, 148700, 148705, 148722, 148738, 148760, 148783, 148793, 148801, 148852, 149137, 149241, 149317, 149411, 149757, 149830, 150013, 150045, 150121, 150293, 150341, 150751, 150775, 151256, 151428, 152277, 152414, 152570, 152651, 152931, 153453, 153753, 153791, 154049, 154532, 154702, 154703, 154765, 154875, 155419, 155449, 155783, 155838, 155897, 155918, 156065, 156079, 156203, 156284, 156360, 156365, 156550, 156576, 156649, 156725, 156999, 157133, 157358, 157681, 157734, 158147, 158342, 158875, 158925, 159381, 159432, 159503, 159860, 159969, 160201, 160685, 160900, 160967, 161080, 161111, 161154, 161204, 161279, 161317, 161355, 161426, 161455, 161992, 162006, 162186, 162241, 162485, 162599, 162618, 162639, 162778, 162910, 162933, 163114, 163252, 163328, 163406, 163625, 163670, 164054, 164447, 164532, 164620, 164622, 164709, 164747, 164978, 165160, 165733, 165985, 166520, 166685, 166721, 166744, 167025, 167313, 167510, 167693, 168171, 168207, 168307, 168553, 168658, 169127, 169581, 169851, 169961, 169991, 170079, 170173, 170450, 170530, 170648, 171066, 172061, 172268, 172382, 172903, 173095, 173217, 173718, 174271, 174441, 174936, 174971, 175150, 175251, 175615, 176157, 176223, 176617, 176899, 176962, 177057, 177085, 177124, 177138, 177150, 177302, 177444, 177602, 177775, 177934, 178002, 178132, 178313, 178754, 179039, 179084, 179262, 179523, 179565, 179643, 179725, 180333, 180364, 180530, 180644, 180925, 181019, 181293, 181469, 181684, 182268, 182309, 182667, 182971, 183020, 183092, 183183, 183248, 183964, 184658, 184743, 185035, 185451, 185795, 185972, 186056, 186105, 186119, 186356, 186449, 186849, 186901, 187303, 187354, 187528, 187696, 188344, 188375, 188414, 188490, 188565, 188573, 188605, 189240, 189296, 190042, 190168, 190712, 191248, 191255, 191847, 191979, 192017, 192122, 192472, 192487, 192868, 193003, 193084, 193095, 193133, 193162, 193370, 193624, 193656, 193839, 193842, 193884, 194145, 194301, 194346, 194449, 194635, 194769, 194778, 194808, 194904, 195174, 195208, 195334, 195399, 195752, 195906, 195992, 196035, 196111, 196225, 196246, 196348, 196424, 197136, 197432, 197595, 198082, 198551, 198613, 198852, 198855, 198907, 198924, 199183, 199887, 199993, 199997, 200174, 200484, 200973, 201057, 201173, 201211, 201289, 201559, 201743, 201807, 201815, 201842, 201888, 201899, 202426, 202599, 202612, 202673, 202809, 203143, 203724, 203749, 203751, 203889, 203970, 204046, 204245, 204283, 204312, 204457, 204630, 204833, 205128, 205143, 205341, 205382, 205740, 206119, 206306, 206309, 206725, 206919, 207102, 207105, 207135, 207143, 207925, 208267, 208939, 209217, 209324, 209701, 210053, 210095, 210357, 210399, 210768, 211102, 211263, 211269, 211307, 211371, 211556, 212256, 212323, 212392, 212702, 212807, 213378, 213457, 213609, 214239, 214282, 214412, 214763, 214901, 214912, 214999, 216072, 216520, 216544, 217060, 217081, 217275, 217796, 217883, 218178, 218373, 218448, 218578, 218584, 218819, 218836, 218925, 219284, 219378, 219749, 220191, 220234, 220386, 220395, 220472, 220846, 221214, 221223, 221351, 221362, 221386, 221497, 221587, 221611, 221656, 221981, 222479, 222722, 222836, 222874, 222972, 223102, 223249, 223546, 223663, 224007, 224157, 224213, 224289, 224824, 224912, 224949, 225025, 225194, 225244, 225419, 225764, 225807, 226478, 226556, 226565, 226580, 226694, 226898, 227311, 227540, 227568, 227668, 227686, 227724, 227889, 228151, 228338, 228414, 228417, 228610, 228677, 228758, 228917, 228952, 229015, 229230, 229790, 230175, 230190, 230695, 230885, 230907, 230945, 231045, 231184, 231844, 231913, 231931, 232274, 232314, 232414, 232506, 232653, 232697, 232876, 233479, 233582, 233696, 234386, 234732, 234989, 235214, 235324, 235617, 235952, 235976, 235985, 236066, 236166, 236204, 236235, 236344, 236432, 236450, 236765, 236769, 237020, 237199, 237236, 237388, 237528, 238148, 238702, 238807, 238858, 238910, 238951, 238959, 239197, 239285, 239400, 239828, 239858, 239915, 240021, 240121, 240479, 240520, 240797, 240808, 241038, 241302, 241365, 241441, 241555, 241883, 241939, 241950, 242146, 242216, 242526, 242944, 243448, 243628, 243670, 244200, 244238, 244262, 244284, 244390, 244628, 245138, 245164, 245801, 245865, 245946, 246055, 246337, 246815, 246894, 246907, 246970, 247052, 247206, 247517, 247558, 247749, 247783, 247790, 247852, 247900, 248146, 248260, 248705, 248743, 248859, 248944, 249422, 249597, 249699, 249789, 249828, 249842, 250120, 250264, 250690, 250791, 250829, 251096, 251362, 251565, 251604, 251656, 251869, 251945, 251998, 252188, 252215, 252237, 252502, 252601, 252657, 252836, 252871, 252901, 253278, 253430, 253881, 254918, 255213, 255687, 255823, 255871, 256386, 256663, 257326, 257437, 257512, 257710, 257929, 257953, 258047, 258081, 258123, 258125, 258164, 258439, 258454, 258478, 258878, 259069, 259326, 259705, 259777, 259916, 260094, 260146, 260312, 260322, 260530, 260846, 261102, 261565, 261778, 262082, 262777, 262782, 263099, 263466, 263490, 264078, 264150, 264402, 264423, 264669, 264852, 264987, 265368, 265373, 265474, 265520, 265543, 265788, 265864, 265906, 265944, 266097, 266375, 267160, 267270, 267319, 267320, 267559, 267607, 267973, 268361, 268362, 268438, 268635, 268798, 269019, 269591, 269941, 269975, 270194, 270522, 270527, 270609, 270734, 270775, 270813, 270878, 270886, 270940, 271177, 271703, 271778, 271899, 271937, 272018, 272133, 272391, 272801, 272892, 273196, 273234, 273270, 273272, 273371, 273500, 273531, 273721, 273766, 273962, 274069, 274281, 274289, 274385, 274764, 275394, 275864, 276002, 276133, 276161, 276201, 276268, 276470, 276571, 276573, 276715, 276820, 277002, 277127, 277353, 277398, 277564, 277871, 278091, 278486, 278786, 280673, 280865, 281055, 281314, 281352, 281515, 281558, 281734, 281916, 281997, 282042, 282789 (mod 8388608) in this part.
Arms `B` and `9B-1` meet at equal clock 35, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 46905/8388608 of row
parameter, pairwise disjoint, disjoint from depth <= 22 classes and
from mali's largest paid row-6 class `n = 106 (mod 128)` (excluded
largest subclasses: 416618, 435562, 458090, 511722, 728810, 751850, 830186, 893162, 1005418, 1171178, 1226090, 1480426, 1820394, 1824618, 1885930, 1965418, 1971050, 2020714, 2161642, 2168554, 2280170, 2400490, 2640618, 2729706, 2761578, 2881258, 2905706, 3077482, 3181546, 3196650, 3511658, 3625834, 3749610, 3774186, 3872362, 4195050, 4230890, 4323050, 4437738, 4527850, 4658538, 4970218, 5133162, 5206890, 5458666, 5543274, 5568234, 5764458, 5881066, 5886826, 6043370, 6069994, 6137194, 6215530, 6452970, 6674666, 6714218, 6758122, 6788458, 6797034, 6805354, 6830826, 6833898, 6990186, 7021930, 7106410, 7178986, 7197546, 7262058, 7589738, 7591274, 8300906, 8363754). Ternary overlap not computed, no net
coverage claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow6Depth23A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 184 (mod 8388608): B = 6784786 (mod 309237645312), clock 35, endpoint 76502 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨6784786, 309237645312⟩, 35, [], 35⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6784786 309237645312 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1193 (mod 8388608): B = 43980562 (mod 309237645312), clock 35, endpoint 13389284 + 94143178827 z. -/
def route1 : Chain :=
  ⟨⟨43980562, 309237645312⟩, 35, [], 35⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43980562 309237645312 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1437 (mod 8388608): B = 52975378 (mod 309237645312), clock 35, endpoint 16127633 + 94143178827 z. -/
def route2 : Chain :=
  ⟨⟨52975378, 309237645312⟩, 35, [], 35⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52975378 309237645312 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1515 (mod 8388608): B = 55850770 (mod 309237645312), clock 35, endpoint 5667671 + 31381059609 z. -/
def route3 : Chain :=
  ⟨⟨55850770, 309237645312⟩, 35, [], 35⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55850770 309237645312 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1553 (mod 8388608): B = 57251602 (mod 309237645312), clock 35, endpoint 5809826 + 31381059609 z. -/
def route4 : Chain :=
  ⟨⟨57251602, 309237645312⟩, 35, [], 35⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57251602 309237645312 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1773 (mod 8388608): B = 65361682 (mod 309237645312), clock 35, endpoint 2210942 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨65361682, 309237645312⟩, 35, [], 35⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65361682 309237645312 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1955 (mod 8388608): B = 72070930 (mod 309237645312), clock 35, endpoint 7313672 + 31381059609 z. -/
def route6 : Chain :=
  ⟨⟨72070930, 309237645312⟩, 35, [], 35⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72070930 309237645312 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2707 (mod 8388608): B = 99792658 (mod 309237645312), clock 35, endpoint 3375614 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨99792658, 309237645312⟩, 35, [], 35⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99792658 309237645312 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2757 (mod 8388608): B = 101635858 (mod 309237645312), clock 35, endpoint 30941651 + 94143178827 z. -/
def route8 : Chain :=
  ⟨⟨101635858, 309237645312⟩, 35, [], 35⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101635858 309237645312 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3406 (mod 8388608): B = 125560594 (mod 309237645312), clock 35, endpoint 4247246 + 10460353203 z. -/
def route9 : Chain :=
  ⟨⟨125560594, 309237645312⟩, 35, [], 35⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125560594 309237645312 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3625 (mod 8388608): B = 133633810 (mod 309237645312), clock 35, endpoint 4520333 + 10460353203 z. -/
def route10 : Chain :=
  ⟨⟨133633810, 309237645312⟩, 35, [], 35⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133633810 309237645312 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3777 (mod 8388608): B = 139237138 (mod 309237645312), clock 35, endpoint 4709873 + 10460353203 z. -/
def route11 : Chain :=
  ⟨⟨139237138, 309237645312⟩, 35, [], 35⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139237138 309237645312 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3982 (mod 8388608): B = 146794258 (mod 309237645312), clock 35, endpoint 183908 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨146794258, 309237645312⟩, 35, [], 35⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146794258 309237645312 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4138 (mod 8388608): B = 152545042 (mod 309237645312), clock 35, endpoint 573338 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨152545042, 309237645312⟩, 35, [], 35⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152545042 309237645312 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4228 (mod 8388608): B = 155862802 (mod 309237645312), clock 35, endpoint 47450306 + 94143178827 z. -/
def route14 : Chain :=
  ⟨⟨155862802, 309237645312⟩, 35, [], 35⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155862802 309237645312 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4389 (mod 8388608): B = 161797906 (mod 309237645312), clock 35, endpoint 5473019 + 10460353203 z. -/
def route15 : Chain :=
  ⟨⟨161797906, 309237645312⟩, 35, [], 35⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161797906 309237645312 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4438 (mod 8388608): B = 163604242 (mod 309237645312), clock 35, endpoint 204968 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨163604242, 309237645312⟩, 35, [], 35⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163604242 309237645312 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4676 (mod 8388608): B = 172377874 (mod 309237645312), clock 35, endpoint 17492699 + 31381059609 z. -/
def route17 : Chain :=
  ⟨⟨172377874, 309237645312⟩, 35, [], 35⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172377874 309237645312 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5215 (mod 8388608): B = 192247570 (mod 309237645312), clock 35, endpoint 722558 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨192247570, 309237645312⟩, 35, [], 35⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192247570 309237645312 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5258 (mod 8388608): B = 193832722 (mod 309237645312), clock 35, endpoint 6556637 + 10460353203 z. -/
def route19 : Chain :=
  ⟨⟨193832722, 309237645312⟩, 35, [], 35⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193832722 309237645312 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5459 (mod 8388608): B = 201242386 (mod 309237645312), clock 35, endpoint 6807278 + 10460353203 z. -/
def route20 : Chain :=
  ⟨⟨201242386, 309237645312⟩, 35, [], 35⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201242386 309237645312 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5463 (mod 8388608): B = 201389842 (mod 309237645312), clock 35, endpoint 20436797 + 31381059609 z. -/
def route21 : Chain :=
  ⟨⟨201389842, 309237645312⟩, 35, [], 35⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201389842 309237645312 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5477 (mod 8388608): B = 201905938 (mod 309237645312), clock 35, endpoint 6829724 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨201905938, 309237645312⟩, 35, [], 35⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201905938 309237645312 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5542 (mod 8388608): B = 204302098 (mod 309237645312), clock 35, endpoint 6910778 + 10460353203 z. -/
def route23 : Chain :=
  ⟨⟨204302098, 309237645312⟩, 35, [], 35⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204302098 309237645312 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5550 (mod 8388608): B = 204597010 (mod 309237645312), clock 35, endpoint 2306918 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨204597010, 309237645312⟩, 35, [], 35⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204597010 309237645312 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5894 (mod 8388608): B = 217278226 (mod 309237645312), clock 35, endpoint 816635 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨217278226, 309237645312⟩, 35, [], 35⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217278226 309237645312 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6008 (mod 8388608): B = 221480722 (mod 309237645312), clock 35, endpoint 832430 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨221480722, 309237645312⟩, 35, [], 35⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221480722 309237645312 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6133 (mod 8388608): B = 226088722 (mod 309237645312), clock 35, endpoint 283250 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨226088722, 309237645312⟩, 35, [], 35⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226088722 309237645312 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6267 (mod 8388608): B = 231028498 (mod 309237645312), clock 35, endpoint 2604944 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨231028498, 309237645312⟩, 35, [], 35⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231028498 309237645312 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6831 (mod 8388608): B = 251819794 (mod 309237645312), clock 35, endpoint 76663100 + 94143178827 z. -/
def route29 : Chain :=
  ⟨⟨251819794, 309237645312⟩, 35, [], 35⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251819794 309237645312 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6881 (mod 8388608): B = 253662994 (mod 309237645312), clock 35, endpoint 25741415 + 31381059609 z. -/
def route30 : Chain :=
  ⟨⟨253662994, 309237645312⟩, 35, [], 35⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253662994 309237645312 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7291 (mod 8388608): B = 268777234 (mod 309237645312), clock 35, endpoint 9091730 + 10460353203 z. -/
def route31 : Chain :=
  ⟨⟨268777234, 309237645312⟩, 35, [], 35⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268777234 309237645312 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7626 (mod 8388608): B = 281126674 (mod 309237645312), clock 35, endpoint 9509465 + 10460353203 z. -/
def route32 : Chain :=
  ⟨⟨281126674, 309237645312⟩, 35, [], 35⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281126674 309237645312 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7822 (mod 8388608): B = 288352018 (mod 309237645312), clock 35, endpoint 1083764 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨288352018, 309237645312⟩, 35, [], 35⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288352018 309237645312 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7831 (mod 8388608): B = 288683794 (mod 309237645312), clock 35, endpoint 29295281 + 31381059609 z. -/
def route34 : Chain :=
  ⟨⟨288683794, 309237645312⟩, 35, [], 35⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288683794 309237645312 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8046 (mod 8388608): B = 296609554 (mod 309237645312), clock 35, endpoint 10033193 + 10460353203 z. -/
def route35 : Chain :=
  ⟨⟨296609554, 309237645312⟩, 35, [], 35⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296609554 309237645312 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8081 (mod 8388608): B = 297899794 (mod 309237645312), clock 35, endpoint 3358946 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨297899794, 309237645312⟩, 35, [], 35⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297899794 309237645312 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9284 (mod 8388608): B = 342247186 (mod 309237645312), clock 35, endpoint 11576945 + 10460353203 z. -/
def route37 : Chain :=
  ⟨⟨342247186, 309237645312⟩, 35, [], 35⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342247186 309237645312 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 9857 (mod 8388608): B = 363370258 (mod 309237645312), clock 35, endpoint 4097153 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨363370258, 309237645312⟩, 35, [], 35⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363370258 309237645312 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 9956 (mod 8388608): B = 367019794 (mod 309237645312), clock 35, endpoint 12414908 + 10460353203 z. -/
def route39 : Chain :=
  ⟨⟨367019794, 309237645312⟩, 35, [], 35⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367019794 309237645312 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 9989 (mod 8388608): B = 368236306 (mod 309237645312), clock 35, endpoint 37368173 + 31381059609 z. -/
def route40 : Chain :=
  ⟨⟨368236306, 309237645312⟩, 35, [], 35⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368236306 309237645312 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 10172 (mod 8388608): B = 374982418 (mod 309237645312), clock 35, endpoint 4228085 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨374982418, 309237645312⟩, 35, [], 35⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374982418 309237645312 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 10195 (mod 8388608): B = 375830290 (mod 309237645312), clock 35, endpoint 12712934 + 10460353203 z. -/
def route42 : Chain :=
  ⟨⟨375830290, 309237645312⟩, 35, [], 35⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375830290 309237645312 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 10205 (mod 8388608): B = 376198930 (mod 309237645312), clock 35, endpoint 38176211 + 31381059609 z. -/
def route43 : Chain :=
  ⟨⟨376198930, 309237645312⟩, 35, [], 35⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376198930 309237645312 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 10315 (mod 8388608): B = 380253970 (mod 309237645312), clock 35, endpoint 1429175 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨380253970, 309237645312⟩, 35, [], 35⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380253970 309237645312 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 10549 (mod 8388608): B = 388880146 (mod 309237645312), clock 35, endpoint 39463085 + 31381059609 z. -/
def route45 : Chain :=
  ⟨⟨388880146, 309237645312⟩, 35, [], 35⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388880146 309237645312 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 10617 (mod 8388608): B = 391386898 (mod 309237645312), clock 35, endpoint 490340 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨391386898, 309237645312⟩, 35, [], 35⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391386898 309237645312 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10619 (mod 8388608): B = 391460626 (mod 309237645312), clock 35, endpoint 1471295 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨391460626, 309237645312⟩, 35, [], 35⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391460626 309237645312 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10693 (mod 8388608): B = 394188562 (mod 309237645312), clock 35, endpoint 1080047945 + 847288609443 z. -/
def route48 : Chain :=
  ⟨⟨394188562, 309237645312⟩, 35, [], 35⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394188562 309237645312 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10797 (mod 8388608): B = 398022418 (mod 309237645312), clock 35, endpoint 40390832 + 31381059609 z. -/
def route49 : Chain :=
  ⟨⟨398022418, 309237645312⟩, 35, [], 35⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398022418 309237645312 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 10805 (mod 8388608): B = 398317330 (mod 309237645312), clock 35, endpoint 13473587 + 10460353203 z. -/
def route50 : Chain :=
  ⟨⟨398317330, 309237645312⟩, 35, [], 35⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398317330 309237645312 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 10840 (mod 8388608): B = 399607570 (mod 309237645312), clock 35, endpoint 4505744 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨399607570, 309237645312⟩, 35, [], 35⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399607570 309237645312 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11070 (mod 8388608): B = 408086290 (mod 309237645312), clock 35, endpoint 1533782 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨408086290, 309237645312⟩, 35, [], 35⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408086290 309237645312 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 11141 (mod 8388608): B = 410703634 (mod 309237645312), clock 35, endpoint 41677706 + 31381059609 z. -/
def route53 : Chain :=
  ⟨⟨410703634, 309237645312⟩, 35, [], 35⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410703634 309237645312 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 11379 (mod 8388608): B = 419477266 (mod 309237645312), clock 35, endpoint 14189348 + 10460353203 z. -/
def route54 : Chain :=
  ⟨⟨419477266, 309237645312⟩, 35, [], 35⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419477266 309237645312 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 11412 (mod 8388608): B = 420693778 (mod 309237645312), clock 35, endpoint 1581167 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨420693778, 309237645312⟩, 35, [], 35⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420693778 309237645312 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 11416 (mod 8388608): B = 420841234 (mod 309237645312), clock 35, endpoint 42706460 + 31381059609 z. -/
def route56 : Chain :=
  ⟨⟨420841234, 309237645312⟩, 35, [], 35⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420841234 309237645312 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 11454 (mod 8388608): B = 422242066 (mod 309237645312), clock 35, endpoint 42848615 + 31381059609 z. -/
def route57 : Chain :=
  ⟨⟨422242066, 309237645312⟩, 35, [], 35⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422242066 309237645312 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 11560 (mod 8388608): B = 426149650 (mod 309237645312), clock 35, endpoint 14415050 + 10460353203 z. -/
def route58 : Chain :=
  ⟨⟨426149650, 309237645312⟩, 35, [], 35⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426149650 309237645312 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 11568 (mod 8388608): B = 426444562 (mod 309237645312), clock 35, endpoint 43275080 + 31381059609 z. -/
def route59 : Chain :=
  ⟨⟨426444562, 309237645312⟩, 35, [], 35⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426444562 309237645312 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 11695 (mod 8388608): B = 431126290 (mod 309237645312), clock 35, endpoint 43750172 + 31381059609 z. -/
def route60 : Chain :=
  ⟨⟨431126290, 309237645312⟩, 35, [], 35⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431126290 309237645312 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 12109 (mod 8388608): B = 446387986 (mod 309237645312), clock 35, endpoint 45298910 + 31381059609 z. -/
def route61 : Chain :=
  ⟨⟨446387986, 309237645312⟩, 35, [], 35⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446387986 309237645312 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 12133 (mod 8388608): B = 447272722 (mod 309237645312), clock 35, endpoint 45388694 + 31381059609 z. -/
def route62 : Chain :=
  ⟨⟨447272722, 309237645312⟩, 35, [], 35⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447272722 309237645312 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 12779 (mod 8388608): B = 471086866 (mod 309237645312), clock 35, endpoint 5311703 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨471086866, 309237645312⟩, 35, [], 35⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471086866 309237645312 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 12780 (mod 8388608): B = 471123730 (mod 309237645312), clock 35, endpoint 1770707 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨471123730, 309237645312⟩, 35, [], 35⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471123730 309237645312 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 12878 (mod 8388608): B = 474736402 (mod 309237645312), clock 35, endpoint 16058558 + 10460353203 z. -/
def route65 : Chain :=
  ⟨⟨474736402, 309237645312⟩, 35, [], 35⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474736402 309237645312 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 12894 (mod 8388608): B = 475326226 (mod 309237645312), clock 35, endpoint 1786502 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨475326226, 309237645312⟩, 35, [], 35⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475326226 309237645312 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 13150 (mod 8388608): B = 484763410 (mod 309237645312), clock 35, endpoint 1821971 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨484763410, 309237645312⟩, 35, [], 35⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484763410 309237645312 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 13273 (mod 8388608): B = 489297682 (mod 309237645312), clock 35, endpoint 5517038 + 3486784401 z. -/
def route68 : Chain :=
  ⟨⟨489297682, 309237645312⟩, 35, [], 35⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489297682 309237645312 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 13278 (mod 8388608): B = 489482002 (mod 309237645312), clock 35, endpoint 5519117 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨489482002, 309237645312⟩, 35, [], 35⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489482002 309237645312 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 13333 (mod 8388608): B = 491509522 (mod 309237645312), clock 35, endpoint 5541977 + 3486784401 z. -/
def route70 : Chain :=
  ⟨⟨491509522, 309237645312⟩, 35, [], 35⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491509522 309237645312 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 13681 (mod 8388608): B = 504338194 (mod 309237645312), clock 35, endpoint 460616645 + 282429536481 z. -/
def route71 : Chain :=
  ⟨⟨504338194, 309237645312⟩, 35, [], 35⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504338194 309237645312 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 13762 (mod 8388608): B = 507324178 (mod 309237645312), clock 35, endpoint 154447922 + 94143178827 z. -/
def route72 : Chain :=
  ⟨⟨507324178, 309237645312⟩, 35, [], 35⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507324178 309237645312 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 13823 (mod 8388608): B = 509572882 (mod 309237645312), clock 35, endpoint 17236946 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨509572882, 309237645312⟩, 35, [], 35⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509572882 309237645312 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 14133 (mod 8388608): B = 521000722 (mod 309237645312), clock 35, endpoint 52870520 + 31381059609 z. -/
def route74 : Chain :=
  ⟨⟨521000722, 309237645312⟩, 35, [], 35⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521000722 309237645312 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 14202 (mod 8388608): B = 523544338 (mod 309237645312), clock 35, endpoint 5903183 + 3486784401 z. -/
def route75 : Chain :=
  ⟨⟨523544338, 309237645312⟩, 35, [], 35⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523544338 309237645312 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 14377 (mod 8388608): B = 529995538 (mod 309237645312), clock 35, endpoint 17927768 + 10460353203 z. -/
def route76 : Chain :=
  ⟨⟨529995538, 309237645312⟩, 35, [], 35⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529995538 309237645312 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 14683 (mod 8388608): B = 541275922 (mod 309237645312), clock 35, endpoint 18309341 + 10460353203 z. -/
def route77 : Chain :=
  ⟨⟨541275922, 309237645312⟩, 35, [], 35⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541275922 309237645312 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 14730 (mod 8388608): B = 543008530 (mod 309237645312), clock 35, endpoint 18367949 + 10460353203 z. -/
def route78 : Chain :=
  ⟨⟨543008530, 309237645312⟩, 35, [], 35⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543008530 309237645312 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 14963 (mod 8388608): B = 551597842 (mod 309237645312), clock 35, endpoint 18658493 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨551597842, 309237645312⟩, 35, [], 35⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551597842 309237645312 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 15071 (mod 8388608): B = 555579154 (mod 309237645312), clock 35, endpoint 6264389 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨555579154, 309237645312⟩, 35, [], 35⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555579154 309237645312 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 15147 (mod 8388608): B = 558380818 (mod 309237645312), clock 35, endpoint 6295979 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨558380818, 309237645312⟩, 35, [], 35⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558380818 309237645312 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 15614 (mod 8388608): B = 575596306 (mod 309237645312), clock 35, endpoint 6490091 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨575596306, 309237645312⟩, 35, [], 35⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575596306 309237645312 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 15847 (mod 8388608): B = 584185618 (mod 309237645312), clock 35, endpoint 6586940 + 3486784401 z. -/
def route83 : Chain :=
  ⟨⟨584185618, 309237645312⟩, 35, [], 35⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584185618 309237645312 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 15874 (mod 8388608): B = 585180946 (mod 309237645312), clock 35, endpoint 59383451 + 31381059609 z. -/
def route84 : Chain :=
  ⟨⟨585180946, 309237645312⟩, 35, [], 35⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585180946 309237645312 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 15943 (mod 8388608): B = 587724562 (mod 309237645312), clock 35, endpoint 19880525 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨587724562, 309237645312⟩, 35, [], 35⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587724562 309237645312 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 16095 (mod 8388608): B = 593327890 (mod 309237645312), clock 35, endpoint 20070065 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨593327890, 309237645312⟩, 35, [], 35⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593327890 309237645312 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 16108 (mod 8388608): B = 593807122 (mod 309237645312), clock 35, endpoint 6695426 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨593807122, 309237645312⟩, 35, [], 35⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593807122 309237645312 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 16125 (mod 8388608): B = 594433810 (mod 309237645312), clock 35, endpoint 60322421 + 31381059609 z. -/
def route88 : Chain :=
  ⟨⟨594433810, 309237645312⟩, 35, [], 35⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594433810 309237645312 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 16133 (mod 8388608): B = 594728722 (mod 309237645312), clock 35, endpoint 20117450 + 10460353203 z. -/
def route89 : Chain :=
  ⟨⟨594728722, 309237645312⟩, 35, [], 35⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594728722 309237645312 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 16179 (mod 8388608): B = 596424466 (mod 309237645312), clock 35, endpoint 6724937 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨596424466, 309237645312⟩, 35, [], 35⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596424466 309237645312 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 16459 (mod 8388608): B = 606746386 (mod 309237645312), clock 35, endpoint 184715660 + 94143178827 z. -/
def route91 : Chain :=
  ⟨⟨606746386, 309237645312⟩, 35, [], 35⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606746386 309237645312 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 17089 (mod 8388608): B = 629970706 (mod 309237645312), clock 35, endpoint 21309554 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨629970706, 309237645312⟩, 35, [], 35⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629970706 309237645312 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 17219 (mod 8388608): B = 634763026 (mod 309237645312), clock 35, endpoint 21471662 + 10460353203 z. -/
def route93 : Chain :=
  ⟨⟨634763026, 309237645312⟩, 35, [], 35⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634763026 309237645312 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 17577 (mod 8388608): B = 647960338 (mod 309237645312), clock 35, endpoint 65754227 + 31381059609 z. -/
def route94 : Chain :=
  ⟨⟨647960338, 309237645312⟩, 35, [], 35⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 647960338 309237645312 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 17615 (mod 8388608): B = 649361170 (mod 309237645312), clock 35, endpoint 65896382 + 31381059609 z. -/
def route95 : Chain :=
  ⟨⟨649361170, 309237645312⟩, 35, [], 35⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649361170 309237645312 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 17768 (mod 8388608): B = 655001362 (mod 309237645312), clock 35, endpoint 199406225 + 94143178827 z. -/
def route96 : Chain :=
  ⟨⟨655001362, 309237645312⟩, 35, [], 35⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 655001362 309237645312 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 17835 (mod 8388608): B = 657471250 (mod 309237645312), clock 35, endpoint 200158148 + 94143178827 z. -/
def route97 : Chain :=
  ⟨⟨657471250, 309237645312⟩, 35, [], 35⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657471250 309237645312 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 17853 (mod 8388608): B = 658134802 (mod 309237645312), clock 35, endpoint 22262240 + 10460353203 z. -/
def route98 : Chain :=
  ⟨⟨658134802, 309237645312⟩, 35, [], 35⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658134802 309237645312 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 17901 (mod 8388608): B = 659904274 (mod 309237645312), clock 35, endpoint 66966284 + 31381059609 z. -/
def route99 : Chain :=
  ⟨⟨659904274, 309237645312⟩, 35, [], 35⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659904274 309237645312 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 17947 (mod 8388608): B = 661600018 (mod 309237645312), clock 35, endpoint 22379456 + 10460353203 z. -/
def route100 : Chain :=
  ⟨⟨661600018, 309237645312⟩, 35, [], 35⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661600018 309237645312 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 18069 (mod 8388608): B = 666097426 (mod 309237645312), clock 35, endpoint 7510529 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨666097426, 309237645312⟩, 35, [], 35⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666097426 309237645312 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 18070 (mod 8388608): B = 666134290 (mod 309237645312), clock 35, endpoint 2503649 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨666134290, 309237645312⟩, 35, [], 35⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666134290 309237645312 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 18207 (mod 8388608): B = 671184658 (mod 309237645312), clock 35, endpoint 68111003 + 31381059609 z. -/
def route103 : Chain :=
  ⟨⟨671184658, 309237645312⟩, 35, [], 35⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671184658 309237645312 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 18288 (mod 8388608): B = 674170642 (mod 309237645312), clock 35, endpoint 2533853 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨674170642, 309237645312⟩, 35, [], 35⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674170642 309237645312 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 18623 (mod 8388608): B = 686520082 (mod 309237645312), clock 35, endpoint 7740803 + 3486784401 z. -/
def route105 : Chain :=
  ⟨⟨686520082, 309237645312⟩, 35, [], 35⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686520082 309237645312 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 18805 (mod 8388608): B = 693229330 (mod 309237645312), clock 35, endpoint 23449358 + 10460353203 z. -/
def route106 : Chain :=
  ⟨⟨693229330, 309237645312⟩, 35, [], 35⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693229330 309237645312 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 19046 (mod 8388608): B = 702113554 (mod 309237645312), clock 35, endpoint 879626 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨702113554, 309237645312⟩, 35, [], 35⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702113554 309237645312 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 19051 (mod 8388608): B = 702297874 (mod 309237645312), clock 35, endpoint 213805001 + 94143178827 z. -/
def route108 : Chain :=
  ⟨⟨702297874, 309237645312⟩, 35, [], 35⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702297874 309237645312 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 19200 (mod 8388608): B = 707790610 (mod 309237645312), clock 35, endpoint 2660213 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨707790610, 309237645312⟩, 35, [], 35⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707790610 309237645312 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 19428 (mod 8388608): B = 716195602 (mod 309237645312), clock 35, endpoint 24226220 + 10460353203 z. -/
def route110 : Chain :=
  ⟨⟨716195602, 309237645312⟩, 35, [], 35⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716195602 309237645312 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 19705 (mod 8388608): B = 726406930 (mod 309237645312), clock 35, endpoint 24571631 + 10460353203 z. -/
def route111 : Chain :=
  ⟨⟨726406930, 309237645312⟩, 35, [], 35⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726406930 309237645312 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 19723 (mod 8388608): B = 727070482 (mod 309237645312), clock 35, endpoint 24594077 + 10460353203 z. -/
def route112 : Chain :=
  ⟨⟨727070482, 309237645312⟩, 35, [], 35⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727070482 309237645312 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 19814 (mod 8388608): B = 730425106 (mod 309237645312), clock 35, endpoint 915095 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨730425106, 309237645312⟩, 35, [], 35⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730425106 309237645312 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 19852 (mod 8388608): B = 731825938 (mod 309237645312), clock 35, endpoint 916850 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨731825938, 309237645312⟩, 35, [], 35⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731825938 309237645312 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 20297 (mod 8388608): B = 748230418 (mod 309237645312), clock 35, endpoint 25309838 + 10460353203 z. -/
def route115 : Chain :=
  ⟨⟨748230418, 309237645312⟩, 35, [], 35⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748230418 309237645312 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 20546 (mod 8388608): B = 757409554 (mod 309237645312), clock 35, endpoint 76861001 + 31381059609 z. -/
def route116 : Chain :=
  ⟨⟨757409554, 309237645312⟩, 35, [], 35⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757409554 309237645312 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 20690 (mod 8388608): B = 762717970 (mod 309237645312), clock 35, endpoint 232199075 + 94143178827 z. -/
def route117 : Chain :=
  ⟨⟨762717970, 309237645312⟩, 35, [], 35⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762717970 309237645312 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 20748 (mod 8388608): B = 764856082 (mod 309237645312), clock 35, endpoint 2874692 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨764856082, 309237645312⟩, 35, [], 35⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764856082 309237645312 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 20753 (mod 8388608): B = 765040402 (mod 309237645312), clock 35, endpoint 2875385 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨765040402, 309237645312⟩, 35, [], 35⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 765040402 309237645312 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 20819 (mod 8388608): B = 767473426 (mod 309237645312), clock 35, endpoint 2884529 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨767473426, 309237645312⟩, 35, [], 35⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767473426 309237645312 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 20823 (mod 8388608): B = 767620882 (mod 309237645312), clock 35, endpoint 77897234 + 31381059609 z. -/
def route121 : Chain :=
  ⟨⟨767620882, 309237645312⟩, 35, [], 35⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767620882 309237645312 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 20895 (mod 8388608): B = 770275090 (mod 309237645312), clock 35, endpoint 2895059 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨770275090, 309237645312⟩, 35, [], 35⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770275090 309237645312 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 21009 (mod 8388608): B = 774477586 (mod 309237645312), clock 35, endpoint 2910854 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨774477586, 309237645312⟩, 35, [], 35⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774477586 309237645312 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 21170 (mod 8388608): B = 780412690 (mod 309237645312), clock 35, endpoint 8799482 + 3486784401 z. -/
def route124 : Chain :=
  ⟨⟨780412690, 309237645312⟩, 35, [], 35⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780412690 309237645312 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 21322 (mod 8388608): B = 786016018 (mod 309237645312), clock 35, endpoint 8862662 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨786016018, 309237645312⟩, 35, [], 35⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786016018 309237645312 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 21347 (mod 8388608): B = 786937618 (mod 309237645312), clock 35, endpoint 26619158 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨786937618, 309237645312⟩, 35, [], 35⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786937618 309237645312 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 21360 (mod 8388608): B = 787416850 (mod 309237645312), clock 35, endpoint 8878457 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨787416850, 309237645312⟩, 35, [], 35⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787416850 309237645312 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 21559 (mod 8388608): B = 794752786 (mod 309237645312), clock 35, endpoint 2177564735 + 847288609443 z. -/
def route128 : Chain :=
  ⟨⟨794752786, 309237645312⟩, 35, [], 35⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794752786 309237645312 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 21711 (mod 8388608): B = 800356114 (mod 309237645312), clock 35, endpoint 243657497 + 94143178827 z. -/
def route129 : Chain :=
  ⟨⟨800356114, 309237645312⟩, 35, [], 35⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800356114 309237645312 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 21802 (mod 8388608): B = 803710738 (mod 309237645312), clock 35, endpoint 3020726 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨803710738, 309237645312⟩, 35, [], 35⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803710738 309237645312 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 21806 (mod 8388608): B = 803858194 (mod 309237645312), clock 35, endpoint 734170979 + 282429536481 z. -/
def route131 : Chain :=
  ⟨⟨803858194, 309237645312⟩, 35, [], 35⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 803858194 309237645312 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 22312 (mod 8388608): B = 822511378 (mod 309237645312), clock 35, endpoint 27822485 + 10460353203 z. -/
def route132 : Chain :=
  ⟨⟨822511378, 309237645312⟩, 35, [], 35⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 822511378 309237645312 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 22322 (mod 8388608): B = 822880018 (mod 309237645312), clock 35, endpoint 83504864 + 31381059609 z. -/
def route133 : Chain :=
  ⟨⟨822880018, 309237645312⟩, 35, [], 35⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 822880018 309237645312 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 22330 (mod 8388608): B = 823174930 (mod 309237645312), clock 35, endpoint 27844931 + 10460353203 z. -/
def route134 : Chain :=
  ⟨⟨823174930, 309237645312⟩, 35, [], 35⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823174930 309237645312 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 22379 (mod 8388608): B = 824981266 (mod 309237645312), clock 35, endpoint 27906032 + 10460353203 z. -/
def route135 : Chain :=
  ⟨⟨824981266, 309237645312⟩, 35, [], 35⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824981266 309237645312 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 22444 (mod 8388608): B = 827377426 (mod 309237645312), clock 35, endpoint 27987086 + 10460353203 z. -/
def route136 : Chain :=
  ⟨⟨827377426, 309237645312⟩, 35, [], 35⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827377426 309237645312 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 22846 (mod 8388608): B = 842196754 (mod 309237645312), clock 35, endpoint 28488368 + 10460353203 z. -/
def route137 : Chain :=
  ⟨⟨842196754, 309237645312⟩, 35, [], 35⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842196754 309237645312 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 22953 (mod 8388608): B = 846141202 (mod 309237645312), clock 35, endpoint 257596139 + 94143178827 z. -/
def route138 : Chain :=
  ⟨⟨846141202, 309237645312⟩, 35, [], 35⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846141202 309237645312 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 23354 (mod 8388608): B = 860923666 (mod 309237645312), clock 35, endpoint 786289376 + 282429536481 z. -/
def route139 : Chain :=
  ⟨⟨860923666, 309237645312⟩, 35, [], 35⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860923666 309237645312 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 23902 (mod 8388608): B = 881125138 (mod 309237645312), clock 35, endpoint 9935057 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨881125138, 309237645312⟩, 35, [], 35⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881125138 309237645312 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 23989 (mod 8388608): B = 884332306 (mod 309237645312), clock 35, endpoint 9971219 + 3486784401 z. -/
def route141 : Chain :=
  ⟨⟨884332306, 309237645312⟩, 35, [], 35⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884332306 309237645312 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 24266 (mod 8388608): B = 894543634 (mod 309237645312), clock 35, endpoint 10086356 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨894543634, 309237645312⟩, 35, [], 35⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894543634 309237645312 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 24656 (mod 8388608): B = 908920594 (mod 309237645312), clock 35, endpoint 10248464 + 3486784401 z. -/
def route143 : Chain :=
  ⟨⟨908920594, 309237645312⟩, 35, [], 35⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908920594 309237645312 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 25311 (mod 8388608): B = 933066514 (mod 309237645312), clock 35, endpoint 94686455 + 31381059609 z. -/
def route144 : Chain :=
  ⟨⟨933066514, 309237645312⟩, 35, [], 35⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933066514 309237645312 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 25803 (mod 8388608): B = 951203602 (mod 309237645312), clock 35, endpoint 10725221 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨951203602, 309237645312⟩, 35, [], 35⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951203602 309237645312 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 26094 (mod 8388608): B = 961931026 (mod 309237645312), clock 35, endpoint 292846772 + 94143178827 z. -/
def route146 : Chain :=
  ⟨⟨961931026, 309237645312⟩, 35, [], 35⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961931026 309237645312 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 26233 (mod 8388608): B = 967055122 (mod 309237645312), clock 35, endpoint 3634652 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨967055122, 309237645312⟩, 35, [], 35⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 967055122 309237645312 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 26489 (mod 8388608): B = 976492306 (mod 309237645312), clock 35, endpoint 3670121 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨976492306, 309237645312⟩, 35, [], 35⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976492306 309237645312 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 26634 (mod 8388608): B = 981837586 (mod 309237645312), clock 35, endpoint 11070632 + 3486784401 z. -/
def route149 : Chain :=
  ⟨⟨981837586, 309237645312⟩, 35, [], 35⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981837586 309237645312 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 27037 (mod 8388608): B = 996693778 (mod 309237645312), clock 35, endpoint 910289441 + 282429536481 z. -/
def route150 : Chain :=
  ⟨⟨996693778, 309237645312⟩, 35, [], 35⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996693778 309237645312 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 27248 (mod 8388608): B = 1004472082 (mod 309237645312), clock 35, endpoint 101932607 + 31381059609 z. -/
def route151 : Chain :=
  ⟨⟨1004472082, 309237645312⟩, 35, [], 35⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004472082 309237645312 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 27362 (mod 8388608): B = 1008674578 (mod 309237645312), clock 35, endpoint 102359072 + 31381059609 z. -/
def route152 : Chain :=
  ⟨⟨1008674578, 309237645312⟩, 35, [], 35⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008674578 309237645312 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 27460 (mod 8388608): B = 1012287250 (mod 309237645312), clock 35, endpoint 924531104 + 282429536481 z. -/
def route153 : Chain :=
  ⟨⟨1012287250, 309237645312⟩, 35, [], 35⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1012287250 309237645312 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 27535 (mod 8388608): B = 1015052050 (mod 309237645312), clock 35, endpoint 34335416 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨1015052050, 309237645312⟩, 35, [], 35⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015052050 309237645312 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 27544 (mod 8388608): B = 1015383826 (mod 309237645312), clock 35, endpoint 34346639 + 10460353203 z. -/
def route155 : Chain :=
  ⟨⟨1015383826, 309237645312⟩, 35, [], 35⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015383826 309237645312 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 27650 (mod 8388608): B = 1019291410 (mod 309237645312), clock 35, endpoint 103436453 + 31381059609 z. -/
def route156 : Chain :=
  ⟨⟨1019291410, 309237645312⟩, 35, [], 35⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019291410 309237645312 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 27826 (mod 8388608): B = 1025779474 (mod 309237645312), clock 35, endpoint 312284558 + 94143178827 z. -/
def route157 : Chain :=
  ⟨⟨1025779474, 309237645312⟩, 35, [], 35⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025779474 309237645312 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 28312 (mod 8388608): B = 1043695378 (mod 309237645312), clock 35, endpoint 11768105 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨1043695378, 309237645312⟩, 35, [], 35⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043695378 309237645312 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 28426 (mod 8388608): B = 1047897874 (mod 309237645312), clock 35, endpoint 11815490 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨1047897874, 309237645312⟩, 35, [], 35⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047897874 309237645312 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 28429 (mod 8388608): B = 1048008466 (mod 309237645312), clock 35, endpoint 957155609 + 282429536481 z. -/
def route160 : Chain :=
  ⟨⟨1048008466, 309237645312⟩, 35, [], 35⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048008466 309237645312 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 28548 (mod 8388608): B = 1052395282 (mod 309237645312), clock 35, endpoint 106795793 + 31381059609 z. -/
def route161 : Chain :=
  ⟨⟨1052395282, 309237645312⟩, 35, [], 35⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052395282 309237645312 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 28944 (mod 8388608): B = 1066993426 (mod 309237645312), clock 35, endpoint 4010267 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨1066993426, 309237645312⟩, 35, [], 35⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066993426 309237645312 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 29177 (mod 8388608): B = 1075582738 (mod 309237645312), clock 35, endpoint 36382943 + 10460353203 z. -/
def route163 : Chain :=
  ⟨⟨1075582738, 309237645312⟩, 35, [], 35⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075582738 309237645312 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 29258 (mod 8388608): B = 1078568722 (mod 309237645312), clock 35, endpoint 4053773 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨1078568722, 309237645312⟩, 35, [], 35⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078568722 309237645312 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 29271 (mod 8388608): B = 1079047954 (mod 309237645312), clock 35, endpoint 36500159 + 10460353203 z. -/
def route165 : Chain :=
  ⟨⟨1079047954, 309237645312⟩, 35, [], 35⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079047954 309237645312 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 29464 (mod 8388608): B = 1086162706 (mod 309237645312), clock 35, endpoint 110222471 + 31381059609 z. -/
def route166 : Chain :=
  ⟨⟨1086162706, 309237645312⟩, 35, [], 35⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086162706 309237645312 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 30013 (mod 8388608): B = 1106401042 (mod 309237645312), clock 35, endpoint 3031458230 + 847288609443 z. -/
def route167 : Chain :=
  ⟨⟨1106401042, 309237645312⟩, 35, [], 35⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106401042 309237645312 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 30079 (mod 8388608): B = 1108834066 (mod 309237645312), clock 35, endpoint 112523132 + 31381059609 z. -/
def route168 : Chain :=
  ⟨⟨1108834066, 309237645312⟩, 35, [], 35⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108834066 309237645312 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 30216 (mod 8388608): B = 1113884434 (mod 309237645312), clock 35, endpoint 37678547 + 10460353203 z. -/
def route169 : Chain :=
  ⟨⟨1113884434, 309237645312⟩, 35, [], 35⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113884434 309237645312 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 30540 (mod 8388608): B = 1125828370 (mod 309237645312), clock 35, endpoint 4231397 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨1125828370, 309237645312⟩, 35, [], 35⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125828370 309237645312 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 30542 (mod 8388608): B = 1125902098 (mod 309237645312), clock 35, endpoint 38085059 + 10460353203 z. -/
def route171 : Chain :=
  ⟨⟨1125902098, 309237645312⟩, 35, [], 35⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125902098 309237645312 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 31207 (mod 8388608): B = 1150416658 (mod 309237645312), clock 35, endpoint 12971432 + 3486784401 z. -/
def route172 : Chain :=
  ⟨⟨1150416658, 309237645312⟩, 35, [], 35⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150416658 309237645312 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 31793 (mod 8388608): B = 1172018962 (mod 309237645312), clock 35, endpoint 13215008 + 3486784401 z. -/
def route173 : Chain :=
  ⟨⟨1172018962, 309237645312⟩, 35, [], 35⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172018962 309237645312 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 31888 (mod 8388608): B = 1175521042 (mod 309237645312), clock 35, endpoint 39763487 + 10460353203 z. -/
def route174 : Chain :=
  ⟨⟨1175521042, 309237645312⟩, 35, [], 35⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175521042 309237645312 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 32016 (mod 8388608): B = 1180239634 (mod 309237645312), clock 35, endpoint 13307699 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨1180239634, 309237645312⟩, 35, [], 35⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180239634 309237645312 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 32041 (mod 8388608): B = 1181161234 (mod 309237645312), clock 35, endpoint 39954269 + 10460353203 z. -/
def route176 : Chain :=
  ⟨⟨1181161234, 309237645312⟩, 35, [], 35⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1181161234 309237645312 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 32092 (mod 8388608): B = 1183041298 (mod 309237645312), clock 35, endpoint 13339289 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨1183041298, 309237645312⟩, 35, [], 35⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183041298 309237645312 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 32117 (mod 8388608): B = 1183962898 (mod 309237645312), clock 35, endpoint 40049039 + 10460353203 z. -/
def route178 : Chain :=
  ⟨⟨1183962898, 309237645312⟩, 35, [], 35⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183962898 309237645312 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 32339 (mod 8388608): B = 1192146706 (mod 309237645312), clock 35, endpoint 120977597 + 31381059609 z. -/
def route179 : Chain :=
  ⟨⟨1192146706, 309237645312⟩, 35, [], 35⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192146706 309237645312 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 32405 (mod 8388608): B = 1194579730 (mod 309237645312), clock 35, endpoint 363673496 + 94143178827 z. -/
def route180 : Chain :=
  ⟨⟨1194579730, 309237645312⟩, 35, [], 35⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194579730 309237645312 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 32997 (mod 8388608): B = 1216403218 (mod 309237645312), clock 35, endpoint 41146373 + 10460353203 z. -/
def route181 : Chain :=
  ⟨⟨1216403218, 309237645312⟩, 35, [], 35⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216403218 309237645312 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 33771 (mod 8388608): B = 1244935954 (mod 309237645312), clock 35, endpoint 126334586 + 31381059609 z. -/
def route182 : Chain :=
  ⟨⟨1244935954, 309237645312⟩, 35, [], 35⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244935954 309237645312 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 33847 (mod 8388608): B = 1247737618 (mod 309237645312), clock 35, endpoint 126618896 + 31381059609 z. -/
def route183 : Chain :=
  ⟨⟨1247737618, 309237645312⟩, 35, [], 35⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247737618 309237645312 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 33864 (mod 8388608): B = 1248364306 (mod 309237645312), clock 35, endpoint 4691945 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨1248364306, 309237645312⟩, 35, [], 35⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248364306 309237645312 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 33977 (mod 8388608): B = 1252529938 (mod 309237645312), clock 35, endpoint 14122802 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨1252529938, 309237645312⟩, 35, [], 35⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1252529938 309237645312 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 34015 (mod 8388608): B = 1253930770 (mod 309237645312), clock 35, endpoint 14138597 + 3486784401 z. -/
def route186 : Chain :=
  ⟨⟨1253930770, 309237645312⟩, 35, [], 35⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1253930770 309237645312 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 34044 (mod 8388608): B = 1254999826 (mod 309237645312), clock 35, endpoint 4716884 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨1254999826, 309237645312⟩, 35, [], 35⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254999826 309237645312 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 34120 (mod 8388608): B = 1257801490 (mod 309237645312), clock 35, endpoint 4727414 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨1257801490, 309237645312⟩, 35, [], 35⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257801490 309237645312 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 34125 (mod 8388608): B = 1257985810 (mod 309237645312), clock 35, endpoint 382976606 + 94143178827 z. -/
def route189 : Chain :=
  ⟨⟨1257985810, 309237645312⟩, 35, [], 35⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257985810 309237645312 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 34219 (mod 8388608): B = 1261451026 (mod 309237645312), clock 35, endpoint 42670172 + 10460353203 z. -/
def route190 : Chain :=
  ⟨⟨1261451026, 309237645312⟩, 35, [], 35⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1261451026 309237645312 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 34317 (mod 8388608): B = 1265063698 (mod 309237645312), clock 35, endpoint 128377124 + 31381059609 z. -/
def route191 : Chain :=
  ⟨⟨1265063698, 309237645312⟩, 35, [], 35⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265063698 309237645312 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 34409 (mod 8388608): B = 1268455186 (mod 309237645312), clock 35, endpoint 42907097 + 10460353203 z. -/
def route192 : Chain :=
  ⟨⟨1268455186, 309237645312⟩, 35, [], 35⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1268455186 309237645312 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 34561 (mod 8388608): B = 1274058514 (mod 309237645312), clock 35, endpoint 43096637 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨1274058514, 309237645312⟩, 35, [], 35⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1274058514 309237645312 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 34724 (mod 8388608): B = 1280067346 (mod 309237645312), clock 35, endpoint 43299893 + 10460353203 z. -/
def route194 : Chain :=
  ⟨⟨1280067346, 309237645312⟩, 35, [], 35⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280067346 309237645312 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 34744 (mod 8388608): B = 1280804626 (mod 309237645312), clock 35, endpoint 43324832 + 10460353203 z. -/
def route195 : Chain :=
  ⟨⟨1280804626, 309237645312⟩, 35, [], 35⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280804626 309237645312 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 34754 (mod 8388608): B = 1281173266 (mod 309237645312), clock 35, endpoint 130011905 + 31381059609 z. -/
def route196 : Chain :=
  ⟨⟨1281173266, 309237645312⟩, 35, [], 35⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281173266 309237645312 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 34764 (mod 8388608): B = 1281541906 (mod 309237645312), clock 35, endpoint 1605548 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨1281541906, 309237645312⟩, 35, [], 35⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281541906 309237645312 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 34820 (mod 8388608): B = 1283606290 (mod 309237645312), clock 35, endpoint 390776411 + 94143178827 z. -/
def route198 : Chain :=
  ⟨⟨1283606290, 309237645312⟩, 35, [], 35⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283606290 309237645312 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 34927 (mod 8388608): B = 1287550738 (mod 309237645312), clock 35, endpoint 391977245 + 94143178827 z. -/
def route199 : Chain :=
  ⟨⟨1287550738, 309237645312⟩, 35, [], 35⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1287550738 309237645312 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 35418 (mod 8388608): B = 1305650962 (mod 309237645312), clock 35, endpoint 1635752 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨1305650962, 309237645312⟩, 35, [], 35⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1305650962 309237645312 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 35432 (mod 8388608): B = 1306167058 (mod 309237645312), clock 35, endpoint 44182748 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨1306167058, 309237645312⟩, 35, [], 35⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306167058 309237645312 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 35441 (mod 8388608): B = 1306498834 (mod 309237645312), clock 35, endpoint 44193971 + 10460353203 z. -/
def route202 : Chain :=
  ⟨⟨1306498834, 309237645312⟩, 35, [], 35⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306498834 309237645312 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 35517 (mod 8388608): B = 1309300498 (mod 309237645312), clock 35, endpoint 44288741 + 10460353203 z. -/
def route203 : Chain :=
  ⟨⟨1309300498, 309237645312⟩, 35, [], 35⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309300498 309237645312 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 35547 (mod 8388608): B = 1310406418 (mod 309237645312), clock 35, endpoint 132978449 + 31381059609 z. -/
def route204 : Chain :=
  ⟨⟨1310406418, 309237645312⟩, 35, [], 35⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1310406418 309237645312 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 35767 (mod 8388608): B = 1318516498 (mod 309237645312), clock 35, endpoint 401404349 + 94143178827 z. -/
def route205 : Chain :=
  ⟨⟨1318516498, 309237645312⟩, 35, [], 35⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318516498 309237645312 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 36052 (mod 8388608): B = 1329022738 (mod 309237645312), clock 35, endpoint 134867612 + 31381059609 z. -/
def route206 : Chain :=
  ⟨⟨1329022738, 309237645312⟩, 35, [], 35⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329022738 309237645312 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 36206 (mod 8388608): B = 1334699794 (mod 309237645312), clock 35, endpoint 135443711 + 31381059609 z. -/
def route207 : Chain :=
  ⟨⟨1334699794, 309237645312⟩, 35, [], 35⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334699794 309237645312 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 36247 (mod 8388608): B = 1336211218 (mod 309237645312), clock 35, endpoint 15066344 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨1336211218, 309237645312⟩, 35, [], 35⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336211218 309237645312 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 36254 (mod 8388608): B = 1336469266 (mod 309237645312), clock 35, endpoint 1674362 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨1336469266, 309237645312⟩, 35, [], 35⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336469266 309237645312 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 36437 (mod 8388608): B = 1343215378 (mod 309237645312), clock 35, endpoint 15145319 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨1343215378, 309237645312⟩, 35, [], 35⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343215378 309237645312 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 36689 (mod 8388608): B = 1352505106 (mod 309237645312), clock 35, endpoint 5083355 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨1352505106, 309237645312⟩, 35, [], 35⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1352505106 309237645312 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 36879 (mod 8388608): B = 1359509266 (mod 309237645312), clock 35, endpoint 5109680 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨1359509266, 309237645312⟩, 35, [], 35⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359509266 309237645312 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 37133 (mod 8388608): B = 1368872722 (mod 309237645312), clock 35, endpoint 1250203835 + 282429536481 z. -/
def route213 : Chain :=
  ⟨⟨1368872722, 309237645312⟩, 35, [], 35⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368872722 309237645312 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 37141 (mod 8388608): B = 1369167634 (mod 309237645312), clock 35, endpoint 46313822 + 10460353203 z. -/
def route214 : Chain :=
  ⟨⟨1369167634, 309237645312⟩, 35, [], 35⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369167634 309237645312 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 37192 (mod 8388608): B = 1371047698 (mod 309237645312), clock 35, endpoint 15459140 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨1371047698, 309237645312⟩, 35, [], 35⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371047698 309237645312 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 37268 (mod 8388608): B = 1373849362 (mod 309237645312), clock 35, endpoint 15490730 + 3486784401 z. -/
def route216 : Chain :=
  ⟨⟨1373849362, 309237645312⟩, 35, [], 35⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1373849362 309237645312 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 37306 (mod 8388608): B = 1375250194 (mod 309237645312), clock 35, endpoint 15506525 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨1375250194, 309237645312⟩, 35, [], 35⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375250194 309237645312 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 37358 (mod 8388608): B = 1377167122 (mod 309237645312), clock 35, endpoint 46584416 + 10460353203 z. -/
def route218 : Chain :=
  ⟨⟨1377167122, 309237645312⟩, 35, [], 35⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1377167122 309237645312 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 37407 (mod 8388608): B = 1378973458 (mod 309237645312), clock 35, endpoint 46645517 + 10460353203 z. -/
def route219 : Chain :=
  ⟨⟨1378973458, 309237645312⟩, 35, [], 35⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378973458 309237645312 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 37524 (mod 8388608): B = 1383286546 (mod 309237645312), clock 35, endpoint 11370313055 + 2541865828329 z. -/
def route220 : Chain :=
  ⟨⟨1383286546, 309237645312⟩, 35, [], 35⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1383286546 309237645312 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 37748 (mod 8388608): B = 1391544082 (mod 309237645312), clock 35, endpoint 5230082 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨1391544082, 309237645312⟩, 35, [], 35⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1391544082 309237645312 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 38014 (mod 8388608): B = 1401349906 (mod 309237645312), clock 35, endpoint 5266937 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨1401349906, 309237645312⟩, 35, [], 35⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401349906 309237645312 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 38221 (mod 8388608): B = 1408980754 (mod 309237645312), clock 35, endpoint 142981652 + 31381059609 z. -/
def route223 : Chain :=
  ⟨⟨1408980754, 309237645312⟩, 35, [], 35⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1408980754 309237645312 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 38545 (mod 8388608): B = 1420924690 (mod 309237645312), clock 35, endpoint 144193709 + 31381059609 z. -/
def route224 : Chain :=
  ⟨⟨1420924690, 309237645312⟩, 35, [], 35⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1420924690 309237645312 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 39127 (mod 8388608): B = 1442379538 (mod 309237645312), clock 35, endpoint 48790307 + 10460353203 z. -/
def route225 : Chain :=
  ⟨⟨1442379538, 309237645312⟩, 35, [], 35⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442379538 309237645312 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 39218 (mod 8388608): B = 1445734162 (mod 309237645312), clock 35, endpoint 16301261 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨1445734162, 309237645312⟩, 35, [], 35⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1445734162 309237645312 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 39267 (mod 8388608): B = 1447540498 (mod 309237645312), clock 35, endpoint 16321628 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨1447540498, 309237645312⟩, 35, [], 35⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447540498 309237645312 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 39897 (mod 8388608): B = 1470764818 (mod 309237645312), clock 35, endpoint 16583492 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨1470764818, 309237645312⟩, 35, [], 35⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1470764818 309237645312 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 39935 (mod 8388608): B = 1472165650 (mod 309237645312), clock 35, endpoint 16599287 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨1472165650, 309237645312⟩, 35, [], 35⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472165650 309237645312 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 39938 (mod 8388608): B = 1472276242 (mod 309237645312), clock 35, endpoint 49801601 + 10460353203 z. -/
def route230 : Chain :=
  ⟨⟨1472276242, 309237645312⟩, 35, [], 35⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472276242 309237645312 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 40626 (mod 8388608): B = 1497638674 (mod 309237645312), clock 35, endpoint 50659517 + 10460353203 z. -/
def route231 : Chain :=
  ⟨⟨1497638674, 309237645312⟩, 35, [], 35⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1497638674 309237645312 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 40716 (mod 8388608): B = 1500956434 (mod 309237645312), clock 35, endpoint 16923917 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨1500956434, 309237645312⟩, 35, [], 35⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500956434 309237645312 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 41304 (mod 8388608): B = 1522632466 (mod 309237645312), clock 35, endpoint 154514891 + 31381059609 z. -/
def route233 : Chain :=
  ⟨⟨1522632466, 309237645312⟩, 35, [], 35⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522632466 309237645312 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 41366 (mod 8388608): B = 1524918034 (mod 309237645312), clock 35, endpoint 51582278 + 10460353203 z. -/
def route234 : Chain :=
  ⟨⟨1524918034, 309237645312⟩, 35, [], 35⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524918034 309237645312 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 41410 (mod 8388608): B = 1526540050 (mod 309237645312), clock 35, endpoint 464734280 + 94143178827 z. -/
def route235 : Chain :=
  ⟨⟨1526540050, 309237645312⟩, 35, [], 35⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1526540050 309237645312 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 41423 (mod 8388608): B = 1527019282 (mod 309237645312), clock 35, endpoint 17217785 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨1527019282, 309237645312⟩, 35, [], 35⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1527019282 309237645312 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 41810 (mod 8388608): B = 1541285650 (mod 309237645312), clock 35, endpoint 52135931 + 10460353203 z. -/
def route237 : Chain :=
  ⟨⟨1541285650, 309237645312⟩, 35, [], 35⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541285650 309237645312 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 42002 (mod 8388608): B = 1548363538 (mod 309237645312), clock 35, endpoint 471378143 + 94143178827 z. -/
def route238 : Chain :=
  ⟨⟨1548363538, 309237645312⟩, 35, [], 35⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1548363538 309237645312 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 42689 (mod 8388608): B = 1573689106 (mod 309237645312), clock 35, endpoint 159696056 + 31381059609 z. -/
def route239 : Chain :=
  ⟨⟨1573689106, 309237645312⟩, 35, [], 35⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573689106 309237645312 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 42938 (mod 8388608): B = 1582868242 (mod 309237645312), clock 35, endpoint 481882628 + 94143178827 z. -/
def route240 : Chain :=
  ⟨⟨1582868242, 309237645312⟩, 35, [], 35⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582868242 309237645312 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 43677 (mod 8388608): B = 1610110738 (mod 309237645312), clock 35, endpoint 1470528695 + 282429536481 z. -/
def route241 : Chain :=
  ⟨⟨1610110738, 309237645312⟩, 35, [], 35⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1610110738 309237645312 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 44220 (mod 8388608): B = 1630127890 (mod 309237645312), clock 35, endpoint 18380378 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨1630127890, 309237645312⟩, 35, [], 35⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1630127890 309237645312 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 44406 (mod 8388608): B = 1636984594 (mod 309237645312), clock 35, endpoint 6152564 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨1636984594, 309237645312⟩, 35, [], 35⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1636984594 309237645312 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 44417 (mod 8388608): B = 1637390098 (mod 309237645312), clock 35, endpoint 55386785 + 10460353203 z. -/
def route244 : Chain :=
  ⟨⟨1637390098, 309237645312⟩, 35, [], 35⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1637390098 309237645312 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 44672 (mod 8388608): B = 1646790418 (mod 309237645312), clock 35, endpoint 6189419 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨1646790418, 309237645312⟩, 35, [], 35⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646790418 309237645312 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 44928 (mod 8388608): B = 1656227602 (mod 309237645312), clock 35, endpoint 6224888 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨1656227602, 309237645312⟩, 35, [], 35⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1656227602 309237645312 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 44942 (mod 8388608): B = 1656743698 (mod 309237645312), clock 35, endpoint 18680483 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨1656743698, 309237645312⟩, 35, [], 35⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1656743698 309237645312 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 45014 (mod 8388608): B = 1659397906 (mod 309237645312), clock 35, endpoint 6236804 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨1659397906, 309237645312⟩, 35, [], 35⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659397906 309237645312 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 45089 (mod 8388608): B = 1662162706 (mod 309237645312), clock 35, endpoint 18741584 + 3486784401 z. -/
def route249 : Chain :=
  ⟨⟨1662162706, 309237645312⟩, 35, [], 35⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662162706 309237645312 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 45090 (mod 8388608): B = 1662199570 (mod 309237645312), clock 35, endpoint 6247334 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨1662199570, 309237645312⟩, 35, [], 35⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662199570 309237645312 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 45304 (mod 8388608): B = 1670088466 (mod 309237645312), clock 35, endpoint 56492849 + 10460353203 z. -/
def route251 : Chain :=
  ⟨⟨1670088466, 309237645312⟩, 35, [], 35⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670088466 309237645312 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 45820 (mod 8388608): B = 1689110290 (mod 309237645312), clock 35, endpoint 514226576 + 94143178827 z. -/
def route252 : Chain :=
  ⟨⟨1689110290, 309237645312⟩, 35, [], 35⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689110290 309237645312 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 46193 (mod 8388608): B = 1702860562 (mod 309237645312), clock 35, endpoint 57601406 + 10460353203 z. -/
def route253 : Chain :=
  ⟨⟨1702860562, 309237645312⟩, 35, [], 35⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1702860562 309237645312 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 46870 (mod 8388608): B = 1727817490 (mod 309237645312), clock 35, endpoint 58445606 + 10460353203 z. -/
def route254 : Chain :=
  ⟨⟨1727817490, 309237645312⟩, 35, [], 35⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1727817490 309237645312 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 46887 (mod 8388608): B = 1728444178 (mod 309237645312), clock 35, endpoint 19488935 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨1728444178, 309237645312⟩, 35, [], 35⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728444178 309237645312 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 47077 (mod 8388608): B = 1735448338 (mod 309237645312), clock 35, endpoint 19567910 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨1735448338, 309237645312⟩, 35, [], 35⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735448338 309237645312 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 47153 (mod 8388608): B = 1738250002 (mod 309237645312), clock 35, endpoint 19599500 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨1738250002, 309237645312⟩, 35, [], 35⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1738250002 309237645312 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 47302 (mod 8388608): B = 1743742738 (mod 309237645312), clock 35, endpoint 58984301 + 10460353203 z. -/
def route258 : Chain :=
  ⟨⟨1743742738, 309237645312⟩, 35, [], 35⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743742738 309237645312 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 47316 (mod 8388608): B = 1744258834 (mod 309237645312), clock 35, endpoint 19667252 + 3486784401 z. -/
def route259 : Chain :=
  ⟨⟨1744258834, 309237645312⟩, 35, [], 35⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744258834 309237645312 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 47725 (mod 8388608): B = 1759336210 (mod 309237645312), clock 35, endpoint 178535297 + 31381059609 z. -/
def route260 : Chain :=
  ⟨⟨1759336210, 309237645312⟩, 35, [], 35⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759336210 309237645312 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 47797 (mod 8388608): B = 1761990418 (mod 309237645312), clock 35, endpoint 59601548 + 10460353203 z. -/
def route261 : Chain :=
  ⟨⟨1761990418, 309237645312⟩, 35, [], 35⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761990418 309237645312 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 47870 (mod 8388608): B = 1764681490 (mod 309237645312), clock 35, endpoint 19897526 + 3486784401 z. -/
def route262 : Chain :=
  ⟨⟨1764681490, 309237645312⟩, 35, [], 35⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1764681490 309237645312 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 47911 (mod 8388608): B = 1766192914 (mod 309237645312), clock 35, endpoint 59743703 + 10460353203 z. -/
def route263 : Chain :=
  ⟨⟨1766192914, 309237645312⟩, 35, [], 35⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766192914 309237645312 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 47949 (mod 8388608): B = 1767593746 (mod 309237645312), clock 35, endpoint 59791088 + 10460353203 z. -/
def route264 : Chain :=
  ⟨⟨1767593746, 309237645312⟩, 35, [], 35⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767593746 309237645312 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 48370 (mod 8388608): B = 1783113490 (mod 309237645312), clock 35, endpoint 180948188 + 31381059609 z. -/
def route265 : Chain :=
  ⟨⟨1783113490, 309237645312⟩, 35, [], 35⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783113490 309237645312 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 48807 (mod 8388608): B = 1799223058 (mod 309237645312), clock 35, endpoint 60860990 + 10460353203 z. -/
def route266 : Chain :=
  ⟨⟨1799223058, 309237645312⟩, 35, [], 35⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799223058 309237645312 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 48877 (mod 8388608): B = 1801803538 (mod 309237645312), clock 35, endpoint 182844830 + 31381059609 z. -/
def route267 : Chain :=
  ⟨⟨1801803538, 309237645312⟩, 35, [], 35⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801803538 309237645312 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 49111 (mod 8388608): B = 1810429714 (mod 309237645312), clock 35, endpoint 61240070 + 10460353203 z. -/
def route268 : Chain :=
  ⟨⟨1810429714, 309237645312⟩, 35, [], 35⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1810429714 309237645312 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 49745 (mod 8388608): B = 1833801490 (mod 309237645312), clock 35, endpoint 62030648 + 10460353203 z. -/
def route269 : Chain :=
  ⟨⟨1833801490, 309237645312⟩, 35, [], 35⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833801490 309237645312 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 50156 (mod 8388608): B = 1848952594 (mod 309237645312), clock 35, endpoint 20847719 + 3486784401 z. -/
def route270 : Chain :=
  ⟨⟨1848952594, 309237645312⟩, 35, [], 35⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1848952594 309237645312 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 50488 (mod 8388608): B = 1861191442 (mod 309237645312), clock 35, endpoint 566614325 + 94143178827 z. -/
def route271 : Chain :=
  ⟨⟨1861191442, 309237645312⟩, 35, [], 35⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861191442 309237645312 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 50859 (mod 8388608): B = 1874867986 (mod 309237645312), clock 35, endpoint 7046642 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨1874867986, 309237645312⟩, 35, [], 35⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1874867986 309237645312 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 50863 (mod 8388608): B = 1875015442 (mod 309237645312), clock 35, endpoint 190274285 + 31381059609 z. -/
def route273 : Chain :=
  ⟨⟨1875015442, 309237645312⟩, 35, [], 35⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1875015442 309237645312 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 51402 (mod 8388608): B = 1894885138 (mod 309237645312), clock 35, endpoint 2373959 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨1894885138, 309237645312⟩, 35, [], 35⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894885138 309237645312 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 51454 (mod 8388608): B = 1896802066 (mod 309237645312), clock 35, endpoint 64161722 + 10460353203 z. -/
def route275 : Chain :=
  ⟨⟨1896802066, 309237645312⟩, 35, [], 35⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896802066 309237645312 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 51478 (mod 8388608): B = 1897686802 (mod 309237645312), clock 35, endpoint 2377469 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨1897686802, 309237645312⟩, 35, [], 35⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897686802 309237645312 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 51501 (mod 8388608): B = 1898534674 (mod 309237645312), clock 35, endpoint 64220330 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨1898534674, 309237645312⟩, 35, [], 35⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898534674 309237645312 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 51522 (mod 8388608): B = 1899308818 (mod 309237645312), clock 35, endpoint 192739547 + 31381059609 z. -/
def route278 : Chain :=
  ⟨⟨1899308818, 309237645312⟩, 35, [], 35⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899308818 309237645312 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 51536 (mod 8388608): B = 1899824914 (mod 309237645312), clock 35, endpoint 21421325 + 3486784401 z. -/
def route279 : Chain :=
  ⟨⟨1899824914, 309237645312⟩, 35, [], 35⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899824914 309237645312 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 51741 (mod 8388608): B = 1907382034 (mod 309237645312), clock 35, endpoint 1742029256 + 282429536481 z. -/
def route280 : Chain :=
  ⟨⟨1907382034, 309237645312⟩, 35, [], 35⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907382034 309237645312 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 52114 (mod 8388608): B = 1921132306 (mod 309237645312), clock 35, endpoint 194954168 + 31381059609 z. -/
def route281 : Chain :=
  ⟨⟨1921132306, 309237645312⟩, 35, [], 35⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921132306 309237645312 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 52314 (mod 8388608): B = 1928505106 (mod 309237645312), clock 35, endpoint 2416079 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨1928505106, 309237645312⟩, 35, [], 35⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1928505106 309237645312 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 52345 (mod 8388608): B = 1929647890 (mod 309237645312), clock 35, endpoint 21757592 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨1929647890, 309237645312⟩, 35, [], 35⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929647890 309237645312 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 52497 (mod 8388608): B = 1935251218 (mod 309237645312), clock 35, endpoint 21820772 + 3486784401 z. -/
def route284 : Chain :=
  ⟨⟨1935251218, 309237645312⟩, 35, [], 35⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935251218 309237645312 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 52711 (mod 8388608): B = 1943140114 (mod 309237645312), clock 35, endpoint 7303241 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨1943140114, 309237645312⟩, 35, [], 35⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943140114 309237645312 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 52873 (mod 8388608): B = 1949112082 (mod 309237645312), clock 35, endpoint 7325687 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨1949112082, 309237645312⟩, 35, [], 35⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949112082 309237645312 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 52939 (mod 8388608): B = 1951545106 (mod 309237645312), clock 35, endpoint 7334831 + 1162261467 z. -/
def route287 : Chain :=
  ⟨⟨1951545106, 309237645312⟩, 35, [], 35⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951545106 309237645312 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 53018 (mod 8388608): B = 1954457362 (mod 309237645312), clock 35, endpoint 198335954 + 31381059609 z. -/
def route288 : Chain :=
  ⟨⟨1954457362, 309237645312⟩, 35, [], 35⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954457362 309237645312 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 53160 (mod 8388608): B = 1959692050 (mod 309237645312), clock 35, endpoint 22096352 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨1959692050, 309237645312⟩, 35, [], 35⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1959692050 309237645312 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 53846 (mod 8388608): B = 1984980754 (mod 309237645312), clock 35, endpoint 7460498 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨1984980754, 309237645312⟩, 35, [], 35⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984980754 309237645312 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 54597 (mod 8388608): B = 2012665618 (mod 309237645312), clock 35, endpoint 612728570 + 94143178827 z. -/
def route291 : Chain :=
  ⟨⟨2012665618, 309237645312⟩, 35, [], 35⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012665618 309237645312 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 54726 (mod 8388608): B = 2017421074 (mod 309237645312), clock 35, endpoint 842492 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨2017421074, 309237645312⟩, 35, [], 35⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017421074 309237645312 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 54855 (mod 8388608): B = 2022176530 (mod 309237645312), clock 35, endpoint 1846872110 + 282429536481 z. -/
def route293 : Chain :=
  ⟨⟨2022176530, 309237645312⟩, 35, [], 35⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022176530 309237645312 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 55244 (mod 8388608): B = 2036516626 (mod 309237645312), clock 35, endpoint 7654196 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨2036516626, 309237645312⟩, 35, [], 35⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036516626 309237645312 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 55327 (mod 8388608): B = 2039576338 (mod 309237645312), clock 35, endpoint 22997081 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨2039576338, 309237645312⟩, 35, [], 35⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2039576338 309237645312 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 55484 (mod 8388608): B = 2045363986 (mod 309237645312), clock 35, endpoint 23062340 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨2045363986, 309237645312⟩, 35, [], 35⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2045363986 309237645312 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 55669 (mod 8388608): B = 2052183826 (mod 309237645312), clock 35, endpoint 23139236 + 3486784401 z. -/
def route297 : Chain :=
  ⟨⟨2052183826, 309237645312⟩, 35, [], 35⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2052183826 309237645312 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 55783 (mod 8388608): B = 2056386322 (mod 309237645312), clock 35, endpoint 23186621 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨2056386322, 309237645312⟩, 35, [], 35⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2056386322 309237645312 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 56210 (mod 8388608): B = 2072127250 (mod 309237645312), clock 35, endpoint 630830855 + 94143178827 z. -/
def route299 : Chain :=
  ⟨⟨2072127250, 309237645312⟩, 35, [], 35⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072127250 309237645312 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 56849 (mod 8388608): B = 2095683346 (mod 309237645312), clock 35, endpoint 70889132 + 10460353203 z. -/
def route300 : Chain :=
  ⟨⟨2095683346, 309237645312⟩, 35, [], 35⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2095683346 309237645312 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 56966 (mod 8388608): B = 2099996434 (mod 309237645312), clock 35, endpoint 23678345 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨2099996434, 309237645312⟩, 35, [], 35⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099996434 309237645312 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 57029 (mod 8388608): B = 2102318866 (mod 309237645312), clock 35, endpoint 640022276 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨2102318866, 309237645312⟩, 35, [], 35⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2102318866 309237645312 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 57084 (mod 8388608): B = 2104346386 (mod 309237645312), clock 35, endpoint 71182172 + 10460353203 z. -/
def route303 : Chain :=
  ⟨⟨2104346386, 309237645312⟩, 35, [], 35⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2104346386 309237645312 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 57127 (mod 8388608): B = 2105931538 (mod 309237645312), clock 35, endpoint 213707369 + 31381059609 z. -/
def route304 : Chain :=
  ⟨⟨2105931538, 309237645312⟩, 35, [], 35⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2105931538 309237645312 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 57159 (mod 8388608): B = 2107111186 (mod 309237645312), clock 35, endpoint 213827078 + 31381059609 z. -/
def route305 : Chain :=
  ⟨⟨2107111186, 309237645312⟩, 35, [], 35⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107111186 309237645312 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 57326 (mod 8388608): B = 2113267474 (mod 309237645312), clock 35, endpoint 214451813 + 31381059609 z. -/
def route306 : Chain :=
  ⟨⟨2113267474, 309237645312⟩, 35, [], 35⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2113267474 309237645312 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 57695 (mod 8388608): B = 2126870290 (mod 309237645312), clock 35, endpoint 23981357 + 3486784401 z. -/
def route307 : Chain :=
  ⟨⟨2126870290, 309237645312⟩, 35, [], 35⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126870290 309237645312 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 57733 (mod 8388608): B = 2128271122 (mod 309237645312), clock 35, endpoint 23997152 + 3486784401 z. -/
def route308 : Chain :=
  ⟨⟨2128271122, 309237645312⟩, 35, [], 35⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128271122 309237645312 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 58529 (mod 8388608): B = 2157614866 (mod 309237645312), clock 35, endpoint 72984044 + 10460353203 z. -/
def route309 : Chain :=
  ⟨⟨2157614866, 309237645312⟩, 35, [], 35⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157614866 309237645312 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 58670 (mod 8388608): B = 2162812690 (mod 309237645312), clock 35, endpoint 73159868 + 10460353203 z. -/
def route310 : Chain :=
  ⟨⟨2162812690, 309237645312⟩, 35, [], 35⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162812690 309237645312 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 59015 (mod 8388608): B = 2175530770 (mod 309237645312), clock 35, endpoint 662310641 + 94143178827 z. -/
def route311 : Chain :=
  ⟨⟨2175530770, 309237645312⟩, 35, [], 35⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175530770 309237645312 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 59474 (mod 8388608): B = 2192451346 (mod 309237645312), clock 35, endpoint 74162432 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨2192451346, 309237645312⟩, 35, [], 35⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2192451346 309237645312 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 59512 (mod 8388608): B = 2193852178 (mod 309237645312), clock 35, endpoint 74209817 + 10460353203 z. -/
def route313 : Chain :=
  ⟨⟨2193852178, 309237645312⟩, 35, [], 35⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193852178 309237645312 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 59561 (mod 8388608): B = 2195658514 (mod 309237645312), clock 35, endpoint 74270918 + 10460353203 z. -/
def route314 : Chain :=
  ⟨⟨2195658514, 309237645312⟩, 35, [], 35⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2195658514 309237645312 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 59781 (mod 8388608): B = 2203768594 (mod 309237645312), clock 35, endpoint 223635755 + 31381059609 z. -/
def route315 : Chain :=
  ⟨⟨2203768594, 309237645312⟩, 35, [], 35⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2203768594 309237645312 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 60335 (mod 8388608): B = 2224191250 (mod 309237645312), clock 35, endpoint 225708221 + 31381059609 z. -/
def route316 : Chain :=
  ⟨⟨2224191250, 309237645312⟩, 35, [], 35⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224191250 309237645312 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 60466 (mod 8388608): B = 2229020434 (mod 309237645312), clock 35, endpoint 8377715 + 1162261467 z. -/
def route317 : Chain :=
  ⟨⟨2229020434, 309237645312⟩, 35, [], 35⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229020434 309237645312 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 60503 (mod 8388608): B = 2230384402 (mod 309237645312), clock 35, endpoint 25148522 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨2230384402, 309237645312⟩, 35, [], 35⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230384402 309237645312 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 60555 (mod 8388608): B = 2232301330 (mod 309237645312), clock 35, endpoint 679593665 + 94143178827 z. -/
def route319 : Chain :=
  ⟨⟨2232301330, 309237645312⟩, 35, [], 35⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232301330 309237645312 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 61026 (mod 8388608): B = 2249664274 (mod 309237645312), clock 35, endpoint 8455304 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨2249664274, 309237645312⟩, 35, [], 35⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249664274 309237645312 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 61103 (mod 8388608): B = 2252502802 (mod 309237645312), clock 35, endpoint 685743725 + 94143178827 z. -/
def route321 : Chain :=
  ⟨⟨2252502802, 309237645312⟩, 35, [], 35⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252502802 309237645312 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 61205 (mod 8388608): B = 2256262930 (mod 309237645312), clock 35, endpoint 6181995998 + 847288609443 z. -/
def route322 : Chain :=
  ⟨⟨2256262930, 309237645312⟩, 35, [], 35⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256262930 309237645312 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 61225 (mod 8388608): B = 2257000210 (mod 309237645312), clock 35, endpoint 25448627 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨2257000210, 309237645312⟩, 35, [], 35⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257000210 309237645312 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 61382 (mod 8388608): B = 2262787858 (mod 309237645312), clock 35, endpoint 25513886 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨2262787858, 309237645312⟩, 35, [], 35⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262787858 309237645312 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 61557 (mod 8388608): B = 2269239058 (mod 309237645312), clock 35, endpoint 2072516564 + 282429536481 z. -/
def route325 : Chain :=
  ⟨⟨2269239058, 309237645312⟩, 35, [], 35⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269239058 309237645312 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 61595 (mod 8388608): B = 2270639890 (mod 309237645312), clock 35, endpoint 230421773 + 31381059609 z. -/
def route326 : Chain :=
  ⟨⟨2270639890, 309237645312⟩, 35, [], 35⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2270639890 309237645312 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 61647 (mod 8388608): B = 2272556818 (mod 309237645312), clock 35, endpoint 230616299 + 31381059609 z. -/
def route327 : Chain :=
  ⟨⟨2272556818, 309237645312⟩, 35, [], 35⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272556818 309237645312 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 62093 (mod 8388608): B = 2288998162 (mod 309237645312), clock 35, endpoint 2090562716 + 282429536481 z. -/
def route328 : Chain :=
  ⟨⟨2288998162, 309237645312⟩, 35, [], 35⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2288998162 309237645312 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 62450 (mod 8388608): B = 2302158610 (mod 309237645312), clock 35, endpoint 77873420 + 10460353203 z. -/
def route329 : Chain :=
  ⟨⟨2302158610, 309237645312⟩, 35, [], 35⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302158610 309237645312 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 62871 (mod 8388608): B = 2317678354 (mod 309237645312), clock 35, endpoint 26132798 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨2317678354, 309237645312⟩, 35, [], 35⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317678354 309237645312 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 63198 (mod 8388608): B = 2329732882 (mod 309237645312), clock 35, endpoint 78806153 + 10460353203 z. -/
def route331 : Chain :=
  ⟨⟨2329732882, 309237645312⟩, 35, [], 35⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2329732882 309237645312 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 63452 (mod 8388608): B = 2339096338 (mod 309237645312), clock 35, endpoint 26374295 + 3486784401 z. -/
def route332 : Chain :=
  ⟨⟨2339096338, 309237645312⟩, 35, [], 35⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339096338 309237645312 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 63595 (mod 8388608): B = 2344367890 (mod 309237645312), clock 35, endpoint 237903599 + 31381059609 z. -/
def route333 : Chain :=
  ⟨⟨2344367890, 309237645312⟩, 35, [], 35⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344367890 309237645312 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 63601 (mod 8388608): B = 2344589074 (mod 309237645312), clock 35, endpoint 237926045 + 31381059609 z. -/
def route334 : Chain :=
  ⟨⟨2344589074, 309237645312⟩, 35, [], 35⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344589074 309237645312 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 63794 (mod 8388608): B = 2351703826 (mod 309237645312), clock 35, endpoint 26516450 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨2351703826, 309237645312⟩, 35, [], 35⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351703826 309237645312 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 63816 (mod 8388608): B = 2352514834 (mod 309237645312), clock 35, endpoint 26525594 + 3486784401 z. -/
def route336 : Chain :=
  ⟨⟨2352514834, 309237645312⟩, 35, [], 35⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352514834 309237645312 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 63857 (mod 8388608): B = 2354026258 (mod 309237645312), clock 35, endpoint 79627907 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨2354026258, 309237645312⟩, 35, [], 35⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354026258 309237645312 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 64316 (mod 8388608): B = 2370946834 (mod 309237645312), clock 35, endpoint 240600800 + 31381059609 z. -/
def route338 : Chain :=
  ⟨⟨2370946834, 309237645312⟩, 35, [], 35⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370946834 309237645312 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 64677 (mod 8388608): B = 2384254738 (mod 309237645312), clock 35, endpoint 80650424 + 10460353203 z. -/
def route339 : Chain :=
  ⟨⟨2384254738, 309237645312⟩, 35, [], 35⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384254738 309237645312 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 64813 (mod 8388608): B = 2389268242 (mod 309237645312), clock 35, endpoint 80820011 + 10460353203 z. -/
def route340 : Chain :=
  ⟨⟨2389268242, 309237645312⟩, 35, [], 35⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389268242 309237645312 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 64840 (mod 8388608): B = 2390263570 (mod 309237645312), clock 35, endpoint 80853680 + 10460353203 z. -/
def route341 : Chain :=
  ⟨⟨2390263570, 309237645312⟩, 35, [], 35⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2390263570 309237645312 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 65456 (mod 8388608): B = 2412971794 (mod 309237645312), clock 35, endpoint 27207272 + 3486784401 z. -/
def route342 : Chain :=
  ⟨⟨2412971794, 309237645312⟩, 35, [], 35⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412971794 309237645312 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 65615 (mod 8388608): B = 2418833170 (mod 309237645312), clock 35, endpoint 81820082 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨2418833170, 309237645312⟩, 35, [], 35⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418833170 309237645312 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 65701 (mod 8388608): B = 2422003474 (mod 309237645312), clock 35, endpoint 245781965 + 31381059609 z. -/
def route344 : Chain :=
  ⟨⟨2422003474, 309237645312⟩, 35, [], 35⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2422003474 309237645312 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 66001 (mod 8388608): B = 2433062674 (mod 309237645312), clock 35, endpoint 246904238 + 31381059609 z. -/
def route345 : Chain :=
  ⟨⟨2433062674, 309237645312⟩, 35, [], 35⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2433062674 309237645312 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 66007 (mod 8388608): B = 2433283858 (mod 309237645312), clock 35, endpoint 246926684 + 31381059609 z. -/
def route346 : Chain :=
  ⟨⟨2433283858, 309237645312⟩, 35, [], 35⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2433283858 309237645312 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 66106 (mod 8388608): B = 2436933394 (mod 309237645312), clock 35, endpoint 247297034 + 31381059609 z. -/
def route347 : Chain :=
  ⟨⟨2436933394, 309237645312⟩, 35, [], 35⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2436933394 309237645312 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 66430 (mod 8388608): B = 2448877330 (mod 309237645312), clock 35, endpoint 9204041 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨2448877330, 309237645312⟩, 35, [], 35⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448877330 309237645312 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 66537 (mod 8388608): B = 2452821778 (mod 309237645312), clock 35, endpoint 27656597 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨2452821778, 309237645312⟩, 35, [], 35⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452821778 309237645312 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 66582 (mod 8388608): B = 2454480658 (mod 309237645312), clock 35, endpoint 9225101 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨2454480658, 309237645312⟩, 35, [], 35⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2454480658 309237645312 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 66658 (mod 8388608): B = 2457282322 (mod 309237645312), clock 35, endpoint 9235631 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨2457282322, 309237645312⟩, 35, [], 35⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457282322 309237645312 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 66695 (mod 8388608): B = 2458646290 (mod 309237645312), clock 35, endpoint 2245503890 + 282429536481 z. -/
def route352 : Chain :=
  ⟨⟨2458646290, 309237645312⟩, 35, [], 35⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2458646290 309237645312 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 66876 (mod 8388608): B = 2465318674 (mod 309237645312), clock 35, endpoint 250177538 + 31381059609 z. -/
def route353 : Chain :=
  ⟨⟨2465318674, 309237645312⟩, 35, [], 35⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2465318674 309237645312 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 67295 (mod 8388608): B = 2480764690 (mod 309237645312), clock 35, endpoint 83914994 + 10460353203 z. -/
def route354 : Chain :=
  ⟨⟨2480764690, 309237645312⟩, 35, [], 35⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2480764690 309237645312 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 67332 (mod 8388608): B = 2482128658 (mod 309237645312), clock 35, endpoint 6800851631 + 847288609443 z. -/
def route355 : Chain :=
  ⟨⟨2482128658, 309237645312⟩, 35, [], 35⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2482128658 309237645312 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 67360 (mod 8388608): B = 2483160850 (mod 309237645312), clock 35, endpoint 83996048 + 10460353203 z. -/
def route356 : Chain :=
  ⟨⟨2483160850, 309237645312⟩, 35, [], 35⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2483160850 309237645312 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 67429 (mod 8388608): B = 2485704466 (mod 309237645312), clock 35, endpoint 84082088 + 10460353203 z. -/
def route357 : Chain :=
  ⟨⟨2485704466, 309237645312⟩, 35, [], 35⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2485704466 309237645312 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 67610 (mod 8388608): B = 2492376850 (mod 309237645312), clock 35, endpoint 84307790 + 10460353203 z. -/
def route358 : Chain :=
  ⟨⟨2492376850, 309237645312⟩, 35, [], 35⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2492376850 309237645312 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 68025 (mod 8388608): B = 2507675410 (mod 309237645312), clock 35, endpoint 28275095 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨2507675410, 309237645312⟩, 35, [], 35⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2507675410 309237645312 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 68100 (mod 8388608): B = 2510440210 (mod 309237645312), clock 35, endpoint 20635269653 + 2541865828329 z. -/
def route360 : Chain :=
  ⟨⟨2510440210, 309237645312⟩, 35, [], 35⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2510440210 309237645312 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 68177 (mod 8388608): B = 2513278738 (mod 309237645312), clock 35, endpoint 28338275 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨2513278738, 309237645312⟩, 35, [], 35⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2513278738 309237645312 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 68242 (mod 8388608): B = 2515674898 (mod 309237645312), clock 35, endpoint 765862877 + 94143178827 z. -/
def route362 : Chain :=
  ⟨⟨2515674898, 309237645312⟩, 35, [], 35⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2515674898 309237645312 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 68384 (mod 8388608): B = 2520909586 (mod 309237645312), clock 35, endpoint 255818837 + 31381059609 z. -/
def route363 : Chain :=
  ⟨⟨2520909586, 309237645312⟩, 35, [], 35⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520909586 309237645312 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 68657 (mod 8388608): B = 2530973458 (mod 309237645312), clock 35, endpoint 9512597 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨2530973458, 309237645312⟩, 35, [], 35⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530973458 309237645312 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 68890 (mod 8388608): B = 2539562770 (mod 309237645312), clock 35, endpoint 85903913 + 10460353203 z. -/
def route365 : Chain :=
  ⟨⟨2539562770, 309237645312⟩, 35, [], 35⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539562770 309237645312 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 69084 (mod 8388608): B = 2546714386 (mod 309237645312), clock 35, endpoint 28715276 + 3486784401 z. -/
def route366 : Chain :=
  ⟨⟨2546714386, 309237645312⟩, 35, [], 35⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546714386 309237645312 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 69106 (mod 8388608): B = 2547525394 (mod 309237645312), clock 35, endpoint 28724420 + 3486784401 z. -/
def route367 : Chain :=
  ⟨⟨2547525394, 309237645312⟩, 35, [], 35⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547525394 309237645312 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 69220 (mod 8388608): B = 2551727890 (mod 309237645312), clock 35, endpoint 28771805 + 3486784401 z. -/
def route368 : Chain :=
  ⟨⟨2551727890, 309237645312⟩, 35, [], 35⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551727890 309237645312 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 69250 (mod 8388608): B = 2552833810 (mod 309237645312), clock 35, endpoint 86352824 + 10460353203 z. -/
def route369 : Chain :=
  ⟨⟨2552833810, 309237645312⟩, 35, [], 35⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552833810 309237645312 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 69416 (mod 8388608): B = 2558953234 (mod 309237645312), clock 35, endpoint 2337115133 + 282429536481 z. -/
def route370 : Chain :=
  ⟨⟨2558953234, 309237645312⟩, 35, [], 35⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558953234 309237645312 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 69723 (mod 8388608): B = 2570270482 (mod 309237645312), clock 35, endpoint 260827919 + 31381059609 z. -/
def route371 : Chain :=
  ⟨⟨2570270482, 309237645312⟩, 35, [], 35⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570270482 309237645312 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 69725 (mod 8388608): B = 2570344210 (mod 309237645312), clock 35, endpoint 260835401 + 31381059609 z. -/
def route372 : Chain :=
  ⟨⟨2570344210, 309237645312⟩, 35, [], 35⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570344210 309237645312 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 69739 (mod 8388608): B = 2570860306 (mod 309237645312), clock 35, endpoint 86962592 + 10460353203 z. -/
def route373 : Chain :=
  ⟨⟨2570860306, 309237645312⟩, 35, [], 35⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570860306 309237645312 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 69796 (mod 8388608): B = 2572961554 (mod 309237645312), clock 35, endpoint 261101009 + 31381059609 z. -/
def route374 : Chain :=
  ⟨⟨2572961554, 309237645312⟩, 35, [], 35⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2572961554 309237645312 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 70160 (mod 8388608): B = 2586380050 (mod 309237645312), clock 35, endpoint 262462700 + 31381059609 z. -/
def route375 : Chain :=
  ⟨⟨2586380050, 309237645312⟩, 35, [], 35⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586380050 309237645312 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 70285 (mod 8388608): B = 2590988050 (mod 309237645312), clock 35, endpoint 262930313 + 31381059609 z. -/
def route376 : Chain :=
  ⟨⟨2590988050, 309237645312⟩, 35, [], 35⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2590988050 309237645312 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 70369 (mod 8388608): B = 2594084626 (mod 309237645312), clock 35, endpoint 87748184 + 10460353203 z. -/
def route377 : Chain :=
  ⟨⟨2594084626, 309237645312⟩, 35, [], 35⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594084626 309237645312 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 70877 (mod 8388608): B = 2612811538 (mod 309237645312), clock 35, endpoint 265144934 + 31381059609 z. -/
def route378 : Chain :=
  ⟨⟨2612811538, 309237645312⟩, 35, [], 35⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2612811538 309237645312 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 70996 (mod 8388608): B = 2617198354 (mod 309237645312), clock 35, endpoint 29510012 + 3486784401 z. -/
def route379 : Chain :=
  ⟨⟨2617198354, 309237645312⟩, 35, [], 35⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2617198354 309237645312 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 71005 (mod 8388608): B = 2617530130 (mod 309237645312), clock 35, endpoint 2390613932 + 282429536481 z. -/
def route380 : Chain :=
  ⟨⟨2617530130, 309237645312⟩, 35, [], 35⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2617530130 309237645312 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 71322 (mod 8388608): B = 2629216018 (mod 309237645312), clock 35, endpoint 29645516 + 3486784401 z. -/
def route381 : Chain :=
  ⟨⟨2629216018, 309237645312⟩, 35, [], 35⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629216018 309237645312 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 71544 (mod 8388608): B = 2637399826 (mod 309237645312), clock 35, endpoint 29737793 + 3486784401 z. -/
def route382 : Chain :=
  ⟨⟨2637399826, 309237645312⟩, 35, [], 35⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2637399826 309237645312 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 71550 (mod 8388608): B = 2637621010 (mod 309237645312), clock 35, endpoint 29740286 + 3486784401 z. -/
def route383 : Chain :=
  ⟨⟨2637621010, 309237645312⟩, 35, [], 35⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2637621010 309237645312 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 71652 (mod 8388608): B = 2641381138 (mod 309237645312), clock 35, endpoint 804132425 + 94143178827 z. -/
def route384 : Chain :=
  ⟨⟨2641381138, 309237645312⟩, 35, [], 35⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641381138 309237645312 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 71713 (mod 8388608): B = 2643629842 (mod 309237645312), clock 35, endpoint 29808038 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨2643629842, 309237645312⟩, 35, [], 35⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2643629842 309237645312 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 71729 (mod 8388608): B = 2644219666 (mod 309237645312), clock 35, endpoint 29814689 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨2644219666, 309237645312⟩, 35, [], 35⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2644219666 309237645312 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 71772 (mod 8388608): B = 2645804818 (mod 309237645312), clock 35, endpoint 29832563 + 3486784401 z. -/
def route387 : Chain :=
  ⟨⟨2645804818, 309237645312⟩, 35, [], 35⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2645804818 309237645312 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 71889 (mod 8388608): B = 2650117906 (mod 309237645312), clock 35, endpoint 268930739 + 31381059609 z. -/
def route388 : Chain :=
  ⟨⟨2650117906, 309237645312⟩, 35, [], 35⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650117906 309237645312 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 71982 (mod 8388608): B = 2653546258 (mod 309237645312), clock 35, endpoint 89759549 + 10460353203 z. -/
def route389 : Chain :=
  ⟨⟨2653546258, 309237645312⟩, 35, [], 35⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2653546258 309237645312 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 72734 (mod 8388608): B = 2681267986 (mod 309237645312), clock 35, endpoint 30232424 + 3486784401 z. -/
def route390 : Chain :=
  ⟨⟨2681267986, 309237645312⟩, 35, [], 35⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2681267986 309237645312 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 72786 (mod 8388608): B = 2683184914 (mod 309237645312), clock 35, endpoint 90762113 + 10460353203 z. -/
def route391 : Chain :=
  ⟨⟨2683184914, 309237645312⟩, 35, [], 35⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2683184914 309237645312 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 72802 (mod 8388608): B = 2683774738 (mod 309237645312), clock 35, endpoint 90782066 + 10460353203 z. -/
def route392 : Chain :=
  ⟨⟨2683774738, 309237645312⟩, 35, [], 35⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2683774738 309237645312 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 73101 (mod 8388608): B = 2694797074 (mod 309237645312), clock 35, endpoint 91154909 + 10460353203 z. -/
def route393 : Chain :=
  ⟨⟨2694797074, 309237645312⟩, 35, [], 35⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694797074 309237645312 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 74219 (mod 8388608): B = 2736011026 (mod 309237645312), clock 35, endpoint 277647068 + 31381059609 z. -/
def route394 : Chain :=
  ⟨⟨2736011026, 309237645312⟩, 35, [], 35⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2736011026 309237645312 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 74374 (mod 8388608): B = 2741724946 (mod 309237645312), clock 35, endpoint 30914102 + 3486784401 z. -/
def route395 : Chain :=
  ⟨⟨2741724946, 309237645312⟩, 35, [], 35⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741724946 309237645312 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 74533 (mod 8388608): B = 2747586322 (mod 309237645312), clock 35, endpoint 92940572 + 10460353203 z. -/
def route396 : Chain :=
  ⟨⟨2747586322, 309237645312⟩, 35, [], 35⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2747586322 309237645312 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 75087 (mod 8388608): B = 2768008978 (mod 309237645312), clock 35, endpoint 93631394 + 10460353203 z. -/
def route397 : Chain :=
  ⟨⟨2768008978, 309237645312⟩, 35, [], 35⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2768008978 309237645312 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 75133 (mod 8388608): B = 2769704722 (mod 309237645312), clock 35, endpoint 843198788 + 94143178827 z. -/
def route398 : Chain :=
  ⟨⟨2769704722, 309237645312⟩, 35, [], 35⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2769704722 309237645312 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 75297 (mod 8388608): B = 2775750418 (mod 309237645312), clock 35, endpoint 93893258 + 10460353203 z. -/
def route399 : Chain :=
  ⟨⟨2775750418, 309237645312⟩, 35, [], 35⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2775750418 309237645312 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 75365 (mod 8388608): B = 2778257170 (mod 309237645312), clock 35, endpoint 281934155 + 31381059609 z. -/
def route400 : Chain :=
  ⟨⟨2778257170, 309237645312⟩, 35, [], 35⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2778257170 309237645312 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 75488 (mod 8388608): B = 2782791442 (mod 309237645312), clock 35, endpoint 282394289 + 31381059609 z. -/
def route401 : Chain :=
  ⟨⟨2782791442, 309237645312⟩, 35, [], 35⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2782791442 309237645312 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 76058 (mod 8388608): B = 2803803922 (mod 309237645312), clock 35, endpoint 31614068 + 3486784401 z. -/
def route402 : Chain :=
  ⟨⟨2803803922, 309237645312⟩, 35, [], 35⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2803803922 309237645312 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 76309 (mod 8388608): B = 2813056786 (mod 309237645312), clock 35, endpoint 95155193 + 10460353203 z. -/
def route403 : Chain :=
  ⟨⟨2813056786, 309237645312⟩, 35, [], 35⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2813056786 309237645312 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 76416 (mod 8388608): B = 2817001234 (mod 309237645312), clock 35, endpoint 31762874 + 3486784401 z. -/
def route404 : Chain :=
  ⟨⟨2817001234, 309237645312⟩, 35, [], 35⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2817001234 309237645312 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 76597 (mod 8388608): B = 2823673618 (mod 309237645312), clock 35, endpoint 859628882 + 94143178827 z. -/
def route405 : Chain :=
  ⟨⟨2823673618, 309237645312⟩, 35, [], 35⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823673618 309237645312 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 76678 (mod 8388608): B = 2826659602 (mod 309237645312), clock 35, endpoint 10623926 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨2826659602, 309237645312⟩, 35, [], 35⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2826659602 309237645312 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 76934 (mod 8388608): B = 2836096786 (mod 309237645312), clock 35, endpoint 10659395 + 1162261467 z. -/
def route407 : Chain :=
  ⟨⟨2836096786, 309237645312⟩, 35, [], 35⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2836096786 309237645312 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 76972 (mod 8388608): B = 2837497618 (mod 309237645312), clock 35, endpoint 10664660 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨2837497618, 309237645312⟩, 35, [], 35⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2837497618 309237645312 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 77071 (mod 8388608): B = 2841147154 (mod 309237645312), clock 35, endpoint 96105386 + 10460353203 z. -/
def route409 : Chain :=
  ⟨⟨2841147154, 309237645312⟩, 35, [], 35⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2841147154 309237645312 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 77100 (mod 8388608): B = 2842216210 (mod 309237645312), clock 35, endpoint 32047184 + 3486784401 z. -/
def route410 : Chain :=
  ⟨⟨2842216210, 309237645312⟩, 35, [], 35⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842216210 309237645312 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 77200 (mod 8388608): B = 2845902610 (mod 309237645312), clock 35, endpoint 10696250 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨2845902610, 309237645312⟩, 35, [], 35⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2845902610 309237645312 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 77499 (mod 8388608): B = 2856924946 (mod 309237645312), clock 35, endpoint 10737677 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨2856924946, 309237645312⟩, 35, [], 35⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2856924946 309237645312 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 77537 (mod 8388608): B = 2858325778 (mod 309237645312), clock 35, endpoint 10742942 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨2858325778, 309237645312⟩, 35, [], 35⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2858325778 309237645312 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 77803 (mod 8388608): B = 2868131602 (mod 309237645312), clock 35, endpoint 291054503 + 31381059609 z. -/
def route414 : Chain :=
  ⟨⟨2868131602, 309237645312⟩, 35, [], 35⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2868131602 309237645312 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 77989 (mod 8388608): B = 2874988306 (mod 309237645312), clock 35, endpoint 97250105 + 10460353203 z. -/
def route415 : Chain :=
  ⟨⟨2874988306, 309237645312⟩, 35, [], 35⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2874988306 309237645312 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 78100 (mod 8388608): B = 2879080210 (mod 309237645312), clock 35, endpoint 32462840 + 3486784401 z. -/
def route416 : Chain :=
  ⟨⟨2879080210, 309237645312⟩, 35, [], 35⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2879080210 309237645312 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 78103 (mod 8388608): B = 2879190802 (mod 309237645312), clock 35, endpoint 97392260 + 10460353203 z. -/
def route417 : Chain :=
  ⟨⟨2879190802, 309237645312⟩, 35, [], 35⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2879190802 309237645312 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 78396 (mod 8388608): B = 2889991954 (mod 309237645312), clock 35, endpoint 97757624 + 10460353203 z. -/
def route418 : Chain :=
  ⟨⟨2889991954, 309237645312⟩, 35, [], 35⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2889991954 309237645312 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 78983 (mod 8388608): B = 2911631122 (mod 309237645312), clock 35, endpoint 98489594 + 10460353203 z. -/
def route419 : Chain :=
  ⟨⟨2911631122, 309237645312⟩, 35, [], 35⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911631122 309237645312 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 79159 (mod 8388608): B = 2918119186 (mod 309237645312), clock 35, endpoint 296127182 + 31381059609 z. -/
def route420 : Chain :=
  ⟨⟨2918119186, 309237645312⟩, 35, [], 35⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2918119186 309237645312 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 79579 (mod 8388608): B = 2933602066 (mod 309237645312), clock 35, endpoint 297698366 + 31381059609 z. -/
def route421 : Chain :=
  ⟨⟨2933602066, 309237645312⟩, 35, [], 35⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933602066 309237645312 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 79610 (mod 8388608): B = 2934744850 (mod 309237645312), clock 35, endpoint 33090482 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨2934744850, 309237645312⟩, 35, [], 35⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934744850 309237645312 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 79613 (mod 8388608): B = 2934855442 (mod 309237645312), clock 35, endpoint 99275186 + 10460353203 z. -/
def route423 : Chain :=
  ⟨⟨2934855442, 309237645312⟩, 35, [], 35⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934855442 309237645312 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 79765 (mod 8388608): B = 2940458770 (mod 309237645312), clock 35, endpoint 99464726 + 10460353203 z. -/
def route424 : Chain :=
  ⟨⟨2940458770, 309237645312⟩, 35, [], 35⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2940458770 309237645312 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 79854 (mod 8388608): B = 2943739666 (mod 309237645312), clock 35, endpoint 33191903 + 3486784401 z. -/
def route425 : Chain :=
  ⟨⟨2943739666, 309237645312⟩, 35, [], 35⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2943739666 309237645312 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 80139 (mod 8388608): B = 2954245906 (mod 309237645312), clock 35, endpoint 299793278 + 31381059609 z. -/
def route426 : Chain :=
  ⟨⟨2954245906, 309237645312⟩, 35, [], 35⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2954245906 309237645312 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 80587 (mod 8388608): B = 2970760978 (mod 309237645312), clock 35, endpoint 100489736 + 10460353203 z. -/
def route427 : Chain :=
  ⟨⟨2970760978, 309237645312⟩, 35, [], 35⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970760978 309237645312 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 80693 (mod 8388608): B = 2974668562 (mod 309237645312), clock 35, endpoint 301865744 + 31381059609 z. -/
def route428 : Chain :=
  ⟨⟨2974668562, 309237645312⟩, 35, [], 35⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2974668562 309237645312 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 80927 (mod 8388608): B = 2983294738 (mod 309237645312), clock 35, endpoint 100913708 + 10460353203 z. -/
def route429 : Chain :=
  ⟨⟨2983294738, 309237645312⟩, 35, [], 35⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2983294738 309237645312 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 81131 (mod 8388608): B = 2990814994 (mod 309237645312), clock 35, endpoint 303504266 + 31381059609 z. -/
def route430 : Chain :=
  ⟨⟨2990814994, 309237645312⟩, 35, [], 35⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2990814994 309237645312 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 81677 (mod 8388608): B = 3010942738 (mod 309237645312), clock 35, endpoint 916640408 + 94143178827 z. -/
def route431 : Chain :=
  ⟨⟨3010942738, 309237645312⟩, 35, [], 35⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3010942738 309237645312 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 81791 (mod 8388608): B = 3015145234 (mod 309237645312), clock 35, endpoint 917919803 + 94143178827 z. -/
def route432 : Chain :=
  ⟨⟨3015145234, 309237645312⟩, 35, [], 35⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3015145234 309237645312 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 81956 (mod 8388608): B = 3021227794 (mod 309237645312), clock 35, endpoint 3785069 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨3021227794, 309237645312⟩, 35, [], 35⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3021227794 309237645312 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 82191 (mod 8388608): B = 3029890834 (mod 309237645312), clock 35, endpoint 102489878 + 10460353203 z. -/
def route434 : Chain :=
  ⟨⟨3029890834, 309237645312⟩, 35, [], 35⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3029890834 309237645312 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 82253 (mod 8388608): B = 3032176402 (mod 309237645312), clock 35, endpoint 307701569 + 31381059609 z. -/
def route435 : Chain :=
  ⟨⟨3032176402, 309237645312⟩, 35, [], 35⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3032176402 309237645312 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 82361 (mod 8388608): B = 3036157714 (mod 309237645312), clock 35, endpoint 102701864 + 10460353203 z. -/
def route436 : Chain :=
  ⟨⟨3036157714, 309237645312⟩, 35, [], 35⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3036157714 309237645312 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 82448 (mod 8388608): B = 3039364882 (mod 309237645312), clock 35, endpoint 102810350 + 10460353203 z. -/
def route437 : Chain :=
  ⟨⟨3039364882, 309237645312⟩, 35, [], 35⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3039364882 309237645312 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 82550 (mod 8388608): B = 3043125010 (mod 309237645312), clock 35, endpoint 11437505 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨3043125010, 309237645312⟩, 35, [], 35⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3043125010 309237645312 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 82604 (mod 8388608): B = 3045115666 (mod 309237645312), clock 35, endpoint 11444987 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨3045115666, 309237645312⟩, 35, [], 35⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3045115666 309237645312 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 83169 (mod 8388608): B = 3065943826 (mod 309237645312), clock 35, endpoint 11523269 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨3065943826, 309237645312⟩, 35, [], 35⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3065943826 309237645312 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 83271 (mod 8388608): B = 3069703954 (mod 309237645312), clock 35, endpoint 311509820 + 31381059609 z. -/
def route441 : Chain :=
  ⟨⟨3069703954, 309237645312⟩, 35, [], 35⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3069703954 309237645312 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 84279 (mod 8388608): B = 3106862866 (mod 309237645312), clock 35, endpoint 2837525942 + 282429536481 z. -/
def route442 : Chain :=
  ⟨⟨3106862866, 309237645312⟩, 35, [], 35⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3106862866 309237645312 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 84309 (mod 8388608): B = 3107968786 (mod 309237645312), clock 35, endpoint 11681219 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨3107968786, 309237645312⟩, 35, [], 35⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3107968786 309237645312 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 84384 (mod 8388608): B = 3110733586 (mod 309237645312), clock 35, endpoint 35074829 + 3486784401 z. -/
def route444 : Chain :=
  ⟨⟨3110733586, 309237645312⟩, 35, [], 35⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110733586 309237645312 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 84565 (mod 8388608): B = 3117405970 (mod 309237645312), clock 35, endpoint 11716688 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨3117405970, 309237645312⟩, 35, [], 35⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117405970 309237645312 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 84878 (mod 8388608): B = 3128944402 (mod 309237645312), clock 35, endpoint 35280164 + 3486784401 z. -/
def route446 : Chain :=
  ⟨⟨3128944402, 309237645312⟩, 35, [], 35⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3128944402 309237645312 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 84954 (mod 8388608): B = 3131746066 (mod 309237645312), clock 35, endpoint 35311754 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨3131746066, 309237645312⟩, 35, [], 35⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3131746066 309237645312 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 85004 (mod 8388608): B = 3133589266 (mod 309237645312), clock 35, endpoint 3925838 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨3133589266, 309237645312⟩, 35, [], 35⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3133589266 309237645312 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 85006 (mod 8388608): B = 3133662994 (mod 309237645312), clock 35, endpoint 106000103 + 10460353203 z. -/
def route449 : Chain :=
  ⟨⟨3133662994, 309237645312⟩, 35, [], 35⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3133662994 309237645312 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 85093 (mod 8388608): B = 3136870162 (mod 309237645312), clock 35, endpoint 106108589 + 10460353203 z. -/
def route450 : Chain :=
  ⟨⟨3136870162, 309237645312⟩, 35, [], 35⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3136870162 309237645312 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 85120 (mod 8388608): B = 3137865490 (mod 309237645312), clock 35, endpoint 106142258 + 10460353203 z. -/
def route451 : Chain :=
  ⟨⟨3137865490, 309237645312⟩, 35, [], 35⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137865490 309237645312 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 85131 (mod 8388608): B = 3138270994 (mod 309237645312), clock 35, endpoint 106155974 + 10460353203 z. -/
def route452 : Chain :=
  ⟨⟨3138270994, 309237645312⟩, 35, [], 35⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3138270994 309237645312 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 85191 (mod 8388608): B = 3140482834 (mod 309237645312), clock 35, endpoint 77442246821 + 7625597484987 z. -/
def route453 : Chain :=
  ⟨⟨3140482834, 309237645312⟩, 35, [], 35⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3140482834 309237645312 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 85933 (mod 8388608): B = 3167835922 (mod 309237645312), clock 35, endpoint 964404395 + 94143178827 z. -/
def route454 : Chain :=
  ⟨⟨3167835922, 309237645312⟩, 35, [], 35⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3167835922 309237645312 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 85992 (mod 8388608): B = 3170010898 (mod 309237645312), clock 35, endpoint 321688847 + 31381059609 z. -/
def route455 : Chain :=
  ⟨⟨3170010898, 309237645312⟩, 35, [], 35⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3170010898 309237645312 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 86076 (mod 8388608): B = 3173107474 (mod 309237645312), clock 35, endpoint 107334362 + 10460353203 z. -/
def route456 : Chain :=
  ⟨⟨3173107474, 309237645312⟩, 35, [], 35⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3173107474 309237645312 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 86343 (mod 8388608): B = 3182950162 (mod 309237645312), clock 35, endpoint 969005720 + 94143178827 z. -/
def route457 : Chain :=
  ⟨⟨3182950162, 309237645312⟩, 35, [], 35⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182950162 309237645312 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 86369 (mod 8388608): B = 3183908626 (mod 309237645312), clock 35, endpoint 107699726 + 10460353203 z. -/
def route458 : Chain :=
  ⟨⟨3183908626, 309237645312⟩, 35, [], 35⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3183908626 309237645312 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 86679 (mod 8388608): B = 3195336466 (mod 309237645312), clock 35, endpoint 108086285 + 10460353203 z. -/
def route459 : Chain :=
  ⟨⟨3195336466, 309237645312⟩, 35, [], 35⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195336466 309237645312 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 86714 (mod 8388608): B = 3196626706 (mod 309237645312), clock 35, endpoint 36043310 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨3196626706, 309237645312⟩, 35, [], 35⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3196626706 309237645312 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 86861 (mod 8388608): B = 3202045714 (mod 309237645312), clock 35, endpoint 324939701 + 31381059609 z. -/
def route461 : Chain :=
  ⟨⟨3202045714, 309237645312⟩, 35, [], 35⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3202045714 309237645312 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 86934 (mod 8388608): B = 3204736786 (mod 309237645312), clock 35, endpoint 108404264 + 10460353203 z. -/
def route462 : Chain :=
  ⟨⟨3204736786, 309237645312⟩, 35, [], 35⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3204736786 309237645312 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 87302 (mod 8388608): B = 3218302738 (mod 309237645312), clock 35, endpoint 1343990 + 129140163 z. -/
def route463 : Chain :=
  ⟨⟨3218302738, 309237645312⟩, 35, [], 35⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218302738 309237645312 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 87324 (mod 8388608): B = 3219113746 (mod 309237645312), clock 35, endpoint 12098954 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨3219113746, 309237645312⟩, 35, [], 35⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3219113746 309237645312 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 87338 (mod 8388608): B = 3219629842 (mod 309237645312), clock 35, endpoint 36302681 + 3486784401 z. -/
def route465 : Chain :=
  ⟨⟨3219629842, 309237645312⟩, 35, [], 35⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3219629842 309237645312 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 87475 (mod 8388608): B = 3224680210 (mod 309237645312), clock 35, endpoint 109078874 + 10460353203 z. -/
def route466 : Chain :=
  ⟨⟨3224680210, 309237645312⟩, 35, [], 35⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3224680210 309237645312 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 87738 (mod 8388608): B = 3234375442 (mod 309237645312), clock 35, endpoint 109406828 + 10460353203 z. -/
def route467 : Chain :=
  ⟨⟨3234375442, 309237645312⟩, 35, [], 35⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234375442 309237645312 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 87768 (mod 8388608): B = 3235481362 (mod 309237645312), clock 35, endpoint 328332710 + 31381059609 z. -/
def route468 : Chain :=
  ⟨⟨3235481362, 309237645312⟩, 35, [], 35⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3235481362 309237645312 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 87776 (mod 8388608): B = 3235776274 (mod 309237645312), clock 35, endpoint 109454213 + 10460353203 z. -/
def route469 : Chain :=
  ⟨⟨3235776274, 309237645312⟩, 35, [], 35⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3235776274 309237645312 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 87896 (mod 8388608): B = 3240199954 (mod 309237645312), clock 35, endpoint 328811546 + 31381059609 z. -/
def route470 : Chain :=
  ⟨⟨3240199954, 309237645312⟩, 35, [], 35⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3240199954 309237645312 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 88036 (mod 8388608): B = 3245360914 (mod 309237645312), clock 35, endpoint 329335274 + 31381059609 z. -/
def route471 : Chain :=
  ⟨⟨3245360914, 309237645312⟩, 35, [], 35⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245360914 309237645312 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 88490 (mod 8388608): B = 3262097170 (mod 309237645312), clock 35, endpoint 36781517 + 3486784401 z. -/
def route472 : Chain :=
  ⟨⟨3262097170, 309237645312⟩, 35, [], 35⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3262097170 309237645312 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 88558 (mod 8388608): B = 3264603922 (mod 309237645312), clock 35, endpoint 110429345 + 10460353203 z. -/
def route473 : Chain :=
  ⟨⟨3264603922, 309237645312⟩, 35, [], 35⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3264603922 309237645312 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 88829 (mod 8388608): B = 3274594066 (mod 309237645312), clock 35, endpoint 2990716364 + 282429536481 z. -/
def route474 : Chain :=
  ⟨⟨3274594066, 309237645312⟩, 35, [], 35⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274594066 309237645312 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 88972 (mod 8388608): B = 3279865618 (mod 309237645312), clock 35, endpoint 36981866 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨3279865618, 309237645312⟩, 35, [], 35⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3279865618 309237645312 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 89473 (mod 8388608): B = 3298334482 (mod 309237645312), clock 35, endpoint 37190108 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨3298334482, 309237645312⟩, 35, [], 35⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3298334482 309237645312 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 89582 (mod 8388608): B = 3302352658 (mod 309237645312), clock 35, endpoint 335118728 + 31381059609 z. -/
def route477 : Chain :=
  ⟨⟨3302352658, 309237645312⟩, 35, [], 35⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3302352658 309237645312 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 89947 (mod 8388608): B = 3315808018 (mod 309237645312), clock 35, endpoint 336484160 + 31381059609 z. -/
def route478 : Chain :=
  ⟨⟨3315808018, 309237645312⟩, 35, [], 35⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3315808018 309237645312 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 90383 (mod 8388608): B = 3331880722 (mod 309237645312), clock 35, endpoint 112705067 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨3331880722, 309237645312⟩, 35, [], 35⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3331880722 309237645312 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 90899 (mod 8388608): B = 3350902546 (mod 309237645312), clock 35, endpoint 113348504 + 10460353203 z. -/
def route480 : Chain :=
  ⟨⟨3350902546, 309237645312⟩, 35, [], 35⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350902546 309237645312 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 91028 (mod 8388608): B = 3355658002 (mod 309237645312), clock 35, endpoint 12612152 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨3355658002, 309237645312⟩, 35, [], 35⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355658002 309237645312 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 91032 (mod 8388608): B = 3355805458 (mod 309237645312), clock 35, endpoint 340543055 + 31381059609 z. -/
def route482 : Chain :=
  ⟨⟨3355805458, 309237645312⟩, 35, [], 35⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355805458 309237645312 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 91496 (mod 8388608): B = 3372910354 (mod 309237645312), clock 35, endpoint 1026836507 + 94143178827 z. -/
def route483 : Chain :=
  ⟨⟨3372910354, 309237645312⟩, 35, [], 35⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3372910354 309237645312 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 91585 (mod 8388608): B = 3376191250 (mod 309237645312), clock 35, endpoint 342611777 + 31381059609 z. -/
def route484 : Chain :=
  ⟨⟨3376191250, 309237645312⟩, 35, [], 35⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3376191250 309237645312 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 92004 (mod 8388608): B = 3391637266 (mod 309237645312), clock 35, endpoint 38242136 + 3486784401 z. -/
def route485 : Chain :=
  ⟨⟨3391637266, 309237645312⟩, 35, [], 35⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3391637266 309237645312 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 92027 (mod 8388608): B = 3392485138 (mod 309237645312), clock 35, endpoint 4250189 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨3392485138, 309237645312⟩, 35, [], 35⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392485138 309237645312 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 92396 (mod 8388608): B = 3406087954 (mod 309237645312), clock 35, endpoint 12801692 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨3406087954, 309237645312⟩, 35, [], 35⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3406087954 309237645312 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 92510 (mod 8388608): B = 3410290450 (mod 309237645312), clock 35, endpoint 12817487 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨3410290450, 309237645312⟩, 35, [], 35⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410290450 309237645312 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 92614 (mod 8388608): B = 3414124306 (mod 309237645312), clock 35, endpoint 12831896 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨3414124306, 309237645312⟩, 35, [], 35⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3414124306 309237645312 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 92624 (mod 8388608): B = 3414492946 (mod 309237645312), clock 35, endpoint 12833282 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨3414492946, 309237645312⟩, 35, [], 35⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3414492946 309237645312 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 92652 (mod 8388608): B = 3415525138 (mod 309237645312), clock 35, endpoint 12837161 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨3415525138, 309237645312⟩, 35, [], 35⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3415525138 309237645312 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 92918 (mod 8388608): B = 3425330962 (mod 309237645312), clock 35, endpoint 12874016 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨3425330962, 309237645312⟩, 35, [], 35⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3425330962 309237645312 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 92928 (mod 8388608): B = 3425699602 (mod 309237645312), clock 35, endpoint 12875402 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨3425699602, 309237645312⟩, 35, [], 35⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3425699602 309237645312 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 93025 (mod 8388608): B = 3429275410 (mod 309237645312), clock 35, endpoint 38666522 + 3486784401 z. -/
def route494 : Chain :=
  ⟨⟨3429275410, 309237645312⟩, 35, [], 35⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429275410 309237645312 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 93055 (mod 8388608): B = 3430381330 (mod 309237645312), clock 35, endpoint 116036975 + 10460353203 z. -/
def route495 : Chain :=
  ⟨⟨3430381330, 309237645312⟩, 35, [], 35⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3430381330 309237645312 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 93270 (mod 8388608): B = 3438307090 (mod 309237645312), clock 35, endpoint 12922787 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨3438307090, 309237645312⟩, 35, [], 35⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3438307090 309237645312 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 93581 (mod 8388608): B = 3449771794 (mod 309237645312), clock 35, endpoint 1050235922 + 94143178827 z. -/
def route497 : Chain :=
  ⟨⟨3449771794, 309237645312⟩, 35, [], 35⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3449771794 309237645312 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 93906 (mod 8388608): B = 3461752594 (mod 309237645312), clock 35, endpoint 1053883313 + 94143178827 z. -/
def route498 : Chain :=
  ⟨⟨3461752594, 309237645312⟩, 35, [], 35⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3461752594 309237645312 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 94102 (mod 8388608): B = 3468977938 (mod 309237645312), clock 35, endpoint 4346021 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨3468977938, 309237645312⟩, 35, [], 35⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468977938 309237645312 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 94270 (mod 8388608): B = 3475171090 (mod 309237645312), clock 35, endpoint 117552044 + 10460353203 z. -/
def route500 : Chain :=
  ⟨⟨3475171090, 309237645312⟩, 35, [], 35⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475171090 309237645312 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 94801 (mod 8388608): B = 3494745874 (mod 309237645312), clock 35, endpoint 39404729 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨3494745874, 309237645312⟩, 35, [], 35⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3494745874 309237645312 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 95567 (mod 8388608): B = 3522983698 (mod 309237645312), clock 35, endpoint 1072524287 + 94143178827 z. -/
def route502 : Chain :=
  ⟨⟨3522983698, 309237645312⟩, 35, [], 35⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3522983698 309237645312 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 95708 (mod 8388608): B = 3528181522 (mod 309237645312), clock 35, endpoint 39781730 + 3486784401 z. -/
def route503 : Chain :=
  ⟨⟨3528181522, 309237645312⟩, 35, [], 35⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3528181522 309237645312 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 96114 (mod 8388608): B = 3543148306 (mod 309237645312), clock 35, endpoint 359554376 + 31381059609 z. -/
def route504 : Chain :=
  ⟨⟨3543148306, 309237645312⟩, 35, [], 35⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3543148306 309237645312 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 96251 (mod 8388608): B = 3548198674 (mod 309237645312), clock 35, endpoint 40007432 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨3548198674, 309237645312⟩, 35, [], 35⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548198674 309237645312 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 96600 (mod 8388608): B = 3561064210 (mod 309237645312), clock 35, endpoint 120457487 + 10460353203 z. -/
def route506 : Chain :=
  ⟨⟨3561064210, 309237645312⟩, 35, [], 35⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561064210 309237645312 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 96699 (mod 8388608): B = 3564713746 (mod 309237645312), clock 35, endpoint 120580937 + 10460353203 z. -/
def route507 : Chain :=
  ⟨⟨3564713746, 309237645312⟩, 35, [], 35⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3564713746 309237645312 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 96875 (mod 8388608): B = 3571201810 (mod 309237645312), clock 35, endpoint 362401211 + 31381059609 z. -/
def route508 : Chain :=
  ⟨⟨3571201810, 309237645312⟩, 35, [], 35⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571201810 309237645312 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 96954 (mod 8388608): B = 3574114066 (mod 309237645312), clock 35, endpoint 362696744 + 31381059609 z. -/
def route509 : Chain :=
  ⟨⟨3574114066, 309237645312⟩, 35, [], 35⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3574114066 309237645312 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 97306 (mod 8388608): B = 3587090194 (mod 309237645312), clock 35, endpoint 13481984 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨3587090194, 309237645312⟩, 35, [], 35⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587090194 309237645312 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 97310 (mod 8388608): B = 3587237650 (mod 309237645312), clock 35, endpoint 40447613 + 3486784401 z. -/
def route511 : Chain :=
  ⟨⟨3587237650, 309237645312⟩, 35, [], 35⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587237650 309237645312 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 97661 (mod 8388608): B = 3600176914 (mod 309237645312), clock 35, endpoint 1096024709 + 94143178827 z. -/
def route512 : Chain :=
  ⟨⟨3600176914, 309237645312⟩, 35, [], 35⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3600176914 309237645312 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 97790 (mod 8388608): B = 3604932370 (mod 309237645312), clock 35, endpoint 13549043 + 1162261467 z. -/
def route513 : Chain :=
  ⟨⟨3604932370, 309237645312⟩, 35, [], 35⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3604932370 309237645312 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 97828 (mod 8388608): B = 3606333202 (mod 309237645312), clock 35, endpoint 13554308 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨3606333202, 309237645312⟩, 35, [], 35⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3606333202 309237645312 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 97990 (mod 8388608): B = 3612305170 (mod 309237645312), clock 35, endpoint 13576754 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨3612305170, 309237645312⟩, 35, [], 35⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612305170 309237645312 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 98079 (mod 8388608): B = 3615586066 (mod 309237645312), clock 35, endpoint 122301758 + 10460353203 z. -/
def route516 : Chain :=
  ⟨⟨3615586066, 309237645312⟩, 35, [], 35⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3615586066 309237645312 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 98315 (mod 8388608): B = 3624285970 (mod 309237645312), clock 35, endpoint 40865348 + 3486784401 z. -/
def route517 : Chain :=
  ⟨⟨3624285970, 309237645312⟩, 35, [], 35⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3624285970 309237645312 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 98318 (mod 8388608): B = 3624396562 (mod 309237645312), clock 35, endpoint 122599784 + 10460353203 z. -/
def route518 : Chain :=
  ⟨⟨3624396562, 309237645312⟩, 35, [], 35⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3624396562 309237645312 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 98421 (mod 8388608): B = 3628193554 (mod 309237645312), clock 35, endpoint 122728223 + 10460353203 z. -/
def route519 : Chain :=
  ⟨⟨3628193554, 309237645312⟩, 35, [], 35⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628193554 309237645312 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 98432 (mod 8388608): B = 3628599058 (mod 309237645312), clock 35, endpoint 122741939 + 10460353203 z. -/
def route520 : Chain :=
  ⟨⟨3628599058, 309237645312⟩, 35, [], 35⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628599058 309237645312 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 98552 (mod 8388608): B = 3633022738 (mod 309237645312), clock 35, endpoint 368674724 + 31381059609 z. -/
def route521 : Chain :=
  ⟨⟨3633022738, 309237645312⟩, 35, [], 35⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3633022738 309237645312 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 98629 (mod 8388608): B = 3635861266 (mod 309237645312), clock 35, endpoint 1106888321 + 94143178827 z. -/
def route522 : Chain :=
  ⟨⟨3635861266, 309237645312⟩, 35, [], 35⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3635861266 309237645312 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 98635 (mod 8388608): B = 3636082450 (mod 309237645312), clock 35, endpoint 1106955659 + 94143178827 z. -/
def route523 : Chain :=
  ⟨⟨3636082450, 309237645312⟩, 35, [], 35⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3636082450 309237645312 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 98692 (mod 8388608): B = 3638183698 (mod 309237645312), clock 35, endpoint 369198452 + 31381059609 z. -/
def route524 : Chain :=
  ⟨⟨3638183698, 309237645312⟩, 35, [], 35⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3638183698 309237645312 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 98697 (mod 8388608): B = 3638368018 (mod 309237645312), clock 35, endpoint 13674710 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨3638368018, 309237645312⟩, 35, [], 35⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3638368018 309237645312 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 100022 (mod 8388608): B = 3687212818 (mod 309237645312), clock 35, endpoint 13858292 + 1162261467 z. -/
def route526 : Chain :=
  ⟨⟨3687212818, 309237645312⟩, 35, [], 35⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3687212818 309237645312 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 100114 (mod 8388608): B = 3690604306 (mod 309237645312), clock 35, endpoint 124839344 + 10460353203 z. -/
def route527 : Chain :=
  ⟨⟨3690604306, 309237645312⟩, 35, [], 35⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690604306 309237645312 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 100162 (mod 8388608): B = 3692373778 (mod 309237645312), clock 35, endpoint 374697596 + 31381059609 z. -/
def route528 : Chain :=
  ⟨⟨3692373778, 309237645312⟩, 35, [], 35⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3692373778 309237645312 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 100342 (mod 8388608): B = 3699009298 (mod 309237645312), clock 35, endpoint 4634210 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨3699009298, 309237645312⟩, 35, [], 35⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3699009298 309237645312 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 100625 (mod 8388608): B = 3709441810 (mod 309237645312), clock 35, endpoint 13941839 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨3709441810, 309237645312⟩, 35, [], 35⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3709441810 309237645312 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 100786 (mod 8388608): B = 3715376914 (mod 309237645312), clock 35, endpoint 41892437 + 3486784401 z. -/
def route531 : Chain :=
  ⟨⟨3715376914, 309237645312⟩, 35, [], 35⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3715376914 309237645312 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 100862 (mod 8388608): B = 3718178578 (mod 309237645312), clock 35, endpoint 41924027 + 3486784401 z. -/
def route532 : Chain :=
  ⟨⟨3718178578, 309237645312⟩, 35, [], 35⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3718178578 309237645312 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 100950 (mod 8388608): B = 3721422610 (mod 309237645312), clock 35, endpoint 4662290 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨3721422610, 309237645312⟩, 35, [], 35⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721422610 309237645312 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 100952 (mod 8388608): B = 3721496338 (mod 309237645312), clock 35, endpoint 125884307 + 10460353203 z. -/
def route534 : Chain :=
  ⟨⟨3721496338, 309237645312⟩, 35, [], 35⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721496338 309237645312 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 101699 (mod 8388608): B = 3749033746 (mod 309237645312), clock 35, endpoint 380447381 + 31381059609 z. -/
def route535 : Chain :=
  ⟨⟨3749033746, 309237645312⟩, 35, [], 35⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3749033746 309237645312 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 101890 (mod 8388608): B = 3756074770 (mod 309237645312), clock 35, endpoint 127053965 + 10460353203 z. -/
def route536 : Chain :=
  ⟨⟨3756074770, 309237645312⟩, 35, [], 35⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3756074770 309237645312 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 102215 (mod 8388608): B = 3768055570 (mod 309237645312), clock 35, endpoint 382377692 + 31381059609 z. -/
def route537 : Chain :=
  ⟨⟨3768055570, 309237645312⟩, 35, [], 35⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3768055570 309237645312 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 102243 (mod 8388608): B = 3769087762 (mod 309237645312), clock 35, endpoint 127494146 + 10460353203 z. -/
def route538 : Chain :=
  ⟨⟨3769087762, 309237645312⟩, 35, [], 35⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3769087762 309237645312 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 102462 (mod 8388608): B = 3777160978 (mod 309237645312), clock 35, endpoint 127767233 + 10460353203 z. -/
def route539 : Chain :=
  ⟨⟨3777160978, 309237645312⟩, 35, [], 35⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3777160978 309237645312 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 102888 (mod 8388608): B = 3792865042 (mod 309237645312), clock 35, endpoint 42766148 + 3486784401 z. -/
def route540 : Chain :=
  ⟨⟨3792865042, 309237645312⟩, 35, [], 35⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792865042 309237645312 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 103051 (mod 8388608): B = 3798873874 (mod 309237645312), clock 35, endpoint 42833900 + 3486784401 z. -/
def route541 : Chain :=
  ⟨⟨3798873874, 309237645312⟩, 35, [], 35⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3798873874 309237645312 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 103176 (mod 8388608): B = 3803481874 (mod 309237645312), clock 35, endpoint 42885857 + 3486784401 z. -/
def route542 : Chain :=
  ⟨⟨3803481874, 309237645312⟩, 35, [], 35⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3803481874 309237645312 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 103284 (mod 8388608): B = 3807463186 (mod 309237645312), clock 35, endpoint 42930749 + 3486784401 z. -/
def route543 : Chain :=
  ⟨⟨3807463186, 309237645312⟩, 35, [], 35⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3807463186 309237645312 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 103431 (mod 8388608): B = 3812882194 (mod 309237645312), clock 35, endpoint 42991850 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨3812882194, 309237645312⟩, 35, [], 35⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3812882194 309237645312 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 103518 (mod 8388608): B = 3816089362 (mod 309237645312), clock 35, endpoint 43028012 + 3486784401 z. -/
def route545 : Chain :=
  ⟨⟨3816089362, 309237645312⟩, 35, [], 35⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3816089362 309237645312 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 103550 (mod 8388608): B = 3817269010 (mod 309237645312), clock 35, endpoint 43041314 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨3817269010, 309237645312⟩, 35, [], 35⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3817269010 309237645312 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 103567 (mod 8388608): B = 3817895698 (mod 309237645312), clock 35, endpoint 43048379 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨3817895698, 309237645312⟩, 35, [], 35⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3817895698 309237645312 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 104535 (mod 8388608): B = 3853580050 (mod 309237645312), clock 35, endpoint 130352204 + 10460353203 z. -/
def route548 : Chain :=
  ⟨⟨3853580050, 309237645312⟩, 35, [], 35⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3853580050 309237645312 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 104898 (mod 8388608): B = 3866961682 (mod 309237645312), clock 35, endpoint 392414564 + 31381059609 z. -/
def route549 : Chain :=
  ⟨⟨3866961682, 309237645312⟩, 35, [], 35⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3866961682 309237645312 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 104974 (mod 8388608): B = 3869763346 (mod 309237645312), clock 35, endpoint 392698874 + 31381059609 z. -/
def route550 : Chain :=
  ⟨⟨3869763346, 309237645312⟩, 35, [], 35⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869763346 309237645312 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 105126 (mod 8388608): B = 3875366674 (mod 309237645312), clock 35, endpoint 393267494 + 31381059609 z. -/
def route551 : Chain :=
  ⟨⟨3875366674, 309237645312⟩, 35, [], 35⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3875366674 309237645312 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 105263 (mod 8388608): B = 3880417042 (mod 309237645312), clock 35, endpoint 393779996 + 31381059609 z. -/
def route552 : Chain :=
  ⟨⟨3880417042, 309237645312⟩, 35, [], 35⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880417042 309237645312 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 105393 (mod 8388608): B = 3885209362 (mod 309237645312), clock 35, endpoint 14602457 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨3885209362, 309237645312⟩, 35, [], 35⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3885209362 309237645312 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 105419 (mod 8388608): B = 3886167826 (mod 309237645312), clock 35, endpoint 43818176 + 3486784401 z. -/
def route554 : Chain :=
  ⟨⟨3886167826, 309237645312⟩, 35, [], 35⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886167826 309237645312 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 105457 (mod 8388608): B = 3887568658 (mod 309237645312), clock 35, endpoint 43833971 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨3887568658, 309237645312⟩, 35, [], 35⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887568658 309237645312 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 105620 (mod 8388608): B = 3893577490 (mod 309237645312), clock 35, endpoint 43901723 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨3893577490, 309237645312⟩, 35, [], 35⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3893577490 309237645312 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 105658 (mod 8388608): B = 3894978322 (mod 309237645312), clock 35, endpoint 43917518 + 3486784401 z. -/
def route557 : Chain :=
  ⟨⟨3894978322, 309237645312⟩, 35, [], 35⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894978322 309237645312 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 105786 (mod 8388608): B = 3899696914 (mod 309237645312), clock 35, endpoint 131912165 + 10460353203 z. -/
def route558 : Chain :=
  ⟨⟨3899696914, 309237645312⟩, 35, [], 35⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3899696914 309237645312 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 105796 (mod 8388608): B = 3900065554 (mod 309237645312), clock 35, endpoint 395773904 + 31381059609 z. -/
def route559 : Chain :=
  ⟨⟨3900065554, 309237645312⟩, 35, [], 35⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3900065554 309237645312 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 106105 (mod 8388608): B = 3911456530 (mod 309237645312), clock 35, endpoint 14701106 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨3911456530, 309237645312⟩, 35, [], 35⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3911456530 309237645312 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 106280 (mod 8388608): B = 3917907730 (mod 309237645312), clock 35, endpoint 132528170 + 10460353203 z. -/
def route561 : Chain :=
  ⟨⟨3917907730, 309237645312⟩, 35, [], 35⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3917907730 309237645312 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 106356 (mod 8388608): B = 3920709394 (mod 309237645312), clock 35, endpoint 132622940 + 10460353203 z. -/
def route562 : Chain :=
  ⟨⟨3920709394, 309237645312⟩, 35, [], 35⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3920709394 309237645312 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 106782 (mod 8388608): B = 3936413458 (mod 309237645312), clock 35, endpoint 44384717 + 3486784401 z. -/
def route563 : Chain :=
  ⟨⟨3936413458, 309237645312⟩, 35, [], 35⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3936413458 309237645312 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 107050 (mod 8388608): B = 3946293010 (mod 309237645312), clock 35, endpoint 14832038 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨3946293010, 309237645312⟩, 35, [], 35⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3946293010 309237645312 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 107495 (mod 8388608): B = 3962697490 (mod 309237645312), clock 35, endpoint 134043239 + 10460353203 z. -/
def route565 : Chain :=
  ⟨⟨3962697490, 309237645312⟩, 35, [], 35⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3962697490 309237645312 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 107773 (mod 8388608): B = 3972945682 (mod 309237645312), clock 35, endpoint 403169690 + 31381059609 z. -/
def route566 : Chain :=
  ⟨⟨3972945682, 309237645312⟩, 35, [], 35⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972945682 309237645312 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 107890 (mod 8388608): B = 3977258770 (mod 309237645312), clock 35, endpoint 44845265 + 3486784401 z. -/
def route567 : Chain :=
  ⟨⟨3977258770, 309237645312⟩, 35, [], 35⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3977258770 309237645312 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 107897 (mod 8388608): B = 3977516818 (mod 309237645312), clock 35, endpoint 4983131 + 387420489 z. -/
def route568 : Chain :=
  ⟨⟨3977516818, 309237645312⟩, 35, [], 35⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3977516818 309237645312 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 108422 (mod 8388608): B = 3996870418 (mod 309237645312), clock 35, endpoint 45066395 + 3486784401 z. -/
def route569 : Chain :=
  ⟨⟨3996870418, 309237645312⟩, 35, [], 35⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3996870418 309237645312 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 108895 (mod 8388608): B = 4014307090 (mod 309237645312), clock 35, endpoint 45263000 + 3486784401 z. -/
def route570 : Chain :=
  ⟨⟨4014307090, 309237645312⟩, 35, [], 35⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014307090 309237645312 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 108902 (mod 8388608): B = 4014565138 (mod 309237645312), clock 35, endpoint 15088637 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨4014565138, 309237645312⟩, 35, [], 35⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014565138 309237645312 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 109012 (mod 8388608): B = 4018620178 (mod 309237645312), clock 35, endpoint 135934895 + 10460353203 z. -/
def route572 : Chain :=
  ⟨⟨4018620178, 309237645312⟩, 35, [], 35⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4018620178 309237645312 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 109047 (mod 8388608): B = 4019910418 (mod 309237645312), clock 35, endpoint 45326180 + 3486784401 z. -/
def route573 : Chain :=
  ⟨⟨4019910418, 309237645312⟩, 35, [], 35⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4019910418 309237645312 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 109586 (mod 8388608): B = 4039780114 (mod 309237645312), clock 35, endpoint 136650656 + 10460353203 z. -/
def route574 : Chain :=
  ⟨⟨4039780114, 309237645312⟩, 35, [], 35⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4039780114 309237645312 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 109764 (mod 8388608): B = 4046341906 (mod 309237645312), clock 35, endpoint 45624206 + 3486784401 z. -/
def route575 : Chain :=
  ⟨⟨4046341906, 309237645312⟩, 35, [], 35⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4046341906 309237645312 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 110733 (mod 8388608): B = 4082063122 (mod 309237645312), clock 35, endpoint 414242795 + 31381059609 z. -/
def route576 : Chain :=
  ⟨⟨4082063122, 309237645312⟩, 35, [], 35⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4082063122 309237645312 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 110808 (mod 8388608): B = 4084827922 (mod 309237645312), clock 35, endpoint 138174455 + 10460353203 z. -/
def route577 : Chain :=
  ⟨⟨4084827922, 309237645312⟩, 35, [], 35⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084827922 309237645312 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 110962 (mod 8388608): B = 4090504978 (mod 309237645312), clock 35, endpoint 1245298394 + 94143178827 z. -/
def route578 : Chain :=
  ⟨⟨4090504978, 309237645312⟩, 35, [], 35⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4090504978 309237645312 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 111357 (mod 8388608): B = 4105066258 (mod 309237645312), clock 35, endpoint 416577125 + 31381059609 z. -/
def route579 : Chain :=
  ⟨⟨4105066258, 309237645312⟩, 35, [], 35⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4105066258 309237645312 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 111362 (mod 8388608): B = 4105250578 (mod 309237645312), clock 35, endpoint 138865277 + 10460353203 z. -/
def route580 : Chain :=
  ⟨⟨4105250578, 309237645312⟩, 35, [], 35⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4105250578 309237645312 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 111502 (mod 8388608): B = 4110411538 (mod 309237645312), clock 35, endpoint 46346618 + 3486784401 z. -/
def route581 : Chain :=
  ⟨⟨4110411538, 309237645312⟩, 35, [], 35⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4110411538 309237645312 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 111632 (mod 8388608): B = 4115203858 (mod 309237645312), clock 35, endpoint 46400654 + 3486784401 z. -/
def route582 : Chain :=
  ⟨⟨4115203858, 309237645312⟩, 35, [], 35⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4115203858 309237645312 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 111869 (mod 8388608): B = 4123940626 (mod 309237645312), clock 35, endpoint 1255477421 + 94143178827 z. -/
def route583 : Chain :=
  ⟨⟨4123940626, 309237645312⟩, 35, [], 35⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4123940626 309237645312 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 111930 (mod 8388608): B = 4126189330 (mod 309237645312), clock 35, endpoint 1256162006 + 94143178827 z. -/
def route584 : Chain :=
  ⟨⟨4126189330, 309237645312⟩, 35, [], 35⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4126189330 309237645312 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 112040 (mod 8388608): B = 4130244370 (mod 309237645312), clock 35, endpoint 419132171 + 31381059609 z. -/
def route585 : Chain :=
  ⟨⟨4130244370, 309237645312⟩, 35, [], 35⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4130244370 309237645312 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 112681 (mod 8388608): B = 4153874194 (mod 309237645312), clock 35, endpoint 3793770857 + 282429536481 z. -/
def route586 : Chain :=
  ⟨⟨4153874194, 309237645312⟩, 35, [], 35⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4153874194 309237645312 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 113023 (mod 8388608): B = 4166481682 (mod 309237645312), clock 35, endpoint 422809490 + 31381059609 z. -/
def route587 : Chain :=
  ⟨⟨4166481682, 309237645312⟩, 35, [], 35⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166481682 309237645312 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 113066 (mod 8388608): B = 4168066834 (mod 309237645312), clock 35, endpoint 46996706 + 3486784401 z. -/
def route588 : Chain :=
  ⟨⟨4168066834, 309237645312⟩, 35, [], 35⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4168066834 309237645312 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 113354 (mod 8388608): B = 4178683666 (mod 309237645312), clock 35, endpoint 47116415 + 3486784401 z. -/
def route589 : Chain :=
  ⟨⟨4178683666, 309237645312⟩, 35, [], 35⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4178683666 309237645312 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 113415 (mod 8388608): B = 4180932370 (mod 309237645312), clock 35, endpoint 141425309 + 10460353203 z. -/
def route590 : Chain :=
  ⟨⟨4180932370, 309237645312⟩, 35, [], 35⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4180932370 309237645312 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 113464 (mod 8388608): B = 4182738706 (mod 309237645312), clock 35, endpoint 1273377692 + 94143178827 z. -/
def route591 : Chain :=
  ⟨⟨4182738706, 309237645312⟩, 35, [], 35⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182738706 309237645312 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 113480 (mod 8388608): B = 4183328530 (mod 309237645312), clock 35, endpoint 15722930 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨4183328530, 309237645312⟩, 35, [], 35⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4183328530 309237645312 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 113517 (mod 8388608): B = 4184692498 (mod 309237645312), clock 35, endpoint 47184167 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨4184692498, 309237645312⟩, 35, [], 35⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184692498 309237645312 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 113593 (mod 8388608): B = 4187494162 (mod 309237645312), clock 35, endpoint 47215757 + 3486784401 z. -/
def route594 : Chain :=
  ⟨⟨4187494162, 309237645312⟩, 35, [], 35⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4187494162 309237645312 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 113854 (mod 8388608): B = 4197115666 (mod 309237645312), clock 35, endpoint 425918189 + 31381059609 z. -/
def route595 : Chain :=
  ⟨⟨4197115666, 309237645312⟩, 35, [], 35⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4197115666 309237645312 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 114008 (mod 8388608): B = 4202792722 (mod 309237645312), clock 35, endpoint 426494288 + 31381059609 z. -/
def route596 : Chain :=
  ⟨⟨4202792722, 309237645312⟩, 35, [], 35⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4202792722 309237645312 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 114261 (mod 8388608): B = 4212119314 (mod 309237645312), clock 35, endpoint 47493416 + 3486784401 z. -/
def route597 : Chain :=
  ⟨⟨4212119314, 309237645312⟩, 35, [], 35⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212119314 309237645312 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 114264 (mod 8388608): B = 4212229906 (mod 309237645312), clock 35, endpoint 142483988 + 10460353203 z. -/
def route598 : Chain :=
  ⟨⟨4212229906, 309237645312⟩, 35, [], 35⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212229906 309237645312 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 114424 (mod 8388608): B = 4218128146 (mod 309237645312), clock 35, endpoint 47561168 + 3486784401 z. -/
def route599 : Chain :=
  ⟨⟨4218128146, 309237645312⟩, 35, [], 35⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4218128146 309237645312 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 114479 (mod 8388608): B = 4220155666 (mod 309237645312), clock 35, endpoint 1284768773 + 94143178827 z. -/
def route600 : Chain :=
  ⟨⟨4220155666, 309237645312⟩, 35, [], 35⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4220155666 309237645312 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 114844 (mod 8388608): B = 4233611026 (mod 309237645312), clock 35, endpoint 5303972 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨4233611026, 309237645312⟩, 35, [], 35⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4233611026 309237645312 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 115092 (mod 8388608): B = 4242753298 (mod 309237645312), clock 35, endpoint 47838827 + 3486784401 z. -/
def route602 : Chain :=
  ⟨⟨4242753298, 309237645312⟩, 35, [], 35⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4242753298 309237645312 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 115126 (mod 8388608): B = 4244006674 (mod 309237645312), clock 35, endpoint 15950987 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨4244006674, 309237645312⟩, 35, [], 35⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244006674 309237645312 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 115630 (mod 8388608): B = 4262586130 (mod 309237645312), clock 35, endpoint 432562052 + 31381059609 z. -/
def route604 : Chain :=
  ⟨⟨4262586130, 309237645312⟩, 35, [], 35⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4262586130 309237645312 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 115668 (mod 8388608): B = 4263986962 (mod 309237645312), clock 35, endpoint 432704207 + 31381059609 z. -/
def route605 : Chain :=
  ⟨⟨4263986962, 309237645312⟩, 35, [], 35⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4263986962 309237645312 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 115687 (mod 8388608): B = 4264687378 (mod 309237645312), clock 35, endpoint 144258428 + 10460353203 z. -/
def route606 : Chain :=
  ⟨⟨4264687378, 309237645312⟩, 35, [], 35⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4264687378 309237645312 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 115783 (mod 8388608): B = 4268226322 (mod 309237645312), clock 35, endpoint 144378137 + 10460353203 z. -/
def route607 : Chain :=
  ⟨⟨4268226322, 309237645312⟩, 35, [], 35⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4268226322 309237645312 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 116326 (mod 8388608): B = 4288243474 (mod 309237645312), clock 35, endpoint 5372417 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨4288243474, 309237645312⟩, 35, [], 35⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4288243474 309237645312 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 116395 (mod 8388608): B = 4290787090 (mod 309237645312), clock 35, endpoint 48380429 + 3486784401 z. -/
def route609 : Chain :=
  ⟨⟨4290787090, 309237645312⟩, 35, [], 35⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4290787090 309237645312 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 116609 (mod 8388608): B = 4298675986 (mod 309237645312), clock 35, endpoint 16156460 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨4298675986, 309237645312⟩, 35, [], 35⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4298675986 309237645312 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 116630 (mod 8388608): B = 4299450130 (mod 309237645312), clock 35, endpoint 5386457 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨4299450130, 309237645312⟩, 35, [], 35⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4299450130 309237645312 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 117255 (mod 8388608): B = 4322490130 (mod 309237645312), clock 35, endpoint 1315923104 + 94143178827 z. -/
def route612 : Chain :=
  ⟨⟨4322490130, 309237645312⟩, 35, [], 35⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4322490130 309237645312 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 117394 (mod 8388608): B = 4327614226 (mod 309237645312), clock 35, endpoint 1317483065 + 94143178827 z. -/
def route613 : Chain :=
  ⟨⟨4327614226, 309237645312⟩, 35, [], 35⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4327614226 309237645312 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 117425 (mod 8388608): B = 4328757010 (mod 309237645312), clock 35, endpoint 1317830978 + 94143178827 z. -/
def route614 : Chain :=
  ⟨⟨4328757010, 309237645312⟩, 35, [], 35⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4328757010 309237645312 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 117516 (mod 8388608): B = 4332111634 (mod 309237645312), clock 35, endpoint 16282127 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨4332111634, 309237645312⟩, 35, [], 35⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4332111634 309237645312 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 117531 (mod 8388608): B = 4332664594 (mod 309237645312), clock 35, endpoint 439673528 + 31381059609 z. -/
def route616 : Chain :=
  ⟨⟨4332664594, 309237645312⟩, 35, [], 35⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4332664594 309237645312 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 118085 (mod 8388608): B = 4353087250 (mod 309237645312), clock 35, endpoint 441745994 + 31381059609 z. -/
def route617 : Chain :=
  ⟨⟨4353087250, 309237645312⟩, 35, [], 35⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4353087250 309237645312 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 118834 (mod 8388608): B = 4380698386 (mod 309237645312), clock 35, endpoint 49394216 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨4380698386, 309237645312⟩, 35, [], 35⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4380698386 309237645312 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 118935 (mod 8388608): B = 4384421650 (mod 309237645312), clock 35, endpoint 1334777312 + 94143178827 z. -/
def route619 : Chain :=
  ⟨⟨4384421650, 309237645312⟩, 35, [], 35⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4384421650 309237645312 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 119399 (mod 8388608): B = 4401526546 (mod 309237645312), clock 35, endpoint 49629062 + 3486784401 z. -/
def route620 : Chain :=
  ⟨⟨4401526546, 309237645312⟩, 35, [], 35⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401526546 309237645312 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 119406 (mod 8388608): B = 4401784594 (mod 309237645312), clock 35, endpoint 446687741 + 31381059609 z. -/
def route621 : Chain :=
  ⟨⟨4401784594, 309237645312⟩, 35, [], 35⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401784594 309237645312 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 119444 (mod 8388608): B = 4403185426 (mod 309237645312), clock 35, endpoint 446829896 + 31381059609 z. -/
def route622 : Chain :=
  ⟨⟨4403185426, 309237645312⟩, 35, [], 35⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4403185426 309237645312 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 119491 (mod 8388608): B = 4404918034 (mod 309237645312), clock 35, endpoint 49667303 + 3486784401 z. -/
def route623 : Chain :=
  ⟨⟨4404918034, 309237645312⟩, 35, [], 35⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404918034 309237645312 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 119554 (mod 8388608): B = 4407240466 (mod 309237645312), clock 35, endpoint 149080466 + 10460353203 z. -/
def route624 : Chain :=
  ⟨⟨4407240466, 309237645312⟩, 35, [], 35⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4407240466 309237645312 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 119567 (mod 8388608): B = 4407719698 (mod 309237645312), clock 35, endpoint 49698893 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨4407719698, 309237645312⟩, 35, [], 35⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4407719698 309237645312 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 120301 (mod 8388608): B = 4434777874 (mod 309237645312), clock 35, endpoint 4050322724 + 282429536481 z. -/
def route626 : Chain :=
  ⟨⟨4434777874, 309237645312⟩, 35, [], 35⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4434777874 309237645312 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 120519 (mod 8388608): B = 4442814226 (mod 309237645312), clock 35, endpoint 150283793 + 10460353203 z. -/
def route627 : Chain :=
  ⟨⟨4442814226, 309237645312⟩, 35, [], 35⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4442814226 309237645312 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 120920 (mod 8388608): B = 4457596690 (mod 309237645312), clock 35, endpoint 452351486 + 31381059609 z. -/
def route628 : Chain :=
  ⟨⟨4457596690, 309237645312⟩, 35, [], 35⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457596690 309237645312 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 120974 (mod 8388608): B = 4459587346 (mod 309237645312), clock 35, endpoint 50283722 + 3486784401 z. -/
def route629 : Chain :=
  ⟨⟨4459587346, 309237645312⟩, 35, [], 35⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4459587346 309237645312 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 121073 (mod 8388608): B = 4463236882 (mod 309237645312), clock 35, endpoint 150974615 + 10460353203 z. -/
def route630 : Chain :=
  ⟨⟨4463236882, 309237645312⟩, 35, [], 35⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4463236882 309237645312 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 122191 (mod 8388608): B = 4504450834 (mod 309237645312), clock 35, endpoint 457106186 + 31381059609 z. -/
def route631 : Chain :=
  ⟨⟨4504450834, 309237645312⟩, 35, [], 35⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504450834 309237645312 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 122199 (mod 8388608): B = 4504745746 (mod 309237645312), clock 35, endpoint 152378705 + 10460353203 z. -/
def route632 : Chain :=
  ⟨⟨4504745746, 309237645312⟩, 35, [], 35⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504745746 309237645312 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 122285 (mod 8388608): B = 4507916050 (mod 309237645312), clock 35, endpoint 457457831 + 31381059609 z. -/
def route633 : Chain :=
  ⟨⟨4507916050, 309237645312⟩, 35, [], 35⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507916050 309237645312 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 122462 (mod 8388608): B = 4514440978 (mod 309237645312), clock 35, endpoint 50902220 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨4514440978, 309237645312⟩, 35, [], 35⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4514440978 309237645312 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 122468 (mod 8388608): B = 4514662162 (mod 309237645312), clock 35, endpoint 4123281773 + 282429536481 z. -/
def route635 : Chain :=
  ⟨⟨4514662162, 309237645312⟩, 35, [], 35⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4514662162 309237645312 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 123565 (mod 8388608): B = 4555101970 (mod 309237645312), clock 35, endpoint 462246203 + 31381059609 z. -/
def route636 : Chain :=
  ⟨⟨4555101970, 309237645312⟩, 35, [], 35⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4555101970 309237645312 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 123641 (mod 8388608): B = 4557903634 (mod 309237645312), clock 35, endpoint 462530513 + 31381059609 z. -/
def route637 : Chain :=
  ⟨⟨4557903634, 309237645312⟩, 35, [], 35⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557903634 309237645312 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 123823 (mod 8388608): B = 4564612882 (mod 309237645312), clock 35, endpoint 154403786 + 10460353203 z. -/
def route638 : Chain :=
  ⟨⟨4564612882, 309237645312⟩, 35, [], 35⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4564612882 309237645312 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 123836 (mod 8388608): B = 4565092114 (mod 309237645312), clock 35, endpoint 51473333 + 3486784401 z. -/
def route639 : Chain :=
  ⟨⟨4565092114, 309237645312⟩, 35, [], 35⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4565092114 309237645312 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 124081 (mod 8388608): B = 4574123794 (mod 309237645312), clock 35, endpoint 464176514 + 31381059609 z. -/
def route640 : Chain :=
  ⟨⟨4574123794, 309237645312⟩, 35, [], 35⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4574123794 309237645312 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 124102 (mod 8388608): B = 4574897938 (mod 309237645312), clock 35, endpoint 51583898 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨4574897938, 309237645312⟩, 35, [], 35⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4574897938 309237645312 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 124174 (mod 8388608): B = 4577552146 (mod 309237645312), clock 35, endpoint 17204609 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨4577552146, 309237645312⟩, 35, [], 35⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4577552146 309237645312 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 124225 (mod 8388608): B = 4579432210 (mod 309237645312), clock 35, endpoint 1394145614 + 94143178827 z. -/
def route643 : Chain :=
  ⟨⟨4579432210, 309237645312⟩, 35, [], 35⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579432210 309237645312 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 124544 (mod 8388608): B = 4591191826 (mod 309237645312), clock 35, endpoint 17255873 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨4591191826, 309237645312⟩, 35, [], 35⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4591191826 309237645312 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 124744 (mod 8388608): B = 4598564626 (mod 309237645312), clock 35, endpoint 17283584 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨4598564626, 309237645312⟩, 35, [], 35⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4598564626 309237645312 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 124848 (mod 8388608): B = 4602398482 (mod 309237645312), clock 35, endpoint 17297993 + 1162261467 z. -/
def route646 : Chain :=
  ⟨⟨4602398482, 309237645312⟩, 35, [], 35⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602398482 309237645312 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 124999 (mod 8388608): B = 4607964946 (mod 309237645312), clock 35, endpoint 37876464371 + 2541865828329 z. -/
def route647 : Chain :=
  ⟨⟨4607964946, 309237645312⟩, 35, [], 35⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4607964946 309237645312 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 125263 (mod 8388608): B = 4617697042 (mod 309237645312), clock 35, endpoint 1405794818 + 94143178827 z. -/
def route648 : Chain :=
  ⟨⟨4617697042, 309237645312⟩, 35, [], 35⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4617697042 309237645312 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 125322 (mod 8388608): B = 4619872018 (mod 309237645312), clock 35, endpoint 1406456966 + 94143178827 z. -/
def route649 : Chain :=
  ⟨⟨4619872018, 309237645312⟩, 35, [], 35⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4619872018 309237645312 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 125766 (mod 8388608): B = 4636239634 (mod 309237645312), clock 35, endpoint 5808395 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨4636239634, 309237645312⟩, 35, [], 35⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4636239634 309237645312 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 125862 (mod 8388608): B = 4639778578 (mod 309237645312), clock 35, endpoint 1412517242 + 94143178827 z. -/
def route651 : Chain :=
  ⟨⟨4639778578, 309237645312⟩, 35, [], 35⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4639778578 309237645312 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 125873 (mod 8388608): B = 4640184082 (mod 309237645312), clock 35, endpoint 470880236 + 31381059609 z. -/
def route652 : Chain :=
  ⟨⟨4640184082, 309237645312⟩, 35, [], 35⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640184082 309237645312 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 126104 (mod 8388608): B = 4648699666 (mod 309237645312), clock 35, endpoint 157248128 + 10460353203 z. -/
def route653 : Chain :=
  ⟨⟨4648699666, 309237645312⟩, 35, [], 35⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4648699666 309237645312 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 126120 (mod 8388608): B = 4649289490 (mod 309237645312), clock 35, endpoint 157268081 + 10460353203 z. -/
def route654 : Chain :=
  ⟨⟨4649289490, 309237645312⟩, 35, [], 35⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649289490 309237645312 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 126585 (mod 8388608): B = 4666431250 (mod 309237645312), clock 35, endpoint 157847921 + 10460353203 z. -/
def route655 : Chain :=
  ⟨⟨4666431250, 309237645312⟩, 35, [], 35⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666431250 309237645312 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 126679 (mod 8388608): B = 4669896466 (mod 309237645312), clock 35, endpoint 473895407 + 31381059609 z. -/
def route656 : Chain :=
  ⟨⟨4669896466, 309237645312⟩, 35, [], 35⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4669896466 309237645312 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 126724 (mod 8388608): B = 4671555346 (mod 309237645312), clock 35, endpoint 1422191243 + 94143178827 z. -/
def route657 : Chain :=
  ⟨⟨4671555346, 309237645312⟩, 35, [], 35⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4671555346 309237645312 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 126769 (mod 8388608): B = 4673214226 (mod 309237645312), clock 35, endpoint 52692455 + 3486784401 z. -/
def route658 : Chain :=
  ⟨⟨4673214226, 309237645312⟩, 35, [], 35⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4673214226 309237645312 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 126918 (mod 8388608): B = 4678706962 (mod 309237645312), clock 35, endpoint 158263166 + 10460353203 z. -/
def route659 : Chain :=
  ⟨⟨4678706962, 309237645312⟩, 35, [], 35⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4678706962 309237645312 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 127211 (mod 8388608): B = 4689508114 (mod 309237645312), clock 35, endpoint 1427656718 + 94143178827 z. -/
def route660 : Chain :=
  ⟨⟨4689508114, 309237645312⟩, 35, [], 35⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4689508114 309237645312 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 127271 (mod 8388608): B = 4691719954 (mod 309237645312), clock 35, endpoint 476110028 + 31381059609 z. -/
def route661 : Chain :=
  ⟨⟨4691719954, 309237645312⟩, 35, [], 35⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691719954 309237645312 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 127337 (mod 8388608): B = 4694152978 (mod 309237645312), clock 35, endpoint 158785643 + 10460353203 z. -/
def route662 : Chain :=
  ⟨⟨4694152978, 309237645312⟩, 35, [], 35⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694152978 309237645312 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 127410 (mod 8388608): B = 4696844050 (mod 309237645312), clock 35, endpoint 52958891 + 3486784401 z. -/
def route663 : Chain :=
  ⟨⟨4696844050, 309237645312⟩, 35, [], 35⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696844050 309237645312 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 127464 (mod 8388608): B = 4698834706 (mod 309237645312), clock 35, endpoint 52981337 + 3486784401 z. -/
def route664 : Chain :=
  ⟨⟨4698834706, 309237645312⟩, 35, [], 35⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4698834706 309237645312 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 127486 (mod 8388608): B = 4699645714 (mod 309237645312), clock 35, endpoint 52990481 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨4699645714, 309237645312⟩, 35, [], 35⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4699645714 309237645312 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 127668 (mod 8388608): B = 4706354962 (mod 309237645312), clock 35, endpoint 159198392 + 10460353203 z. -/
def route666 : Chain :=
  ⟨⟨4706354962, 309237645312⟩, 35, [], 35⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4706354962 309237645312 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 128510 (mod 8388608): B = 4737394450 (mod 309237645312), clock 35, endpoint 160248341 + 10460353203 z. -/
def route667 : Chain :=
  ⟨⟨4737394450, 309237645312⟩, 35, [], 35⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4737394450 309237645312 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 128533 (mod 8388608): B = 4738242322 (mod 309237645312), clock 35, endpoint 1442493182 + 94143178827 z. -/
def route668 : Chain :=
  ⟨⟨4738242322, 309237645312⟩, 35, [], 35⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4738242322 309237645312 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 128770 (mod 8388608): B = 4746979090 (mod 309237645312), clock 35, endpoint 481717658 + 31381059609 z. -/
def route669 : Chain :=
  ⟨⟨4746979090, 309237645312⟩, 35, [], 35⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4746979090 309237645312 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 128855 (mod 8388608): B = 4750112530 (mod 309237645312), clock 35, endpoint 482035637 + 31381059609 z. -/
def route670 : Chain :=
  ⟨⟨4750112530, 309237645312⟩, 35, [], 35⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4750112530 309237645312 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 128929 (mod 8388608): B = 4752840466 (mod 309237645312), clock 35, endpoint 1446937388 + 94143178827 z. -/
def route671 : Chain :=
  ⟨⟨4752840466, 309237645312⟩, 35, [], 35⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4752840466 309237645312 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 129084 (mod 8388608): B = 4758554386 (mod 309237645312), clock 35, endpoint 160964102 + 10460353203 z. -/
def route672 : Chain :=
  ⟨⟨4758554386, 309237645312⟩, 35, [], 35⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4758554386 309237645312 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 129285 (mod 8388608): B = 4765964050 (mod 309237645312), clock 35, endpoint 161214743 + 10460353203 z. -/
def route673 : Chain :=
  ⟨⟨4765964050, 309237645312⟩, 35, [], 35⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4765964050 309237645312 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 129463 (mod 8388608): B = 4772525842 (mod 309237645312), clock 35, endpoint 53812235 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨4772525842, 309237645312⟩, 35, [], 35⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4772525842 309237645312 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 130020 (mod 8388608): B = 4793059090 (mod 309237645312), clock 35, endpoint 162131267 + 10460353203 z. -/
def route675 : Chain :=
  ⟨⟨4793059090, 309237645312⟩, 35, [], 35⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4793059090 309237645312 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 130093 (mod 8388608): B = 4795750162 (mod 309237645312), clock 35, endpoint 54074099 + 3486784401 z. -/
def route676 : Chain :=
  ⟨⟨4795750162, 309237645312⟩, 35, [], 35⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795750162 309237645312 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 130413 (mod 8388608): B = 4807546642 (mod 309237645312), clock 35, endpoint 1463591936 + 94143178827 z. -/
def route677 : Chain :=
  ⟨⟨4807546642, 309237645312⟩, 35, [], 35⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4807546642 309237645312 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 130613 (mod 8388608): B = 4814919442 (mod 309237645312), clock 35, endpoint 488612162 + 31381059609 z. -/
def route678 : Chain :=
  ⟨⟨4814919442, 309237645312⟩, 35, [], 35⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4814919442 309237645312 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 130631 (mod 8388608): B = 4815582994 (mod 309237645312), clock 35, endpoint 488679500 + 31381059609 z. -/
def route679 : Chain :=
  ⟨⟨4815582994, 309237645312⟩, 35, [], 35⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815582994 309237645312 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 130661 (mod 8388608): B = 4816688914 (mod 309237645312), clock 35, endpoint 1466375177 + 94143178827 z. -/
def route680 : Chain :=
  ⟨⟨4816688914, 309237645312⟩, 35, [], 35⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4816688914 309237645312 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 130715 (mod 8388608): B = 4818679570 (mod 309237645312), clock 35, endpoint 488993735 + 31381059609 z. -/
def route681 : Chain :=
  ⟨⟨4818679570, 309237645312⟩, 35, [], 35⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4818679570 309237645312 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 130783 (mod 8388608): B = 4821186322 (mod 309237645312), clock 35, endpoint 489248120 + 31381059609 z. -/
def route682 : Chain :=
  ⟨⟨4821186322, 309237645312⟩, 35, [], 35⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821186322 309237645312 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 130965 (mod 8388608): B = 4827895570 (mod 309237645312), clock 35, endpoint 163309655 + 10460353203 z. -/
def route683 : Chain :=
  ⟨⟨4827895570, 309237645312⟩, 35, [], 35⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4827895570 309237645312 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 131291 (mod 8388608): B = 4839913234 (mod 309237645312), clock 35, endpoint 1473445505 + 94143178827 z. -/
def route684 : Chain :=
  ⟨⟨4839913234, 309237645312⟩, 35, [], 35⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839913234 309237645312 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 131415 (mod 8388608): B = 4844484370 (mod 309237645312), clock 35, endpoint 491612375 + 31381059609 z. -/
def route685 : Chain :=
  ⟨⟨4844484370, 309237645312⟩, 35, [], 35⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4844484370 309237645312 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 131729 (mod 8388608): B = 4856059666 (mod 309237645312), clock 35, endpoint 164262341 + 10460353203 z. -/
def route686 : Chain :=
  ⟨⟨4856059666, 309237645312⟩, 35, [], 35⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4856059666 309237645312 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 131831 (mod 8388608): B = 4859819794 (mod 309237645312), clock 35, endpoint 54796511 + 3486784401 z. -/
def route687 : Chain :=
  ⟨⟨4859819794, 309237645312⟩, 35, [], 35⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859819794 309237645312 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 131892 (mod 8388608): B = 4862068498 (mod 309237645312), clock 35, endpoint 6091319 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨4862068498, 309237645312⟩, 35, [], 35⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4862068498 309237645312 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 131907 (mod 8388608): B = 4862621458 (mod 309237645312), clock 35, endpoint 54828101 + 3486784401 z. -/
def route689 : Chain :=
  ⟨⟨4862621458, 309237645312⟩, 35, [], 35⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4862621458 309237645312 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 132082 (mod 8388608): B = 4869072658 (mod 309237645312), clock 35, endpoint 164702522 + 10460353203 z. -/
def route690 : Chain :=
  ⟨⟨4869072658, 309237645312⟩, 35, [], 35⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4869072658 309237645312 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 132184 (mod 8388608): B = 4872832786 (mod 309237645312), clock 35, endpoint 54943238 + 3486784401 z. -/
def route691 : Chain :=
  ⟨⟨4872832786, 309237645312⟩, 35, [], 35⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4872832786 309237645312 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 132555 (mod 8388608): B = 4886509330 (mod 309237645312), clock 35, endpoint 18365816 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨4886509330, 309237645312⟩, 35, [], 35⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4886509330 309237645312 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 132776 (mod 8388608): B = 4894656274 (mod 309237645312), clock 35, endpoint 55189307 + 3486784401 z. -/
def route693 : Chain :=
  ⟨⟨4894656274, 309237645312⟩, 35, [], 35⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4894656274 309237645312 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 132792 (mod 8388608): B = 4895246098 (mod 309237645312), clock 35, endpoint 55195958 + 3486784401 z. -/
def route694 : Chain :=
  ⟨⟨4895246098, 309237645312⟩, 35, [], 35⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4895246098 309237645312 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 132829 (mod 8388608): B = 4896610066 (mod 309237645312), clock 35, endpoint 4472118236 + 282429536481 z. -/
def route695 : Chain :=
  ⟨⟨4896610066, 309237645312⟩, 35, [], 35⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896610066 309237645312 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 132844 (mod 8388608): B = 4897163026 (mod 309237645312), clock 35, endpoint 165652715 + 10460353203 z. -/
def route696 : Chain :=
  ⟨⟨4897163026, 309237645312⟩, 35, [], 35⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4897163026 309237645312 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 132975 (mod 8388608): B = 4901992210 (mod 309237645312), clock 35, endpoint 497448200 + 31381059609 z. -/
def route697 : Chain :=
  ⟨⟨4901992210, 309237645312⟩, 35, [], 35⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4901992210 309237645312 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 133506 (mod 8388608): B = 4921566994 (mod 309237645312), clock 35, endpoint 499434626 + 31381059609 z. -/
def route698 : Chain :=
  ⟨⟨4921566994, 309237645312⟩, 35, [], 35⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4921566994 309237645312 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 133783 (mod 8388608): B = 4931778322 (mod 309237645312), clock 35, endpoint 500470859 + 31381059609 z. -/
def route699 : Chain :=
  ⟨⟨4931778322, 309237645312⟩, 35, [], 35⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4931778322 309237645312 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 134107 (mod 8388608): B = 4943722258 (mod 309237645312), clock 35, endpoint 501682916 + 31381059609 z. -/
def route700 : Chain :=
  ⟨⟨4943722258, 309237645312⟩, 35, [], 35⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4943722258 309237645312 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 134514 (mod 8388608): B = 4958725906 (mod 309237645312), clock 35, endpoint 55911719 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨4958725906, 309237645312⟩, 35, [], 35⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4958725906 309237645312 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 134541 (mod 8388608): B = 4959721234 (mod 309237645312), clock 35, endpoint 503306471 + 31381059609 z. -/
def route702 : Chain :=
  ⟨⟨4959721234, 309237645312⟩, 35, [], 35⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4959721234 309237645312 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 134552 (mod 8388608): B = 4960126738 (mod 309237645312), clock 35, endpoint 55927514 + 3486784401 z. -/
def route703 : Chain :=
  ⟨⟨4960126738, 309237645312⟩, 35, [], 35⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960126738 309237645312 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 134715 (mod 8388608): B = 4966135570 (mod 309237645312), clock 35, endpoint 55995266 + 3486784401 z. -/
def route704 : Chain :=
  ⟨⟨4966135570, 309237645312⟩, 35, [], 35⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966135570 309237645312 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 135383 (mod 8388608): B = 4990760722 (mod 309237645312), clock 35, endpoint 56272925 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨4990760722, 309237645312⟩, 35, [], 35⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4990760722 309237645312 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 135551 (mod 8388608): B = 4996953874 (mod 309237645312), clock 35, endpoint 56342756 + 3486784401 z. -/
def route706 : Chain :=
  ⟨⟨4996953874, 309237645312⟩, 35, [], 35⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4996953874 309237645312 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 135559 (mod 8388608): B = 4997248786 (mod 309237645312), clock 35, endpoint 507114722 + 31381059609 z. -/
def route707 : Chain :=
  ⟨⟨4997248786, 309237645312⟩, 35, [], 35⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4997248786 309237645312 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 135576 (mod 8388608): B = 4997875474 (mod 309237645312), clock 35, endpoint 169059440 + 10460353203 z. -/
def route708 : Chain :=
  ⟨⟨4997875474, 309237645312⟩, 35, [], 35⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4997875474 309237645312 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 136468 (mod 8388608): B = 5030758162 (mod 309237645312), clock 35, endpoint 56723915 + 3486784401 z. -/
def route709 : Chain :=
  ⟨⟨5030758162, 309237645312⟩, 35, [], 35⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5030758162 309237645312 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 136582 (mod 8388608): B = 5034960658 (mod 309237645312), clock 35, endpoint 56771300 + 3486784401 z. -/
def route710 : Chain :=
  ⟨⟨5034960658, 309237645312⟩, 35, [], 35⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034960658 309237645312 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 136738 (mod 8388608): B = 5040711442 (mod 309237645312), clock 35, endpoint 170508422 + 10460353203 z. -/
def route711 : Chain :=
  ⟨⟨5040711442, 309237645312⟩, 35, [], 35⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040711442 309237645312 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 136852 (mod 8388608): B = 5044913938 (mod 309237645312), clock 35, endpoint 170650577 + 10460353203 z. -/
def route712 : Chain :=
  ⟨⟨5044913938, 309237645312⟩, 35, [], 35⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5044913938 309237645312 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 137617 (mod 8388608): B = 5073114898 (mod 309237645312), clock 35, endpoint 19067168 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨5073114898, 309237645312⟩, 35, [], 35⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5073114898 309237645312 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 137906 (mod 8388608): B = 5083768594 (mod 309237645312), clock 35, endpoint 171964883 + 10460353203 z. -/
def route714 : Chain :=
  ⟨⟨5083768594, 309237645312⟩, 35, [], 35⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5083768594 309237645312 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 138020 (mod 8388608): B = 5087971090 (mod 309237645312), clock 35, endpoint 172107038 + 10460353203 z. -/
def route715 : Chain :=
  ⟨⟨5087971090, 309237645312⟩, 35, [], 35⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5087971090 309237645312 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 138145 (mod 8388608): B = 5092579090 (mod 309237645312), clock 35, endpoint 172262909 + 10460353203 z. -/
def route716 : Chain :=
  ⟨⟨5092579090, 309237645312⟩, 35, [], 35⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5092579090 309237645312 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 138165 (mod 8388608): B = 5093316370 (mod 309237645312), clock 35, endpoint 172287848 + 10460353203 z. -/
def route717 : Chain :=
  ⟨⟨5093316370, 309237645312⟩, 35, [], 35⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5093316370 309237645312 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 138183 (mod 8388608): B = 5093979922 (mod 309237645312), clock 35, endpoint 172310294 + 10460353203 z. -/
def route718 : Chain :=
  ⟨⟨5093979922, 309237645312⟩, 35, [], 35⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5093979922 309237645312 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 138938 (mod 8388608): B = 5121812242 (mod 309237645312), clock 35, endpoint 173251757 + 10460353203 z. -/
def route719 : Chain :=
  ⟨⟨5121812242, 309237645312⟩, 35, [], 35⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5121812242 309237645312 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 139090 (mod 8388608): B = 5127415570 (mod 309237645312), clock 35, endpoint 173441297 + 10460353203 z. -/
def route720 : Chain :=
  ⟨⟨5127415570, 309237645312⟩, 35, [], 35⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5127415570 309237645312 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 139473 (mod 8388608): B = 5141534482 (mod 309237645312), clock 35, endpoint 521756660 + 31381059609 z. -/
def route721 : Chain :=
  ⟨⟨5141534482, 309237645312⟩, 35, [], 35⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5141534482 309237645312 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 139511 (mod 8388608): B = 5142935314 (mod 309237645312), clock 35, endpoint 521898815 + 31381059609 z. -/
def route722 : Chain :=
  ⟨⟨5142935314, 309237645312⟩, 35, [], 35⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5142935314 309237645312 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 139668 (mod 8388608): B = 5148722962 (mod 309237645312), clock 35, endpoint 58054016 + 3486784401 z. -/
def route723 : Chain :=
  ⟨⟨5148722962, 309237645312⟩, 35, [], 35⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5148722962 309237645312 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 139706 (mod 8388608): B = 5150123794 (mod 309237645312), clock 35, endpoint 58069811 + 3486784401 z. -/
def route724 : Chain :=
  ⟨⟨5150123794, 309237645312⟩, 35, [], 35⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5150123794 309237645312 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 139989 (mod 8388608): B = 5160556306 (mod 309237645312), clock 35, endpoint 523686971 + 31381059609 z. -/
def route725 : Chain :=
  ⟨⟨5160556306, 309237645312⟩, 35, [], 35⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5160556306 309237645312 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 140110 (mod 8388608): B = 5165016850 (mod 309237645312), clock 35, endpoint 19412579 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨5165016850, 309237645312⟩, 35, [], 35⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5165016850 309237645312 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 140157 (mod 8388608): B = 5166749458 (mod 309237645312), clock 35, endpoint 58257272 + 3486784401 z. -/
def route727 : Chain :=
  ⟨⟨5166749458, 309237645312⟩, 35, [], 35⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5166749458 309237645312 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 140267 (mod 8388608): B = 5170804498 (mod 309237645312), clock 35, endpoint 1574180831 + 94143178827 z. -/
def route728 : Chain :=
  ⟨⟨5170804498, 309237645312⟩, 35, [], 35⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5170804498 309237645312 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 140490 (mod 8388608): B = 5179025170 (mod 309237645312), clock 35, endpoint 19465229 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨5179025170, 309237645312⟩, 35, [], 35⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5179025170 309237645312 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 140566 (mod 8388608): B = 5181826834 (mod 309237645312), clock 35, endpoint 19475759 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨5181826834, 309237645312⟩, 35, [], 35⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5181826834 309237645312 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 140571 (mod 8388608): B = 5182011154 (mod 309237645312), clock 35, endpoint 175288061 + 10460353203 z. -/
def route731 : Chain :=
  ⟨⟨5182011154, 309237645312⟩, 35, [], 35⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5182011154 309237645312 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 140642 (mod 8388608): B = 5184628498 (mod 309237645312), clock 35, endpoint 19486289 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨5184628498, 309237645312⟩, 35, [], 35⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5184628498 309237645312 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 140770 (mod 8388608): B = 5189347090 (mod 309237645312), clock 35, endpoint 58512071 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨5189347090, 309237645312⟩, 35, [], 35⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5189347090 309237645312 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 140817 (mod 8388608): B = 5191079698 (mod 309237645312), clock 35, endpoint 175594817 + 10460353203 z. -/
def route734 : Chain :=
  ⟨⟨5191079698, 309237645312⟩, 35, [], 35⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5191079698 309237645312 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 141201 (mod 8388608): B = 5205235474 (mod 309237645312), clock 35, endpoint 176073653 + 10460353203 z. -/
def route735 : Chain :=
  ⟨⟨5205235474, 309237645312⟩, 35, [], 35⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5205235474 309237645312 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 141403 (mod 8388608): B = 5212682002 (mod 309237645312), clock 35, endpoint 528976622 + 31381059609 z. -/
def route736 : Chain :=
  ⟨⟨5212682002, 309237645312⟩, 35, [], 35⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5212682002 309237645312 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 141583 (mod 8388608): B = 5219317522 (mod 309237645312), clock 35, endpoint 176549996 + 10460353203 z. -/
def route737 : Chain :=
  ⟨⟨5219317522, 309237645312⟩, 35, [], 35⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5219317522 309237645312 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 141679 (mod 8388608): B = 5222856466 (mod 309237645312), clock 35, endpoint 176669705 + 10460353203 z. -/
def route738 : Chain :=
  ⟨⟨5222856466, 309237645312⟩, 35, [], 35⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5222856466 309237645312 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 141705 (mod 8388608): B = 5223814930 (mod 309237645312), clock 35, endpoint 530106383 + 31381059609 z. -/
def route739 : Chain :=
  ⟨⟨5223814930, 309237645312⟩, 35, [], 35⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5223814930 309237645312 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 141717 (mod 8388608): B = 5224257298 (mod 309237645312), clock 35, endpoint 176717090 + 10460353203 z. -/
def route740 : Chain :=
  ⟨⟨5224257298, 309237645312⟩, 35, [], 35⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224257298 309237645312 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 141725 (mod 8388608): B = 5224552210 (mod 309237645312), clock 35, endpoint 1590543587 + 94143178827 z. -/
def route741 : Chain :=
  ⟨⟨5224552210, 309237645312⟩, 35, [], 35⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224552210 309237645312 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 141735 (mod 8388608): B = 5224920850 (mod 309237645312), clock 35, endpoint 176739536 + 10460353203 z. -/
def route742 : Chain :=
  ⟨⟨5224920850, 309237645312⟩, 35, [], 35⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224920850 309237645312 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 142050 (mod 8388608): B = 5236533010 (mod 309237645312), clock 35, endpoint 177132332 + 10460353203 z. -/
def route743 : Chain :=
  ⟨⟨5236533010, 309237645312⟩, 35, [], 35⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5236533010 309237645312 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 142411 (mod 8388608): B = 5249840914 (mod 309237645312), clock 35, endpoint 59194163 + 3486784401 z. -/
def route744 : Chain :=
  ⟨⟨5249840914, 309237645312⟩, 35, [], 35⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5249840914 309237645312 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 142449 (mod 8388608): B = 5251241746 (mod 309237645312), clock 35, endpoint 59209958 + 3486784401 z. -/
def route745 : Chain :=
  ⟨⟨5251241746, 309237645312⟩, 35, [], 35⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5251241746 309237645312 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 142636 (mod 8388608): B = 5258135314 (mod 309237645312), clock 35, endpoint 177863060 + 10460353203 z. -/
def route746 : Chain :=
  ⟨⟨5258135314, 309237645312⟩, 35, [], 35⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5258135314 309237645312 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 143035 (mod 8388608): B = 5272844050 (mod 309237645312), clock 35, endpoint 59453534 + 3486784401 z. -/
def route747 : Chain :=
  ⟨⟨5272844050, 309237645312⟩, 35, [], 35⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5272844050 309237645312 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 143073 (mod 8388608): B = 5274244882 (mod 309237645312), clock 35, endpoint 59469329 + 3486784401 z. -/
def route748 : Chain :=
  ⟨⟨5274244882, 309237645312⟩, 35, [], 35⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5274244882 309237645312 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 143182 (mod 8388608): B = 5278263058 (mod 309237645312), clock 35, endpoint 59514635 + 3486784401 z. -/
def route749 : Chain :=
  ⟨⟨5278263058, 309237645312⟩, 35, [], 35⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5278263058 309237645312 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 143214 (mod 8388608): B = 5279442706 (mod 309237645312), clock 35, endpoint 535751417 + 31381059609 z. -/
def route750 : Chain :=
  ⟨⟨5279442706, 309237645312⟩, 35, [], 35⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5279442706 309237645312 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 143245 (mod 8388608): B = 5280585490 (mod 309237645312), clock 35, endpoint 178622462 + 10460353203 z. -/
def route751 : Chain :=
  ⟨⟨5280585490, 309237645312⟩, 35, [], 35⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5280585490 309237645312 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 143359 (mod 8388608): B = 5284787986 (mod 309237645312), clock 35, endpoint 178764617 + 10460353203 z. -/
def route752 : Chain :=
  ⟨⟨5284787986, 309237645312⟩, 35, [], 35⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5284787986 309237645312 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 143410 (mod 8388608): B = 5286668050 (mod 309237645312), clock 35, endpoint 59609405 + 3486784401 z. -/
def route753 : Chain :=
  ⟨⟨5286668050, 309237645312⟩, 35, [], 35⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5286668050 309237645312 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 143435 (mod 8388608): B = 5287589650 (mod 309237645312), clock 35, endpoint 178859387 + 10460353203 z. -/
def route754 : Chain :=
  ⟨⟨5287589650, 309237645312⟩, 35, [], 35⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5287589650 309237645312 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 143465 (mod 8388608): B = 5288695570 (mod 309237645312), clock 35, endpoint 536690387 + 31381059609 z. -/
def route755 : Chain :=
  ⟨⟨5288695570, 309237645312⟩, 35, [], 35⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5288695570 309237645312 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 143493 (mod 8388608): B = 5289727762 (mod 309237645312), clock 35, endpoint 178931711 + 10460353203 z. -/
def route756 : Chain :=
  ⟨⟨5289727762, 309237645312⟩, 35, [], 35⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289727762 309237645312 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 143723 (mod 8388608): B = 5298206482 (mod 309237645312), clock 35, endpoint 1612966628 + 94143178827 z. -/
def route757 : Chain :=
  ⟨⟨5298206482, 309237645312⟩, 35, [], 35⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5298206482 309237645312 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 143799 (mod 8388608): B = 5301008146 (mod 309237645312), clock 35, endpoint 1613819558 + 94143178827 z. -/
def route758 : Chain :=
  ⟨⟨5301008146, 309237645312⟩, 35, [], 35⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5301008146 309237645312 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 144255 (mod 8388608): B = 5317818130 (mod 309237645312), clock 35, endpoint 179881904 + 10460353203 z. -/
def route759 : Chain :=
  ⟨⟨5317818130, 309237645312⟩, 35, [], 35⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317818130 309237645312 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 144257 (mod 8388608): B = 5317891858 (mod 309237645312), clock 35, endpoint 179884397 + 10460353203 z. -/
def route760 : Chain :=
  ⟨⟨5317891858, 309237645312⟩, 35, [], 35⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5317891858 309237645312 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 144363 (mod 8388608): B = 5321799442 (mod 309237645312), clock 35, endpoint 540049727 + 31381059609 z. -/
def route761 : Chain :=
  ⟨⟨5321799442, 309237645312⟩, 35, [], 35⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5321799442 309237645312 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 144371 (mod 8388608): B = 5322094354 (mod 309237645312), clock 35, endpoint 180026552 + 10460353203 z. -/
def route762 : Chain :=
  ⟨⟨5322094354, 309237645312⟩, 35, [], 35⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5322094354 309237645312 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 144497 (mod 8388608): B = 5326739218 (mod 309237645312), clock 35, endpoint 4864959083 + 282429536481 z. -/
def route763 : Chain :=
  ⟨⟨5326739218, 309237645312⟩, 35, [], 35⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5326739218 309237645312 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 144917 (mod 8388608): B = 5342222098 (mod 309237645312), clock 35, endpoint 542122193 + 31381059609 z. -/
def route764 : Chain :=
  ⟨⟨5342222098, 309237645312⟩, 35, [], 35⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5342222098 309237645312 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 144954 (mod 8388608): B = 5343586066 (mod 309237645312), clock 35, endpoint 180753536 + 10460353203 z. -/
def route765 : Chain :=
  ⟨⟨5343586066, 309237645312⟩, 35, [], 35⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5343586066 309237645312 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 145105 (mod 8388608): B = 5349152530 (mod 309237645312), clock 35, endpoint 1628476454 + 94143178827 z. -/
def route766 : Chain :=
  ⟨⟨5349152530, 309237645312⟩, 35, [], 35⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5349152530 309237645312 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 145135 (mod 8388608): B = 5350258450 (mod 309237645312), clock 35, endpoint 180979238 + 10460353203 z. -/
def route767 : Chain :=
  ⟨⟨5350258450, 309237645312⟩, 35, [], 35⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5350258450 309237645312 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 145279 (mod 8388608): B = 5355566866 (mod 309237645312), clock 35, endpoint 543476405 + 31381059609 z. -/
def route768 : Chain :=
  ⟨⟨5355566866, 309237645312⟩, 35, [], 35⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5355566866 309237645312 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 145296 (mod 8388608): B = 5356193554 (mod 309237645312), clock 35, endpoint 20131112 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨5356193554, 309237645312⟩, 35, [], 35⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5356193554 309237645312 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 145547 (mod 8388608): B = 5365446418 (mod 309237645312), clock 35, endpoint 544478969 + 31381059609 z. -/
def route770 : Chain :=
  ⟨⟨5365446418, 309237645312⟩, 35, [], 35⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5365446418 309237645312 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 145588 (mod 8388608): B = 5366957842 (mod 309237645312), clock 35, endpoint 6723857 + 387420489 z. -/
def route771 : Chain :=
  ⟨⟨5366957842, 309237645312⟩, 35, [], 35⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5366957842 309237645312 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 146001 (mod 8388608): B = 5382182674 (mod 309237645312), clock 35, endpoint 60686372 + 3486784401 z. -/
def route772 : Chain :=
  ⟨⟨5382182674, 309237645312⟩, 35, [], 35⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5382182674 309237645312 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 146046 (mod 8388608): B = 5383841554 (mod 309237645312), clock 35, endpoint 20235026 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨5383841554, 309237645312⟩, 35, [], 35⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5383841554 309237645312 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 146066 (mod 8388608): B = 5384578834 (mod 309237645312), clock 35, endpoint 546420503 + 31381059609 z. -/
def route774 : Chain :=
  ⟨⟨5384578834, 309237645312⟩, 35, [], 35⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5384578834 309237645312 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 146107 (mod 8388608): B = 5386090258 (mod 309237645312), clock 35, endpoint 182191295 + 10460353203 z. -/
def route775 : Chain :=
  ⟨⟨5386090258, 309237645312⟩, 35, [], 35⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5386090258 309237645312 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 146145 (mod 8388608): B = 5387491090 (mod 309237645312), clock 35, endpoint 182238680 + 10460353203 z. -/
def route776 : Chain :=
  ⟨⟨5387491090, 309237645312⟩, 35, [], 35⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5387491090 309237645312 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 146160 (mod 8388608): B = 5388044050 (mod 309237645312), clock 35, endpoint 20250821 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨5388044050, 309237645312⟩, 35, [], 35⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5388044050 309237645312 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 146191 (mod 8388608): B = 5389186834 (mod 309237645312), clock 35, endpoint 60765347 + 3486784401 z. -/
def route778 : Chain :=
  ⟨⟨5389186834, 309237645312⟩, 35, [], 35⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5389186834 309237645312 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 146421 (mod 8388608): B = 5397665554 (mod 309237645312), clock 35, endpoint 20286983 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨5397665554, 309237645312⟩, 35, [], 35⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5397665554 309237645312 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 146493 (mod 8388608): B = 5400319762 (mod 309237645312), clock 35, endpoint 14796482564 + 847288609443 z. -/
def route780 : Chain :=
  ⟨⟨5400319762, 309237645312⟩, 35, [], 35⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5400319762 309237645312 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 146729 (mod 8388608): B = 5409019666 (mod 309237645312), clock 35, endpoint 548900732 + 31381059609 z. -/
def route781 : Chain :=
  ⟨⟨5409019666, 309237645312⟩, 35, [], 35⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5409019666 309237645312 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 147025 (mod 8388608): B = 5419931410 (mod 309237645312), clock 35, endpoint 183336014 + 10460353203 z. -/
def route782 : Chain :=
  ⟨⟨5419931410, 309237645312⟩, 35, [], 35⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5419931410 309237645312 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 147078 (mod 8388608): B = 5421885202 (mod 309237645312), clock 35, endpoint 6792671 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨5421885202, 309237645312⟩, 35, [], 35⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5421885202 309237645312 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 147085 (mod 8388608): B = 5422143250 (mod 309237645312), clock 35, endpoint 14856277331 + 847288609443 z. -/
def route784 : Chain :=
  ⟨⟨5422143250, 309237645312⟩, 35, [], 35⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5422143250 309237645312 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 147332 (mod 8388608): B = 5431248658 (mod 309237645312), clock 35, endpoint 551156501 + 31381059609 z. -/
def route785 : Chain :=
  ⟨⟨5431248658, 309237645312⟩, 35, [], 35⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5431248658 309237645312 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 147599 (mod 8388608): B = 5441091346 (mod 309237645312), clock 35, endpoint 184051775 + 10460353203 z. -/
def route786 : Chain :=
  ⟨⟨5441091346, 309237645312⟩, 35, [], 35⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5441091346 309237645312 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 147637 (mod 8388608): B = 5442492178 (mod 309237645312), clock 35, endpoint 184099160 + 10460353203 z. -/
def route787 : Chain :=
  ⟨⟨5442492178, 309237645312⟩, 35, [], 35⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5442492178 309237645312 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 147704 (mod 8388608): B = 5444962066 (mod 309237645312), clock 35, endpoint 184182707 + 10460353203 z. -/
def route788 : Chain :=
  ⟨⟨5444962066, 309237645312⟩, 35, [], 35⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5444962066 309237645312 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 147724 (mod 8388608): B = 5445699346 (mod 309237645312), clock 35, endpoint 6822506 + 387420489 z. -/
def route789 : Chain :=
  ⟨⟨5445699346, 309237645312⟩, 35, [], 35⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5445699346 309237645312 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 147886 (mod 8388608): B = 5451671314 (mod 309237645312), clock 35, endpoint 553228967 + 31381059609 z. -/
def route790 : Chain :=
  ⟨⟨5451671314, 309237645312⟩, 35, [], 35⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5451671314 309237645312 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 148028 (mod 8388608): B = 5456906002 (mod 309237645312), clock 35, endpoint 184586726 + 10460353203 z. -/
def route791 : Chain :=
  ⟨⟨5456906002, 309237645312⟩, 35, [], 35⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5456906002 309237645312 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 148235 (mod 8388608): B = 5464536850 (mod 309237645312), clock 35, endpoint 20538317 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨5464536850, 309237645312⟩, 35, [], 35⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464536850 309237645312 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 148700 (mod 8388608): B = 5481678610 (mod 309237645312), clock 35, endpoint 61808231 + 3486784401 z. -/
def route793 : Chain :=
  ⟨⟨5481678610, 309237645312⟩, 35, [], 35⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5481678610 309237645312 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 148705 (mod 8388608): B = 5481862930 (mod 309237645312), clock 35, endpoint 61810310 + 3486784401 z. -/
def route794 : Chain :=
  ⟨⟨5481862930, 309237645312⟩, 35, [], 35⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5481862930 309237645312 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 148722 (mod 8388608): B = 5482489618 (mod 309237645312), clock 35, endpoint 61817375 + 3486784401 z. -/
def route795 : Chain :=
  ⟨⟨5482489618, 309237645312⟩, 35, [], 35⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482489618 309237645312 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 148738 (mod 8388608): B = 5483079442 (mod 309237645312), clock 35, endpoint 61824026 + 3486784401 z. -/
def route796 : Chain :=
  ⟨⟨5483079442, 309237645312⟩, 35, [], 35⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5483079442 309237645312 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 148760 (mod 8388608): B = 5483890450 (mod 309237645312), clock 35, endpoint 61833170 + 3486784401 z. -/
def route797 : Chain :=
  ⟨⟨5483890450, 309237645312⟩, 35, [], 35⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5483890450 309237645312 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 148783 (mod 8388608): B = 5484738322 (mod 309237645312), clock 35, endpoint 185528189 + 10460353203 z. -/
def route798 : Chain :=
  ⟨⟨5484738322, 309237645312⟩, 35, [], 35⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5484738322 309237645312 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 148793 (mod 8388608): B = 5485106962 (mod 309237645312), clock 35, endpoint 556621976 + 31381059609 z. -/
def route799 : Chain :=
  ⟨⟨5485106962, 309237645312⟩, 35, [], 35⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5485106962 309237645312 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 148801 (mod 8388608): B = 5485401874 (mod 309237645312), clock 35, endpoint 185550635 + 10460353203 z. -/
def route800 : Chain :=
  ⟨⟨5485401874, 309237645312⟩, 35, [], 35⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5485401874 309237645312 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 148852 (mod 8388608): B = 5487281938 (mod 309237645312), clock 35, endpoint 61871411 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨5487281938, 309237645312⟩, 35, [], 35⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5487281938 309237645312 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 149137 (mod 8388608): B = 5497788178 (mod 309237645312), clock 35, endpoint 557908850 + 31381059609 z. -/
def route802 : Chain :=
  ⟨⟨5497788178, 309237645312⟩, 35, [], 35⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5497788178 309237645312 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 149241 (mod 8388608): B = 5501622034 (mod 309237645312), clock 35, endpoint 1674893720 + 94143178827 z. -/
def route803 : Chain :=
  ⟨⟨5501622034, 309237645312⟩, 35, [], 35⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501622034 309237645312 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 149317 (mod 8388608): B = 5504423698 (mod 309237645312), clock 35, endpoint 186194072 + 10460353203 z. -/
def route804 : Chain :=
  ⟨⟨5504423698, 309237645312⟩, 35, [], 35⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504423698 309237645312 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 149411 (mod 8388608): B = 5507888914 (mod 309237645312), clock 35, endpoint 558933860 + 31381059609 z. -/
def route805 : Chain :=
  ⟨⟨5507888914, 309237645312⟩, 35, [], 35⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507888914 309237645312 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 149757 (mod 8388608): B = 5520643858 (mod 309237645312), clock 35, endpoint 186742739 + 10460353203 z. -/
def route806 : Chain :=
  ⟨⟨5520643858, 309237645312⟩, 35, [], 35⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5520643858 309237645312 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 149830 (mod 8388608): B = 5523334930 (mod 309237645312), clock 35, endpoint 560501309 + 31381059609 z. -/
def route807 : Chain :=
  ⟨⟨5523334930, 309237645312⟩, 35, [], 35⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5523334930 309237645312 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 150013 (mod 8388608): B = 5530081042 (mod 309237645312), clock 35, endpoint 1683557669 + 94143178827 z. -/
def route808 : Chain :=
  ⟨⟨5530081042, 309237645312⟩, 35, [], 35⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5530081042 309237645312 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 150045 (mod 8388608): B = 5531260690 (mod 309237645312), clock 35, endpoint 1683916796 + 94143178827 z. -/
def route809 : Chain :=
  ⟨⟨5531260690, 309237645312⟩, 35, [], 35⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531260690 309237645312 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 150121 (mod 8388608): B = 5534062354 (mod 309237645312), clock 35, endpoint 1684769726 + 94143178827 z. -/
def route810 : Chain :=
  ⟨⟨5534062354, 309237645312⟩, 35, [], 35⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5534062354 309237645312 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 150293 (mod 8388608): B = 5540402962 (mod 309237645312), clock 35, endpoint 1686700037 + 94143178827 z. -/
def route811 : Chain :=
  ⟨⟨5540402962, 309237645312⟩, 35, [], 35⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5540402962 309237645312 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 150341 (mod 8388608): B = 5542172434 (mod 309237645312), clock 35, endpoint 5061716183 + 282429536481 z. -/
def route812 : Chain :=
  ⟨⟨5542172434, 309237645312⟩, 35, [], 35⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5542172434 309237645312 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 150751 (mod 8388608): B = 5557286674 (mod 309237645312), clock 35, endpoint 1691840054 + 94143178827 z. -/
def route813 : Chain :=
  ⟨⟨5557286674, 309237645312⟩, 35, [], 35⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5557286674 309237645312 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 150775 (mod 8388608): B = 5558171410 (mod 309237645312), clock 35, endpoint 62670719 + 3486784401 z. -/
def route814 : Chain :=
  ⟨⟨5558171410, 309237645312⟩, 35, [], 35⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5558171410 309237645312 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 151256 (mod 8388608): B = 5575902994 (mod 309237645312), clock 35, endpoint 188611949 + 10460353203 z. -/
def route815 : Chain :=
  ⟨⟨5575902994, 309237645312⟩, 35, [], 35⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575902994 309237645312 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 151428 (mod 8388608): B = 5582243602 (mod 309237645312), clock 35, endpoint 188826428 + 10460353203 z. -/
def route816 : Chain :=
  ⟨⟨5582243602, 309237645312⟩, 35, [], 35⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5582243602 309237645312 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 152277 (mod 8388608): B = 5613541138 (mod 309237645312), clock 35, endpoint 189885107 + 10460353203 z. -/
def route817 : Chain :=
  ⟨⟨5613541138, 309237645312⟩, 35, [], 35⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5613541138 309237645312 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 152414 (mod 8388608): B = 5618591506 (mod 309237645312), clock 35, endpoint 63351983 + 3486784401 z. -/
def route818 : Chain :=
  ⟨⟨5618591506, 309237645312⟩, 35, [], 35⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5618591506 309237645312 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 152570 (mod 8388608): B = 5624342290 (mod 309237645312), clock 35, endpoint 190250471 + 10460353203 z. -/
def route819 : Chain :=
  ⟨⟨5624342290, 309237645312⟩, 35, [], 35⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5624342290 309237645312 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 152651 (mod 8388608): B = 5627328274 (mod 309237645312), clock 35, endpoint 571054421 + 31381059609 z. -/
def route820 : Chain :=
  ⟨⟨5627328274, 309237645312⟩, 35, [], 35⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5627328274 309237645312 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 152931 (mod 8388608): B = 5637650194 (mod 309237645312), clock 35, endpoint 63566876 + 3486784401 z. -/
def route821 : Chain :=
  ⟨⟨5637650194, 309237645312⟩, 35, [], 35⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5637650194 309237645312 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 153453 (mod 8388608): B = 5656893202 (mod 309237645312), clock 35, endpoint 574054634 + 31381059609 z. -/
def route822 : Chain :=
  ⟨⟨5656893202, 309237645312⟩, 35, [], 35⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5656893202 309237645312 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 153753 (mod 8388608): B = 5667952402 (mod 309237645312), clock 35, endpoint 21302849 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨5667952402, 309237645312⟩, 35, [], 35⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5667952402 309237645312 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 153791 (mod 8388608): B = 5669353234 (mod 309237645312), clock 35, endpoint 21308114 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨5669353234, 309237645312⟩, 35, [], 35⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5669353234 309237645312 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 154049 (mod 8388608): B = 5678864146 (mod 309237645312), clock 35, endpoint 1728852653 + 94143178827 z. -/
def route825 : Chain :=
  ⟨⟨5678864146, 309237645312⟩, 35, [], 35⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5678864146 309237645312 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 154532 (mod 8388608): B = 5696669458 (mod 309237645312), clock 35, endpoint 578091080 + 31381059609 z. -/
def route826 : Chain :=
  ⟨⟨5696669458, 309237645312⟩, 35, [], 35⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5696669458 309237645312 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 154702 (mod 8388608): B = 5702936338 (mod 309237645312), clock 35, endpoint 578727038 + 31381059609 z. -/
def route827 : Chain :=
  ⟨⟨5702936338, 309237645312⟩, 35, [], 35⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702936338 309237645312 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 154703 (mod 8388608): B = 5702973202 (mod 309237645312), clock 35, endpoint 192910259 + 10460353203 z. -/
def route828 : Chain :=
  ⟨⟨5702973202, 309237645312⟩, 35, [], 35⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702973202 309237645312 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 154765 (mod 8388608): B = 5705258770 (mod 309237645312), clock 35, endpoint 578962712 + 31381059609 z. -/
def route829 : Chain :=
  ⟨⟨5705258770, 309237645312⟩, 35, [], 35⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5705258770 309237645312 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 154875 (mod 8388608): B = 5709313810 (mod 309237645312), clock 35, endpoint 193124738 + 10460353203 z. -/
def route830 : Chain :=
  ⟨⟨5709313810, 309237645312⟩, 35, [], 35⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5709313810 309237645312 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 155419 (mod 8388608): B = 5729367826 (mod 309237645312), clock 35, endpoint 581409272 + 31381059609 z. -/
def route831 : Chain :=
  ⟨⟨5729367826, 309237645312⟩, 35, [], 35⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5729367826 309237645312 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 155449 (mod 8388608): B = 5730473746 (mod 309237645312), clock 35, endpoint 1744564493 + 94143178827 z. -/
def route832 : Chain :=
  ⟨⟨5730473746, 309237645312⟩, 35, [], 35⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5730473746 309237645312 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 155783 (mod 8388608): B = 5742786322 (mod 309237645312), clock 35, endpoint 582770963 + 31381059609 z. -/
def route833 : Chain :=
  ⟨⟨5742786322, 309237645312⟩, 35, [], 35⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5742786322 309237645312 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 155838 (mod 8388608): B = 5744813842 (mod 309237645312), clock 35, endpoint 21591731 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨5744813842, 309237645312⟩, 35, [], 35⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5744813842 309237645312 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 155897 (mod 8388608): B = 5746988818 (mod 309237645312), clock 35, endpoint 583197428 + 31381059609 z. -/
def route835 : Chain :=
  ⟨⟨5746988818, 309237645312⟩, 35, [], 35⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5746988818 309237645312 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 155918 (mod 8388608): B = 5747762962 (mod 309237645312), clock 35, endpoint 64808444 + 3486784401 z. -/
def route836 : Chain :=
  ⟨⟨5747762962, 309237645312⟩, 35, [], 35⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5747762962 309237645312 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 156065 (mod 8388608): B = 5753181970 (mod 309237645312), clock 35, endpoint 64869545 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨5753181970, 309237645312⟩, 35, [], 35⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5753181970 309237645312 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 156079 (mod 8388608): B = 5753698066 (mod 309237645312), clock 35, endpoint 1751634821 + 94143178827 z. -/
def route838 : Chain :=
  ⟨⟨5753698066, 309237645312⟩, 35, [], 35⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5753698066 309237645312 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 156203 (mod 8388608): B = 5758269202 (mod 309237645312), clock 35, endpoint 584342147 + 31381059609 z. -/
def route839 : Chain :=
  ⟨⟨5758269202, 309237645312⟩, 35, [], 35⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5758269202 309237645312 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 156284 (mod 8388608): B = 5761255186 (mod 309237645312), clock 35, endpoint 21653525 + 1162261467 z. -/
def route840 : Chain :=
  ⟨⟨5761255186, 309237645312⟩, 35, [], 35⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5761255186 309237645312 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 156360 (mod 8388608): B = 5764056850 (mod 309237645312), clock 35, endpoint 21664055 + 1162261467 z. -/
def route841 : Chain :=
  ⟨⟨5764056850, 309237645312⟩, 35, [], 35⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5764056850 309237645312 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 156365 (mod 8388608): B = 5764241170 (mod 309237645312), clock 35, endpoint 194982725 + 10460353203 z. -/
def route842 : Chain :=
  ⟨⟨5764241170, 309237645312⟩, 35, [], 35⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5764241170 309237645312 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 156550 (mod 8388608): B = 5771061010 (mod 309237645312), clock 35, endpoint 21690380 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨5771061010, 309237645312⟩, 35, [], 35⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5771061010 309237645312 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 156576 (mod 8388608): B = 5772019474 (mod 309237645312), clock 35, endpoint 5271637565 + 282429536481 z. -/
def route844 : Chain :=
  ⟨⟨5772019474, 309237645312⟩, 35, [], 35⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5772019474 309237645312 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 156649 (mod 8388608): B = 5774710546 (mod 309237645312), clock 35, endpoint 195336866 + 10460353203 z. -/
def route845 : Chain :=
  ⟨⟨5774710546, 309237645312⟩, 35, [], 35⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5774710546 309237645312 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 156725 (mod 8388608): B = 5777512210 (mod 309237645312), clock 35, endpoint 195431636 + 10460353203 z. -/
def route846 : Chain :=
  ⟨⟨5777512210, 309237645312⟩, 35, [], 35⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777512210 309237645312 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 156999 (mod 8388608): B = 5787612946 (mod 309237645312), clock 35, endpoint 587319914 + 31381059609 z. -/
def route847 : Chain :=
  ⟨⟨5787612946, 309237645312⟩, 35, [], 35⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5787612946 309237645312 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 157133 (mod 8388608): B = 5792552722 (mod 309237645312), clock 35, endpoint 587821196 + 31381059609 z. -/
def route848 : Chain :=
  ⟨⟨5792552722, 309237645312⟩, 35, [], 35⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5792552722 309237645312 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 157358 (mod 8388608): B = 5800847122 (mod 309237645312), clock 35, endpoint 588662903 + 31381059609 z. -/
def route849 : Chain :=
  ⟨⟨5800847122, 309237645312⟩, 35, [], 35⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5800847122 309237645312 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 157681 (mod 8388608): B = 5812754194 (mod 309237645312), clock 35, endpoint 196623740 + 10460353203 z. -/
def route850 : Chain :=
  ⟨⟨5812754194, 309237645312⟩, 35, [], 35⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5812754194 309237645312 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 157734 (mod 8388608): B = 5814707986 (mod 309237645312), clock 35, endpoint 7284809 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨5814707986, 309237645312⟩, 35, [], 35⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5814707986 309237645312 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 158147 (mod 8388608): B = 5829932818 (mod 309237645312), clock 35, endpoint 2434628 + 129140163 z. -/
def route852 : Chain :=
  ⟨⟨5829932818, 309237645312⟩, 35, [], 35⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5829932818 309237645312 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 158342 (mod 8388608): B = 5837121298 (mod 309237645312), clock 35, endpoint 7312889 + 387420489 z. -/
def route853 : Chain :=
  ⟨⟨5837121298, 309237645312⟩, 35, [], 35⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5837121298 309237645312 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 158875 (mod 8388608): B = 5856769810 (mod 309237645312), clock 35, endpoint 594337868 + 31381059609 z. -/
def route854 : Chain :=
  ⟨⟨5856769810, 309237645312⟩, 35, [], 35⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5856769810 309237645312 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 158925 (mod 8388608): B = 5858613010 (mod 309237645312), clock 35, endpoint 1783574741 + 94143178827 z. -/
def route855 : Chain :=
  ⟨⟨5858613010, 309237645312⟩, 35, [], 35⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5858613010 309237645312 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 159381 (mod 8388608): B = 5875422994 (mod 309237645312), clock 35, endpoint 198743591 + 10460353203 z. -/
def route856 : Chain :=
  ⟨⟨5875422994, 309237645312⟩, 35, [], 35⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875422994 309237645312 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 159432 (mod 8388608): B = 5877303058 (mod 309237645312), clock 35, endpoint 66269063 + 3486784401 z. -/
def route857 : Chain :=
  ⟨⟨5877303058, 309237645312⟩, 35, [], 35⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5877303058 309237645312 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 159503 (mod 8388608): B = 5879920402 (mod 309237645312), clock 35, endpoint 66298574 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨5879920402, 309237645312⟩, 35, [], 35⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879920402 309237645312 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 159860 (mod 8388608): B = 5893080850 (mod 309237645312), clock 35, endpoint 598022669 + 31381059609 z. -/
def route859 : Chain :=
  ⟨⟨5893080850, 309237645312⟩, 35, [], 35⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5893080850 309237645312 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 159969 (mod 8388608): B = 5897099026 (mod 309237645312), clock 35, endpoint 66492272 + 3486784401 z. -/
def route860 : Chain :=
  ⟨⟨5897099026, 309237645312⟩, 35, [], 35⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5897099026 309237645312 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 160201 (mod 8388608): B = 5905651474 (mod 309237645312), clock 35, endpoint 199766108 + 10460353203 z. -/
def route861 : Chain :=
  ⟨⟨5905651474, 309237645312⟩, 35, [], 35⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905651474 309237645312 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 160685 (mod 8388608): B = 5923493650 (mod 309237645312), clock 35, endpoint 601108922 + 31381059609 z. -/
def route862 : Chain :=
  ⟨⟨5923493650, 309237645312⟩, 35, [], 35⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923493650 309237645312 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 160900 (mod 8388608): B = 5931419410 (mod 309237645312), clock 35, endpoint 200637740 + 10460353203 z. -/
def route863 : Chain :=
  ⟨⟨5931419410, 309237645312⟩, 35, [], 35⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5931419410 309237645312 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 160967 (mod 8388608): B = 5933889298 (mod 309237645312), clock 35, endpoint 200721287 + 10460353203 z. -/
def route864 : Chain :=
  ⟨⟨5933889298, 309237645312⟩, 35, [], 35⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5933889298 309237645312 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 161080 (mod 8388608): B = 5938054930 (mod 309237645312), clock 35, endpoint 16269837734 + 847288609443 z. -/
def route865 : Chain :=
  ⟨⟨5938054930, 309237645312⟩, 35, [], 35⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5938054930 309237645312 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 161111 (mod 8388608): B = 5939197714 (mod 309237645312), clock 35, endpoint 602702552 + 31381059609 z. -/
def route866 : Chain :=
  ⟨⟨5939197714, 309237645312⟩, 35, [], 35⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5939197714 309237645312 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 161154 (mod 8388608): B = 5940782866 (mod 309237645312), clock 35, endpoint 66984824 + 3486784401 z. -/
def route867 : Chain :=
  ⟨⟨5940782866, 309237645312⟩, 35, [], 35⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5940782866 309237645312 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 161204 (mod 8388608): B = 5942626066 (mod 309237645312), clock 35, endpoint 22335203 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨5942626066, 309237645312⟩, 35, [], 35⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5942626066 309237645312 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 161279 (mod 8388608): B = 5945390866 (mod 309237645312), clock 35, endpoint 67036781 + 3486784401 z. -/
def route869 : Chain :=
  ⟨⟨5945390866, 309237645312⟩, 35, [], 35⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945390866 309237645312 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 161317 (mod 8388608): B = 5946791698 (mod 309237645312), clock 35, endpoint 67052576 + 3486784401 z. -/
def route870 : Chain :=
  ⟨⟨5946791698, 309237645312⟩, 35, [], 35⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5946791698 309237645312 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 161355 (mod 8388608): B = 5948192530 (mod 309237645312), clock 35, endpoint 67068371 + 3486784401 z. -/
def route871 : Chain :=
  ⟨⟨5948192530, 309237645312⟩, 35, [], 35⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5948192530 309237645312 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 161426 (mod 8388608): B = 5950809874 (mod 309237645312), clock 35, endpoint 603880940 + 31381059609 z. -/
def route872 : Chain :=
  ⟨⟨5950809874, 309237645312⟩, 35, [], 35⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5950809874 309237645312 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 161455 (mod 8388608): B = 5951878930 (mod 309237645312), clock 35, endpoint 603989426 + 31381059609 z. -/
def route873 : Chain :=
  ⟨⟨5951878930, 309237645312⟩, 35, [], 35⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5951878930 309237645312 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 161992 (mod 8388608): B = 5971674898 (mod 309237645312), clock 35, endpoint 22444382 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨5971674898, 309237645312⟩, 35, [], 35⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5971674898 309237645312 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 162006 (mod 8388608): B = 5972190994 (mod 309237645312), clock 35, endpoint 67338965 + 3486784401 z. -/
def route875 : Chain :=
  ⟨⟨5972190994, 309237645312⟩, 35, [], 35⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5972190994 309237645312 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 162186 (mod 8388608): B = 5978826514 (mod 309237645312), clock 35, endpoint 67413782 + 3486784401 z. -/
def route876 : Chain :=
  ⟨⟨5978826514, 309237645312⟩, 35, [], 35⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5978826514 309237645312 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 162241 (mod 8388608): B = 5980854034 (mod 309237645312), clock 35, endpoint 1820789351 + 94143178827 z. -/
def route877 : Chain :=
  ⟨⟨5980854034, 309237645312⟩, 35, [], 35⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5980854034 309237645312 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 162485 (mod 8388608): B = 5989848850 (mod 309237645312), clock 35, endpoint 607842569 + 31381059609 z. -/
def route878 : Chain :=
  ⟨⟨5989848850, 309237645312⟩, 35, [], 35⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5989848850 309237645312 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 162599 (mod 8388608): B = 5994051346 (mod 309237645312), clock 35, endpoint 608269034 + 31381059609 z. -/
def route879 : Chain :=
  ⟨⟨5994051346, 309237645312⟩, 35, [], 35⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5994051346 309237645312 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 162618 (mod 8388608): B = 5994751762 (mod 309237645312), clock 35, endpoint 202780037 + 10460353203 z. -/
def route880 : Chain :=
  ⟨⟨5994751762, 309237645312⟩, 35, [], 35⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5994751762 309237645312 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 162639 (mod 8388608): B = 5995525906 (mod 309237645312), clock 35, endpoint 608418668 + 31381059609 z. -/
def route881 : Chain :=
  ⟨⟨5995525906, 309237645312⟩, 35, [], 35⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995525906 309237645312 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 162778 (mod 8388608): B = 6000650002 (mod 309237645312), clock 35, endpoint 67659851 + 3486784401 z. -/
def route882 : Chain :=
  ⟨⟨6000650002, 309237645312⟩, 35, [], 35⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000650002 309237645312 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 162910 (mod 8388608): B = 6005516050 (mod 309237645312), clock 35, endpoint 7523858 + 387420489 z. -/
def route883 : Chain :=
  ⟨⟨6005516050, 309237645312⟩, 35, [], 35⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6005516050 309237645312 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 162933 (mod 8388608): B = 6006363922 (mod 309237645312), clock 35, endpoint 203172833 + 10460353203 z. -/
def route884 : Chain :=
  ⟨⟨6006363922, 309237645312⟩, 35, [], 35⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006363922 309237645312 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 163114 (mod 8388608): B = 6013036306 (mod 309237645312), clock 35, endpoint 203398535 + 10460353203 z. -/
def route885 : Chain :=
  ⟨⟨6013036306, 309237645312⟩, 35, [], 35⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6013036306 309237645312 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 163252 (mod 8388608): B = 6018123538 (mod 309237645312), clock 35, endpoint 7539653 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨6018123538, 309237645312⟩, 35, [], 35⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6018123538 309237645312 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 163328 (mod 8388608): B = 6020925202 (mod 309237645312), clock 35, endpoint 7543163 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨6020925202, 309237645312⟩, 35, [], 35⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6020925202 309237645312 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 163406 (mod 8388608): B = 6023800594 (mod 309237645312), clock 35, endpoint 611287949 + 31381059609 z. -/
def route888 : Chain :=
  ⟨⟨6023800594, 309237645312⟩, 35, [], 35⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6023800594 309237645312 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 163625 (mod 8388608): B = 6031873810 (mod 309237645312), clock 35, endpoint 68011913 + 3486784401 z. -/
def route889 : Chain :=
  ⟨⟨6031873810, 309237645312⟩, 35, [], 35⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6031873810 309237645312 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 163670 (mod 8388608): B = 6033532690 (mod 309237645312), clock 35, endpoint 7558958 + 387420489 z. -/
def route890 : Chain :=
  ⟨⟨6033532690, 309237645312⟩, 35, [], 35⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6033532690 309237645312 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 164054 (mod 8388608): B = 6047688466 (mod 309237645312), clock 35, endpoint 22730078 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨6047688466, 309237645312⟩, 35, [], 35⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6047688466 309237645312 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 164447 (mod 8388608): B = 6062176018 (mod 309237645312), clock 35, endpoint 22784528 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨6062176018, 309237645312⟩, 35, [], 35⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6062176018 309237645312 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 164532 (mod 8388608): B = 6065309458 (mod 309237645312), clock 35, endpoint 68388914 + 3486784401 z. -/
def route893 : Chain :=
  ⟨⟨6065309458, 309237645312⟩, 35, [], 35⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6065309458 309237645312 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 164620 (mod 8388608): B = 6068553490 (mod 309237645312), clock 35, endpoint 7602833 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨6068553490, 309237645312⟩, 35, [], 35⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6068553490 309237645312 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 164622 (mod 8388608): B = 6068627218 (mod 309237645312), clock 35, endpoint 205278968 + 10460353203 z. -/
def route895 : Chain :=
  ⟨⟨6068627218, 309237645312⟩, 35, [], 35⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6068627218 309237645312 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 164709 (mod 8388608): B = 6071834386 (mod 309237645312), clock 35, endpoint 205387454 + 10460353203 z. -/
def route896 : Chain :=
  ⟨⟨6071834386, 309237645312⟩, 35, [], 35⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6071834386 309237645312 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 164747 (mod 8388608): B = 6073235218 (mod 309237645312), clock 35, endpoint 205434839 + 10460353203 z. -/
def route897 : Chain :=
  ⟨⟨6073235218, 309237645312⟩, 35, [], 35⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6073235218 309237645312 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 164978 (mod 8388608): B = 6081750802 (mod 309237645312), clock 35, endpoint 5554517996 + 282429536481 z. -/
def route898 : Chain :=
  ⟨⟨6081750802, 309237645312⟩, 35, [], 35⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6081750802 309237645312 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 165160 (mod 8388608): B = 6088460050 (mod 309237645312), clock 35, endpoint 1853548535 + 94143178827 z. -/
def route899 : Chain :=
  ⟨⟨6088460050, 309237645312⟩, 35, [], 35⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6088460050 309237645312 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 165733 (mod 8388608): B = 6109583122 (mod 309237645312), clock 35, endpoint 5579937497 + 282429536481 z. -/
def route900 : Chain :=
  ⟨⟨6109583122, 309237645312⟩, 35, [], 35⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109583122 309237645312 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 165985 (mod 8388608): B = 6118872850 (mod 309237645312), clock 35, endpoint 206978591 + 10460353203 z. -/
def route901 : Chain :=
  ⟨⟨6118872850, 309237645312⟩, 35, [], 35⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6118872850 309237645312 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 166520 (mod 8388608): B = 6138595090 (mod 309237645312), clock 35, endpoint 69215240 + 3486784401 z. -/
def route902 : Chain :=
  ⟨⟨6138595090, 309237645312⟩, 35, [], 35⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6138595090 309237645312 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 166685 (mod 8388608): B = 6144677650 (mod 309237645312), clock 35, endpoint 1870663214 + 94143178827 z. -/
def route903 : Chain :=
  ⟨⟨6144677650, 309237645312⟩, 35, [], 35⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6144677650 309237645312 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 166721 (mod 8388608): B = 6146004754 (mod 309237645312), clock 35, endpoint 69298787 + 3486784401 z. -/
def route904 : Chain :=
  ⟨⟨6146004754, 309237645312⟩, 35, [], 35⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6146004754 309237645312 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 166744 (mod 8388608): B = 6146852626 (mod 309237645312), clock 35, endpoint 207925040 + 10460353203 z. -/
def route905 : Chain :=
  ⟨⟨6146852626, 309237645312⟩, 35, [], 35⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6146852626 309237645312 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 167025 (mod 8388608): B = 6157211410 (mod 309237645312), clock 35, endpoint 624826316 + 31381059609 z. -/
def route906 : Chain :=
  ⟨⟨6157211410, 309237645312⟩, 35, [], 35⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6157211410 309237645312 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 167313 (mod 8388608): B = 6167828242 (mod 309237645312), clock 35, endpoint 69544856 + 3486784401 z. -/
def route907 : Chain :=
  ⟨⟨6167828242, 309237645312⟩, 35, [], 35⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167828242 309237645312 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 167510 (mod 8388608): B = 6175090450 (mod 309237645312), clock 35, endpoint 23208914 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨6175090450, 309237645312⟩, 35, [], 35⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6175090450 309237645312 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 167693 (mod 8388608): B = 6181836562 (mod 309237645312), clock 35, endpoint 1881975737 + 94143178827 z. -/
def route909 : Chain :=
  ⟨⟨6181836562, 309237645312⟩, 35, [], 35⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181836562 309237645312 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 168171 (mod 8388608): B = 6199457554 (mod 309237645312), clock 35, endpoint 629113403 + 31381059609 z. -/
def route910 : Chain :=
  ⟨⟨6199457554, 309237645312⟩, 35, [], 35⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6199457554 309237645312 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 168207 (mod 8388608): B = 6200784658 (mod 309237645312), clock 35, endpoint 629248076 + 31381059609 z. -/
def route911 : Chain :=
  ⟨⟨6200784658, 309237645312⟩, 35, [], 35⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6200784658 309237645312 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 168307 (mod 8388608): B = 6204471058 (mod 309237645312), clock 35, endpoint 69958019 + 3486784401 z. -/
def route912 : Chain :=
  ⟨⟨6204471058, 309237645312⟩, 35, [], 35⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6204471058 309237645312 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 168553 (mod 8388608): B = 6213539602 (mod 309237645312), clock 35, endpoint 630542432 + 31381059609 z. -/
def route913 : Chain :=
  ⟨⟨6213539602, 309237645312⟩, 35, [], 35⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6213539602 309237645312 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 168658 (mod 8388608): B = 6217410322 (mod 309237645312), clock 35, endpoint 630935228 + 31381059609 z. -/
def route914 : Chain :=
  ⟨⟨6217410322, 309237645312⟩, 35, [], 35⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6217410322 309237645312 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 169127 (mod 8388608): B = 6234699538 (mod 309237645312), clock 35, endpoint 70298858 + 3486784401 z. -/
def route915 : Chain :=
  ⟨⟨6234699538, 309237645312⟩, 35, [], 35⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6234699538 309237645312 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 169581 (mod 8388608): B = 6251435794 (mod 309237645312), clock 35, endpoint 1903164275 + 94143178827 z. -/
def route916 : Chain :=
  ⟨⟨6251435794, 309237645312⟩, 35, [], 35⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6251435794 309237645312 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 169851 (mod 8388608): B = 6261389074 (mod 309237645312), clock 35, endpoint 23533265 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨6261389074, 309237645312⟩, 35, [], 35⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6261389074 309237645312 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 169961 (mod 8388608): B = 6265444114 (mod 309237645312), clock 35, endpoint 211936547 + 10460353203 z. -/
def route918 : Chain :=
  ⟨⟨6265444114, 309237645312⟩, 35, [], 35⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6265444114 309237645312 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 169991 (mod 8388608): B = 6266550034 (mod 309237645312), clock 35, endpoint 635921867 + 31381059609 z. -/
def route919 : Chain :=
  ⟨⟨6266550034, 309237645312⟩, 35, [], 35⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6266550034 309237645312 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 170079 (mod 8388608): B = 6269794066 (mod 309237645312), clock 35, endpoint 23564855 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨6269794066, 309237645312⟩, 35, [], 35⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6269794066 309237645312 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 170173 (mod 8388608): B = 6273259282 (mod 309237645312), clock 35, endpoint 1909808138 + 94143178827 z. -/
def route921 : Chain :=
  ⟨⟨6273259282, 309237645312⟩, 35, [], 35⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273259282 309237645312 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 170450 (mod 8388608): B = 6283470610 (mod 309237645312), clock 35, endpoint 1912916837 + 94143178827 z. -/
def route922 : Chain :=
  ⟨⟨6283470610, 309237645312⟩, 35, [], 35⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6283470610 309237645312 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 170530 (mod 8388608): B = 6286419730 (mod 309237645312), clock 35, endpoint 23627342 + 1162261467 z. -/
def route923 : Chain :=
  ⟨⟨6286419730, 309237645312⟩, 35, [], 35⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6286419730 309237645312 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 170648 (mod 8388608): B = 6290769682 (mod 309237645312), clock 35, endpoint 638379650 + 31381059609 z. -/
def route924 : Chain :=
  ⟨⟨6290769682, 309237645312⟩, 35, [], 35⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290769682 309237645312 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 171066 (mod 8388608): B = 6306178834 (mod 309237645312), clock 35, endpoint 71104817 + 3486784401 z. -/
def route925 : Chain :=
  ⟨⟨6306178834, 309237645312⟩, 35, [], 35⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6306178834 309237645312 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 172061 (mod 8388608): B = 6342858514 (mod 309237645312), clock 35, endpoint 5792990015 + 282429536481 z. -/
def route926 : Chain :=
  ⟨⟨6342858514, 309237645312⟩, 35, [], 35⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6342858514 309237645312 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 172268 (mod 8388608): B = 6350489362 (mod 309237645312), clock 35, endpoint 23868146 + 1162261467 z. -/
def route927 : Chain :=
  ⟨⟨6350489362, 309237645312⟩, 35, [], 35⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350489362 309237645312 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 172382 (mod 8388608): B = 6354691858 (mod 309237645312), clock 35, endpoint 23883941 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨6354691858, 309237645312⟩, 35, [], 35⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6354691858 309237645312 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 172903 (mod 8388608): B = 6373898002 (mod 309237645312), clock 35, endpoint 215605136 + 10460353203 z. -/
def route929 : Chain :=
  ⟨⟨6373898002, 309237645312⟩, 35, [], 35⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6373898002 309237645312 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 173095 (mod 8388608): B = 6380975890 (mod 309237645312), clock 35, endpoint 1942600988 + 94143178827 z. -/
def route930 : Chain :=
  ⟨⟨6380975890, 309237645312⟩, 35, [], 35⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380975890 309237645312 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 173217 (mod 8388608): B = 6385473298 (mod 309237645312), clock 35, endpoint 647990057 + 31381059609 z. -/
def route931 : Chain :=
  ⟨⟨6385473298, 309237645312⟩, 35, [], 35⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6385473298 309237645312 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 173718 (mod 8388608): B = 6403942162 (mod 309237645312), clock 35, endpoint 8023016 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨6403942162, 309237645312⟩, 35, [], 35⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403942162 309237645312 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 174271 (mod 8388608): B = 6424327954 (mod 309237645312), clock 35, endpoint 217310993 + 10460353203 z. -/
def route933 : Chain :=
  ⟨⟨6424327954, 309237645312⟩, 35, [], 35⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6424327954 309237645312 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 174441 (mod 8388608): B = 6430594834 (mod 309237645312), clock 35, endpoint 652568933 + 31381059609 z. -/
def route934 : Chain :=
  ⟨⟨6430594834, 309237645312⟩, 35, [], 35⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6430594834 309237645312 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 174936 (mod 8388608): B = 6448842514 (mod 309237645312), clock 35, endpoint 218140229 + 10460353203 z. -/
def route935 : Chain :=
  ⟨⟨6448842514, 309237645312⟩, 35, [], 35⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6448842514 309237645312 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 174971 (mod 8388608): B = 6450132754 (mod 309237645312), clock 35, endpoint 72727958 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨6450132754, 309237645312⟩, 35, [], 35⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6450132754 309237645312 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 175150 (mod 8388608): B = 6456731410 (mod 309237645312), clock 35, endpoint 72802361 + 3486784401 z. -/
def route937 : Chain :=
  ⟨⟨6456731410, 309237645312⟩, 35, [], 35⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6456731410 309237645312 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 175251 (mod 8388608): B = 6460454674 (mod 309237645312), clock 35, endpoint 218533025 + 10460353203 z. -/
def route938 : Chain :=
  ⟨⟨6460454674, 309237645312⟩, 35, [], 35⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6460454674 309237645312 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 175615 (mod 8388608): B = 6473873170 (mod 309237645312), clock 35, endpoint 1970882300 + 94143178827 z. -/
def route939 : Chain :=
  ⟨⟨6473873170, 309237645312⟩, 35, [], 35⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6473873170 309237645312 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 176157 (mod 8388608): B = 6493853458 (mod 309237645312), clock 35, endpoint 5930895062 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨6493853458, 309237645312⟩, 35, [], 35⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6493853458 309237645312 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 176223 (mod 8388608): B = 6496286482 (mod 309237645312), clock 35, endpoint 219745082 + 10460353203 z. -/
def route941 : Chain :=
  ⟨⟨6496286482, 309237645312⟩, 35, [], 35⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6496286482 309237645312 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 176617 (mod 8388608): B = 6510810898 (mod 309237645312), clock 35, endpoint 660709163 + 31381059609 z. -/
def route942 : Chain :=
  ⟨⟨6510810898, 309237645312⟩, 35, [], 35⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510810898 309237645312 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 176899 (mod 8388608): B = 6521206546 (mod 309237645312), clock 35, endpoint 73529345 + 3486784401 z. -/
def route943 : Chain :=
  ⟨⟨6521206546, 309237645312⟩, 35, [], 35⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6521206546 309237645312 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 176962 (mod 8388608): B = 6523528978 (mod 309237645312), clock 35, endpoint 1985999330 + 94143178827 z. -/
def route944 : Chain :=
  ⟨⟨6523528978, 309237645312⟩, 35, [], 35⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6523528978 309237645312 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 177057 (mod 8388608): B = 6527031058 (mod 309237645312), clock 35, endpoint 662355164 + 31381059609 z. -/
def route945 : Chain :=
  ⟨⟨6527031058, 309237645312⟩, 35, [], 35⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6527031058 309237645312 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 177085 (mod 8388608): B = 6528063250 (mod 309237645312), clock 35, endpoint 220819970 + 10460353203 z. -/
def route946 : Chain :=
  ⟨⟨6528063250, 309237645312⟩, 35, [], 35⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6528063250 309237645312 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 177124 (mod 8388608): B = 6529500946 (mod 309237645312), clock 35, endpoint 662605805 + 31381059609 z. -/
def route947 : Chain :=
  ⟨⟨6529500946, 309237645312⟩, 35, [], 35⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6529500946 309237645312 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 177138 (mod 8388608): B = 6530017042 (mod 309237645312), clock 35, endpoint 73628687 + 3486784401 z. -/
def route948 : Chain :=
  ⟨⟨6530017042, 309237645312⟩, 35, [], 35⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6530017042 309237645312 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 177150 (mod 8388608): B = 6530459410 (mod 309237645312), clock 35, endpoint 24544559 + 1162261467 z. -/
def route949 : Chain :=
  ⟨⟨6530459410, 309237645312⟩, 35, [], 35⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6530459410 309237645312 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 177302 (mod 8388608): B = 6536062738 (mod 309237645312), clock 35, endpoint 24565619 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨6536062738, 309237645312⟩, 35, [], 35⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6536062738 309237645312 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 177444 (mod 8388608): B = 6541297426 (mod 309237645312), clock 35, endpoint 24585293 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨6541297426, 309237645312⟩, 35, [], 35⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6541297426 309237645312 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 177602 (mod 8388608): B = 6547121938 (mod 309237645312), clock 35, endpoint 5979545651 + 282429536481 z. -/
def route952 : Chain :=
  ⟨⟨6547121938, 309237645312⟩, 35, [], 35⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6547121938 309237645312 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 177775 (mod 8388608): B = 6553499410 (mod 309237645312), clock 35, endpoint 665041139 + 31381059609 z. -/
def route953 : Chain :=
  ⟨⟨6553499410, 309237645312⟩, 35, [], 35⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6553499410 309237645312 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 177934 (mod 8388608): B = 6559360786 (mod 309237645312), clock 35, endpoint 221878649 + 10460353203 z. -/
def route954 : Chain :=
  ⟨⟨6559360786, 309237645312⟩, 35, [], 35⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6559360786 309237645312 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 178002 (mod 8388608): B = 6561867538 (mod 309237645312), clock 35, endpoint 665890328 + 31381059609 z. -/
def route955 : Chain :=
  ⟨⟨6561867538, 309237645312⟩, 35, [], 35⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6561867538 309237645312 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 178132 (mod 8388608): B = 6566659858 (mod 309237645312), clock 35, endpoint 74041850 + 3486784401 z. -/
def route956 : Chain :=
  ⟨⟨6566659858, 309237645312⟩, 35, [], 35⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6566659858 309237645312 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 178313 (mod 8388608): B = 6573332242 (mod 309237645312), clock 35, endpoint 24705695 + 1162261467 z. -/
def route957 : Chain :=
  ⟨⟨6573332242, 309237645312⟩, 35, [], 35⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6573332242 309237645312 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 178754 (mod 8388608): B = 6589589266 (mod 309237645312), clock 35, endpoint 222901166 + 10460353203 z. -/
def route958 : Chain :=
  ⟨⟨6589589266, 309237645312⟩, 35, [], 35⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6589589266 309237645312 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 179039 (mod 8388608): B = 6600095506 (mod 309237645312), clock 35, endpoint 74418851 + 3486784401 z. -/
def route959 : Chain :=
  ⟨⟨6600095506, 309237645312⟩, 35, [], 35⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6600095506 309237645312 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 179084 (mod 8388608): B = 6601754386 (mod 309237645312), clock 35, endpoint 8270840 + 387420489 z. -/
def route960 : Chain :=
  ⟨⟨6601754386, 309237645312⟩, 35, [], 35⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6601754386 309237645312 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 179262 (mod 8388608): B = 6608316178 (mod 309237645312), clock 35, endpoint 670603880 + 31381059609 z. -/
def route961 : Chain :=
  ⟨⟨6608316178, 309237645312⟩, 35, [], 35⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6608316178 309237645312 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 179523 (mod 8388608): B = 6617937682 (mod 309237645312), clock 35, endpoint 223860086 + 10460353203 z. -/
def route962 : Chain :=
  ⟨⟨6617937682, 309237645312⟩, 35, [], 35⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6617937682 309237645312 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 179565 (mod 8388608): B = 6619485970 (mod 309237645312), clock 35, endpoint 2015212124 + 94143178827 z. -/
def route963 : Chain :=
  ⟨⟨6619485970, 309237645312⟩, 35, [], 35⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6619485970 309237645312 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 179643 (mod 8388608): B = 6622361362 (mod 309237645312), clock 35, endpoint 24889970 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨6622361362, 309237645312⟩, 35, [], 35⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6622361362 309237645312 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 179725 (mod 8388608): B = 6625384210 (mod 309237645312), clock 35, endpoint 672335921 + 31381059609 z. -/
def route965 : Chain :=
  ⟨⟨6625384210, 309237645312⟩, 35, [], 35⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6625384210 309237645312 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 180333 (mod 8388608): B = 6647797522 (mod 309237645312), clock 35, endpoint 2023831190 + 94143178827 z. -/
def route966 : Chain :=
  ⟨⟨6647797522, 309237645312⟩, 35, [], 35⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647797522 309237645312 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 180364 (mod 8388608): B = 6648940306 (mod 309237645312), clock 35, endpoint 74969597 + 3486784401 z. -/
def route967 : Chain :=
  ⟨⟨6648940306, 309237645312⟩, 35, [], 35⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6648940306 309237645312 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 180530 (mod 8388608): B = 6655059730 (mod 309237645312), clock 35, endpoint 225115787 + 10460353203 z. -/
def route968 : Chain :=
  ⟨⟨6655059730, 309237645312⟩, 35, [], 35⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6655059730 309237645312 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 180644 (mod 8388608): B = 6659262226 (mod 309237645312), clock 35, endpoint 225257942 + 10460353203 z. -/
def route969 : Chain :=
  ⟨⟨6659262226, 309237645312⟩, 35, [], 35⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6659262226 309237645312 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 180925 (mod 8388608): B = 6669621010 (mod 309237645312), clock 35, endpoint 2030475053 + 94143178827 z. -/
def route970 : Chain :=
  ⟨⟨6669621010, 309237645312⟩, 35, [], 35⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6669621010 309237645312 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 181019 (mod 8388608): B = 6673086226 (mod 309237645312), clock 35, endpoint 2031529997 + 94143178827 z. -/
def route971 : Chain :=
  ⟨⟨6673086226, 309237645312⟩, 35, [], 35⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6673086226 309237645312 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 181293 (mod 8388608): B = 6683186962 (mod 309237645312), clock 35, endpoint 75355742 + 3486784401 z. -/
def route972 : Chain :=
  ⟨⟨6683186962, 309237645312⟩, 35, [], 35⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6683186962 309237645312 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 181469 (mod 8388608): B = 6689675026 (mod 309237645312), clock 35, endpoint 678860075 + 31381059609 z. -/
def route973 : Chain :=
  ⟨⟨6689675026, 309237645312⟩, 35, [], 35⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6689675026 309237645312 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 181684 (mod 8388608): B = 6697600786 (mod 309237645312), clock 35, endpoint 679664378 + 31381059609 z. -/
def route974 : Chain :=
  ⟨⟨6697600786, 309237645312⟩, 35, [], 35⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6697600786 309237645312 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 182268 (mod 8388608): B = 6719129362 (mod 309237645312), clock 35, endpoint 227283023 + 10460353203 z. -/
def route975 : Chain :=
  ⟨⟨6719129362, 309237645312⟩, 35, [], 35⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6719129362 309237645312 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 182309 (mod 8388608): B = 6720640786 (mod 309237645312), clock 35, endpoint 682002443 + 31381059609 z. -/
def route976 : Chain :=
  ⟨⟨6720640786, 309237645312⟩, 35, [], 35⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6720640786 309237645312 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 182667 (mod 8388608): B = 6733838098 (mod 309237645312), clock 35, endpoint 75926855 + 3486784401 z. -/
def route977 : Chain :=
  ⟨⟨6733838098, 309237645312⟩, 35, [], 35⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6733838098 309237645312 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 182971 (mod 8388608): B = 6745044754 (mod 309237645312), clock 35, endpoint 76053215 + 3486784401 z. -/
def route978 : Chain :=
  ⟨⟨6745044754, 309237645312⟩, 35, [], 35⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6745044754 309237645312 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 183020 (mod 8388608): B = 6746851090 (mod 309237645312), clock 35, endpoint 76073582 + 3486784401 z. -/
def route979 : Chain :=
  ⟨⟨6746851090, 309237645312⟩, 35, [], 35⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6746851090 309237645312 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 183092 (mod 8388608): B = 6749505298 (mod 309237645312), clock 35, endpoint 2818649 + 129140163 z. -/
def route980 : Chain :=
  ⟨⟨6749505298, 309237645312⟩, 35, [], 35⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6749505298 309237645312 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 183183 (mod 8388608): B = 6752859922 (mod 309237645312), clock 35, endpoint 76141334 + 3486784401 z. -/
def route981 : Chain :=
  ⟨⟨6752859922, 309237645312⟩, 35, [], 35⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752859922 309237645312 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 183248 (mod 8388608): B = 6755256082 (mod 309237645312), clock 35, endpoint 76168352 + 3486784401 z. -/
def route982 : Chain :=
  ⟨⟨6755256082, 309237645312⟩, 35, [], 35⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6755256082 309237645312 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 183964 (mod 8388608): B = 6781650706 (mod 309237645312), clock 35, endpoint 76465964 + 3486784401 z. -/
def route983 : Chain :=
  ⟨⟨6781650706, 309237645312⟩, 35, [], 35⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6781650706 309237645312 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 184658 (mod 8388608): B = 6807234322 (mod 309237645312), clock 35, endpoint 2072369549 + 94143178827 z. -/
def route984 : Chain :=
  ⟨⟨6807234322, 309237645312⟩, 35, [], 35⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6807234322 309237645312 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 184743 (mod 8388608): B = 6810367762 (mod 309237645312), clock 35, endpoint 230369276 + 10460353203 z. -/
def route985 : Chain :=
  ⟨⟨6810367762, 309237645312⟩, 35, [], 35⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6810367762 309237645312 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 185035 (mod 8388608): B = 6821132050 (mod 309237645312), clock 35, endpoint 76911131 + 3486784401 z. -/
def route986 : Chain :=
  ⟨⟨6821132050, 309237645312⟩, 35, [], 35⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6821132050 309237645312 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 185451 (mod 8388608): B = 6836467474 (mod 309237645312), clock 35, endpoint 2081269181 + 94143178827 z. -/
def route987 : Chain :=
  ⟨⟨6836467474, 309237645312⟩, 35, [], 35⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6836467474 309237645312 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 185795 (mod 8388608): B = 6849148690 (mod 309237645312), clock 35, endpoint 8580782 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨6849148690, 309237645312⟩, 35, [], 35⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6849148690 309237645312 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 185972 (mod 8388608): B = 6855673618 (mod 309237645312), clock 35, endpoint 231901805 + 10460353203 z. -/
def route989 : Chain :=
  ⟨⟨6855673618, 309237645312⟩, 35, [], 35⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6855673618 309237645312 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 186056 (mod 8388608): B = 6858770194 (mod 309237645312), clock 35, endpoint 77335517 + 3486784401 z. -/
def route990 : Chain :=
  ⟨⟨6858770194, 309237645312⟩, 35, [], 35⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858770194 309237645312 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 186105 (mod 8388608): B = 6860576530 (mod 309237645312), clock 35, endpoint 77355884 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨6860576530, 309237645312⟩, 35, [], 35⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6860576530 309237645312 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 186119 (mod 8388608): B = 6861092626 (mod 309237645312), clock 35, endpoint 2088765974 + 94143178827 z. -/
def route992 : Chain :=
  ⟨⟨6861092626, 309237645312⟩, 35, [], 35⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6861092626 309237645312 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 186356 (mod 8388608): B = 6869829394 (mod 309237645312), clock 35, endpoint 232380641 + 10460353203 z. -/
def route993 : Chain :=
  ⟨⟨6869829394, 309237645312⟩, 35, [], 35⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6869829394 309237645312 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 186449 (mod 8388608): B = 6873257746 (mod 309237645312), clock 35, endpoint 8610986 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨6873257746, 309237645312⟩, 35, [], 35⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6873257746 309237645312 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 186849 (mod 8388608): B = 6888003346 (mod 309237645312), clock 35, endpoint 77665133 + 3486784401 z. -/
def route995 : Chain :=
  ⟨⟨6888003346, 309237645312⟩, 35, [], 35⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6888003346 309237645312 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 186901 (mod 8388608): B = 6889920274 (mod 309237645312), clock 35, endpoint 233060240 + 10460353203 z. -/
def route996 : Chain :=
  ⟨⟨6889920274, 309237645312⟩, 35, [], 35⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6889920274 309237645312 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 187303 (mod 8388608): B = 6904739602 (mod 309237645312), clock 35, endpoint 2102053700 + 94143178827 z. -/
def route997 : Chain :=
  ⟨⟨6904739602, 309237645312⟩, 35, [], 35⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6904739602 309237645312 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 187354 (mod 8388608): B = 6906619666 (mod 309237645312), clock 35, endpoint 77875040 + 3486784401 z. -/
def route998 : Chain :=
  ⟨⟨6906619666, 309237645312⟩, 35, [], 35⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6906619666 309237645312 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 187528 (mod 8388608): B = 6913034002 (mod 309237645312), clock 35, endpoint 77947364 + 3486784401 z. -/
def route999 : Chain :=
  ⟨⟨6913034002, 309237645312⟩, 35, [], 35⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6913034002 309237645312 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 187696 (mod 8388608): B = 6919227154 (mod 309237645312), clock 35, endpoint 78017195 + 3486784401 z. -/
def route1000 : Chain :=
  ⟨⟨6919227154, 309237645312⟩, 35, [], 35⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6919227154 309237645312 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 188344 (mod 8388608): B = 6943115026 (mod 309237645312), clock 35, endpoint 2113736573 + 94143178827 z. -/
def route1001 : Chain :=
  ⟨⟨6943115026, 309237645312⟩, 35, [], 35⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6943115026 309237645312 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 188375 (mod 8388608): B = 6944257810 (mod 309237645312), clock 35, endpoint 78299426 + 3486784401 z. -/
def route1002 : Chain :=
  ⟨⟨6944257810, 309237645312⟩, 35, [], 35⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6944257810 309237645312 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 188414 (mod 8388608): B = 6945695506 (mod 309237645312), clock 35, endpoint 26105213 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨6945695506, 309237645312⟩, 35, [], 35⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6945695506 309237645312 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 188490 (mod 8388608): B = 6948497170 (mod 309237645312), clock 35, endpoint 26115743 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨6948497170, 309237645312⟩, 35, [], 35⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6948497170 309237645312 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 188565 (mod 8388608): B = 6951261970 (mod 309237645312), clock 35, endpoint 78378401 + 3486784401 z. -/
def route1005 : Chain :=
  ⟨⟨6951261970, 309237645312⟩, 35, [], 35⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6951261970 309237645312 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 188573 (mod 8388608): B = 6951556882 (mod 309237645312), clock 35, endpoint 705435527 + 31381059609 z. -/
def route1006 : Chain :=
  ⟨⟨6951556882, 309237645312⟩, 35, [], 35⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6951556882 309237645312 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 188605 (mod 8388608): B = 6952736530 (mod 309237645312), clock 35, endpoint 705555236 + 31381059609 z. -/
def route1007 : Chain :=
  ⟨⟨6952736530, 309237645312⟩, 35, [], 35⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6952736530 309237645312 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 189240 (mod 8388608): B = 6976145170 (mod 309237645312), clock 35, endpoint 235976906 + 10460353203 z. -/
def route1008 : Chain :=
  ⟨⟨6976145170, 309237645312⟩, 35, [], 35⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6976145170 309237645312 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 189296 (mod 8388608): B = 6978209554 (mod 309237645312), clock 35, endpoint 2124420635 + 94143178827 z. -/
def route1009 : Chain :=
  ⟨⟨6978209554, 309237645312⟩, 35, [], 35⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6978209554 309237645312 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 190042 (mod 8388608): B = 7005710098 (mod 309237645312), clock 35, endpoint 236976977 + 10460353203 z. -/
def route1010 : Chain :=
  ⟨⟨7005710098, 309237645312⟩, 35, [], 35⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7005710098 309237645312 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 190168 (mod 8388608): B = 7010354962 (mod 309237645312), clock 35, endpoint 6402620558 + 282429536481 z. -/
def route1011 : Chain :=
  ⟨⟨7010354962, 309237645312⟩, 35, [], 35⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7010354962 309237645312 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 190712 (mod 8388608): B = 7030408978 (mod 309237645312), clock 35, endpoint 2140312025 + 94143178827 z. -/
def route1012 : Chain :=
  ⟨⟨7030408978, 309237645312⟩, 35, [], 35⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030408978 309237645312 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 191248 (mod 8388608): B = 7050168082 (mod 309237645312), clock 35, endpoint 79493609 + 3486784401 z. -/
def route1013 : Chain :=
  ⟨⟨7050168082, 309237645312⟩, 35, [], 35⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7050168082 309237645312 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 191255 (mod 8388608): B = 7050426130 (mod 309237645312), clock 35, endpoint 238489553 + 10460353203 z. -/
def route1014 : Chain :=
  ⟨⟨7050426130, 309237645312⟩, 35, [], 35⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7050426130 309237645312 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 191847 (mod 8388608): B = 7072249618 (mod 309237645312), clock 35, endpoint 239227760 + 10460353203 z. -/
def route1015 : Chain :=
  ⟨⟨7072249618, 309237645312⟩, 35, [], 35⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7072249618 309237645312 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 191979 (mod 8388608): B = 7077115666 (mod 309237645312), clock 35, endpoint 239392361 + 10460353203 z. -/
def route1016 : Chain :=
  ⟨⟨7077115666, 309237645312⟩, 35, [], 35⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7077115666 309237645312 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 192017 (mod 8388608): B = 7078516498 (mod 309237645312), clock 35, endpoint 239439746 + 10460353203 z. -/
def route1017 : Chain :=
  ⟨⟨7078516498, 309237645312⟩, 35, [], 35⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7078516498 309237645312 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 192122 (mod 8388608): B = 7082387218 (mod 309237645312), clock 35, endpoint 718712030 + 31381059609 z. -/
def route1018 : Chain :=
  ⟨⟨7082387218, 309237645312⟩, 35, [], 35⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7082387218 309237645312 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 192472 (mod 8388608): B = 7095289618 (mod 309237645312), clock 35, endpoint 720021350 + 31381059609 z. -/
def route1019 : Chain :=
  ⟨⟨7095289618, 309237645312⟩, 35, [], 35⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7095289618 309237645312 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 192487 (mod 8388608): B = 7095842578 (mod 309237645312), clock 35, endpoint 720077465 + 31381059609 z. -/
def route1020 : Chain :=
  ⟨⟨7095842578, 309237645312⟩, 35, [], 35⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7095842578 309237645312 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 192868 (mod 8388608): B = 7109887762 (mod 309237645312), clock 35, endpoint 26722325 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨7109887762, 309237645312⟩, 35, [], 35⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7109887762 309237645312 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 193003 (mod 8388608): B = 7114864402 (mod 309237645312), clock 35, endpoint 722007776 + 31381059609 z. -/
def route1022 : Chain :=
  ⟨⟨7114864402, 309237645312⟩, 35, [], 35⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7114864402 309237645312 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 193084 (mod 8388608): B = 7117850386 (mod 309237645312), clock 35, endpoint 80256755 + 3486784401 z. -/
def route1023 : Chain :=
  ⟨⟨7117850386, 309237645312⟩, 35, [], 35⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7117850386 309237645312 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 193095 (mod 8388608): B = 7118255890 (mod 309237645312), clock 35, endpoint 80261327 + 3486784401 z. -/
def route1024 : Chain :=
  ⟨⟨7118255890, 309237645312⟩, 35, [], 35⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7118255890 309237645312 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 193133 (mod 8388608): B = 7119656722 (mod 309237645312), clock 35, endpoint 80277122 + 3486784401 z. -/
def route1025 : Chain :=
  ⟨⟨7119656722, 309237645312⟩, 35, [], 35⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7119656722 309237645312 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 193162 (mod 8388608): B = 7120725778 (mod 309237645312), clock 35, endpoint 26763059 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨7120725778, 309237645312⟩, 35, [], 35⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7120725778 309237645312 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 193370 (mod 8388608): B = 7128393490 (mod 309237645312), clock 35, endpoint 80375633 + 3486784401 z. -/
def route1027 : Chain :=
  ⟨⟨7128393490, 309237645312⟩, 35, [], 35⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7128393490 309237645312 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 193624 (mod 8388608): B = 7137756946 (mod 309237645312), clock 35, endpoint 724330883 + 31381059609 z. -/
def route1028 : Chain :=
  ⟨⟨7137756946, 309237645312⟩, 35, [], 35⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7137756946 309237645312 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 193656 (mod 8388608): B = 7138936594 (mod 309237645312), clock 35, endpoint 26831504 + 1162261467 z. -/
def route1029 : Chain :=
  ⟨⟨7138936594, 309237645312⟩, 35, [], 35⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7138936594 309237645312 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 193839 (mod 8388608): B = 7145682706 (mod 309237645312), clock 35, endpoint 80570576 + 3486784401 z. -/
def route1030 : Chain :=
  ⟨⟨7145682706, 309237645312⟩, 35, [], 35⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7145682706 309237645312 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 193842 (mod 8388608): B = 7145793298 (mod 309237645312), clock 35, endpoint 241715468 + 10460353203 z. -/
def route1031 : Chain :=
  ⟨⟨7145793298, 309237645312⟩, 35, [], 35⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7145793298 309237645312 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 193884 (mod 8388608): B = 7147341586 (mod 309237645312), clock 35, endpoint 26863094 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨7147341586, 309237645312⟩, 35, [], 35⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7147341586 309237645312 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 194145 (mod 8388608): B = 7156963090 (mod 309237645312), clock 35, endpoint 26899256 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨7156963090, 309237645312⟩, 35, [], 35⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7156963090 309237645312 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 194301 (mod 8388608): B = 7162713874 (mod 309237645312), clock 35, endpoint 726863483 + 31381059609 z. -/
def route1034 : Chain :=
  ⟨⟨7162713874, 309237645312⟩, 35, [], 35⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7162713874 309237645312 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 194346 (mod 8388608): B = 7164372754 (mod 309237645312), clock 35, endpoint 8975702 + 387420489 z. -/
def route1035 : Chain :=
  ⟨⟨7164372754, 309237645312⟩, 35, [], 35⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7164372754 309237645312 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 194449 (mod 8388608): B = 7168169746 (mod 309237645312), clock 35, endpoint 26941376 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨7168169746, 309237645312⟩, 35, [], 35⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168169746 309237645312 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 194635 (mod 8388608): B = 7175026450 (mod 309237645312), clock 35, endpoint 242704316 + 10460353203 z. -/
def route1037 : Chain :=
  ⟨⟨7175026450, 309237645312⟩, 35, [], 35⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7175026450 309237645312 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 194769 (mod 8388608): B = 7179966226 (mod 309237645312), clock 35, endpoint 242871410 + 10460353203 z. -/
def route1038 : Chain :=
  ⟨⟨7179966226, 309237645312⟩, 35, [], 35⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7179966226 309237645312 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 194778 (mod 8388608): B = 7180298002 (mod 309237645312), clock 35, endpoint 242882633 + 10460353203 z. -/
def route1039 : Chain :=
  ⟨⟨7180298002, 309237645312⟩, 35, [], 35⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180298002 309237645312 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 194808 (mod 8388608): B = 7181403922 (mod 309237645312), clock 35, endpoint 728760125 + 31381059609 z. -/
def route1040 : Chain :=
  ⟨⟨7181403922, 309237645312⟩, 35, [], 35⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7181403922 309237645312 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 194904 (mod 8388608): B = 7184942866 (mod 309237645312), clock 35, endpoint 6562073270 + 282429536481 z. -/
def route1041 : Chain :=
  ⟨⟨7184942866, 309237645312⟩, 35, [], 35⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7184942866 309237645312 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 195174 (mod 8388608): B = 7194896146 (mod 309237645312), clock 35, endpoint 9013943 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨7194896146, 309237645312⟩, 35, [], 35⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7194896146 309237645312 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 195208 (mod 8388608): B = 7196149522 (mod 309237645312), clock 35, endpoint 730256492 + 31381059609 z. -/
def route1043 : Chain :=
  ⟨⟨7196149522, 309237645312⟩, 35, [], 35⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7196149522 309237645312 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 195334 (mod 8388608): B = 7200794386 (mod 309237645312), clock 35, endpoint 9021332 + 387420489 z. -/
def route1044 : Chain :=
  ⟨⟨7200794386, 309237645312⟩, 35, [], 35⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7200794386 309237645312 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 195399 (mod 8388608): B = 7203190546 (mod 309237645312), clock 35, endpoint 243657002 + 10460353203 z. -/
def route1045 : Chain :=
  ⟨⟨7203190546, 309237645312⟩, 35, [], 35⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7203190546 309237645312 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 195752 (mod 8388608): B = 7216203538 (mod 309237645312), clock 35, endpoint 244097183 + 10460353203 z. -/
def route1046 : Chain :=
  ⟨⟨7216203538, 309237645312⟩, 35, [], 35⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7216203538 309237645312 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 195906 (mod 8388608): B = 7221880594 (mod 309237645312), clock 35, endpoint 2198602946 + 94143178827 z. -/
def route1047 : Chain :=
  ⟨⟨7221880594, 309237645312⟩, 35, [], 35⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7221880594 309237645312 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 195992 (mod 8388608): B = 7225050898 (mod 309237645312), clock 35, endpoint 733189367 + 31381059609 z. -/
def route1048 : Chain :=
  ⟨⟨7225050898, 309237645312⟩, 35, [], 35⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7225050898 309237645312 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 196035 (mod 8388608): B = 7226636050 (mod 309237645312), clock 35, endpoint 27161120 + 1162261467 z. -/
def route1049 : Chain :=
  ⟨⟨7226636050, 309237645312⟩, 35, [], 35⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7226636050 309237645312 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 196111 (mod 8388608): B = 7229437714 (mod 309237645312), clock 35, endpoint 27171650 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨7229437714, 309237645312⟩, 35, [], 35⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7229437714 309237645312 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 196225 (mod 8388608): B = 7233640210 (mod 309237645312), clock 35, endpoint 27187445 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨7233640210, 309237645312⟩, 35, [], 35⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7233640210 309237645312 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 196246 (mod 8388608): B = 7234414354 (mod 309237645312), clock 35, endpoint 9063452 + 387420489 z. -/
def route1052 : Chain :=
  ⟨⟨7234414354, 309237645312⟩, 35, [], 35⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7234414354 309237645312 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 196348 (mod 8388608): B = 7238174482 (mod 309237645312), clock 35, endpoint 81613460 + 3486784401 z. -/
def route1053 : Chain :=
  ⟨⟨7238174482, 309237645312⟩, 35, [], 35⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7238174482 309237645312 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 196424 (mod 8388608): B = 7240976146 (mod 309237645312), clock 35, endpoint 81645050 + 3486784401 z. -/
def route1054 : Chain :=
  ⟨⟨7240976146, 309237645312⟩, 35, [], 35⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7240976146 309237645312 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 197136 (mod 8388608): B = 7267223314 (mod 309237645312), clock 35, endpoint 737468975 + 31381059609 z. -/
def route1055 : Chain :=
  ⟨⟨7267223314, 309237645312⟩, 35, [], 35⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7267223314 309237645312 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 197432 (mod 8388608): B = 7278135058 (mod 309237645312), clock 35, endpoint 246192095 + 10460353203 z. -/
def route1056 : Chain :=
  ⟨⟨7278135058, 309237645312⟩, 35, [], 35⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7278135058 309237645312 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 197595 (mod 8388608): B = 7284143890 (mod 309237645312), clock 35, endpoint 246395351 + 10460353203 z. -/
def route1057 : Chain :=
  ⟨⟨7284143890, 309237645312⟩, 35, [], 35⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7284143890 309237645312 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 198082 (mod 8388608): B = 7302096658 (mod 309237645312), clock 35, endpoint 247002626 + 10460353203 z. -/
def route1058 : Chain :=
  ⟨⟨7302096658, 309237645312⟩, 35, [], 35⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7302096658 309237645312 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 198551 (mod 8388608): B = 7319385874 (mod 309237645312), clock 35, endpoint 2228287097 + 94143178827 z. -/
def route1059 : Chain :=
  ⟨⟨7319385874, 309237645312⟩, 35, [], 35⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7319385874 309237645312 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 198613 (mod 8388608): B = 7321671442 (mod 309237645312), clock 35, endpoint 82554923 + 3486784401 z. -/
def route1060 : Chain :=
  ⟨⟨7321671442, 309237645312⟩, 35, [], 35⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321671442 309237645312 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 198852 (mod 8388608): B = 7330481938 (mod 309237645312), clock 35, endpoint 82654265 + 3486784401 z. -/
def route1061 : Chain :=
  ⟨⟨7330481938, 309237645312⟩, 35, [], 35⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7330481938 309237645312 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 198855 (mod 8388608): B = 7330592530 (mod 309237645312), clock 35, endpoint 247966535 + 10460353203 z. -/
def route1062 : Chain :=
  ⟨⟨7330592530, 309237645312⟩, 35, [], 35⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7330592530 309237645312 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 198907 (mod 8388608): B = 7332509458 (mod 309237645312), clock 35, endpoint 248031377 + 10460353203 z. -/
def route1063 : Chain :=
  ⟨⟨7332509458, 309237645312⟩, 35, [], 35⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7332509458 309237645312 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 198924 (mod 8388608): B = 7333136146 (mod 309237645312), clock 35, endpoint 3062378 + 129140163 z. -/
def route1064 : Chain :=
  ⟨⟨7333136146, 309237645312⟩, 35, [], 35⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7333136146 309237645312 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 199183 (mod 8388608): B = 7342683922 (mod 309237645312), clock 35, endpoint 82791848 + 3486784401 z. -/
def route1065 : Chain :=
  ⟨⟨7342683922, 309237645312⟩, 35, [], 35⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7342683922 309237645312 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 199887 (mod 8388608): B = 7368636178 (mod 309237645312), clock 35, endpoint 249253409 + 10460353203 z. -/
def route1066 : Chain :=
  ⟨⟨7368636178, 309237645312⟩, 35, [], 35⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368636178 309237645312 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 199993 (mod 8388608): B = 7372543762 (mod 309237645312), clock 35, endpoint 748156763 + 31381059609 z. -/
def route1067 : Chain :=
  ⟨⟨7372543762, 309237645312⟩, 35, [], 35⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7372543762 309237645312 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 199997 (mod 8388608): B = 7372691218 (mod 309237645312), clock 35, endpoint 20200636595 + 847288609443 z. -/
def route1068 : Chain :=
  ⟨⟨7372691218, 309237645312⟩, 35, [], 35⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7372691218 309237645312 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 200174 (mod 8388608): B = 7379216146 (mod 309237645312), clock 35, endpoint 748833869 + 31381059609 z. -/
def route1069 : Chain :=
  ⟨⟨7379216146, 309237645312⟩, 35, [], 35⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7379216146 309237645312 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 200484 (mod 8388608): B = 7390643986 (mod 309237645312), clock 35, endpoint 249997853 + 10460353203 z. -/
def route1070 : Chain :=
  ⟨⟨7390643986, 309237645312⟩, 35, [], 35⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7390643986 309237645312 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 200973 (mod 8388608): B = 7408670482 (mod 309237645312), clock 35, endpoint 2255468573 + 94143178827 z. -/
def route1071 : Chain :=
  ⟨⟨7408670482, 309237645312⟩, 35, [], 35⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7408670482 309237645312 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 201057 (mod 8388608): B = 7411767058 (mod 309237645312), clock 35, endpoint 83570789 + 3486784401 z. -/
def route1072 : Chain :=
  ⟨⟨7411767058, 309237645312⟩, 35, [], 35⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7411767058 309237645312 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 201173 (mod 8388608): B = 7416043282 (mod 309237645312), clock 35, endpoint 27873002 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨7416043282, 309237645312⟩, 35, [], 35⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7416043282 309237645312 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 201211 (mod 8388608): B = 7417444114 (mod 309237645312), clock 35, endpoint 27878267 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨7417444114, 309237645312⟩, 35, [], 35⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7417444114 309237645312 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 201289 (mod 8388608): B = 7420319506 (mod 309237645312), clock 35, endpoint 2259014960 + 94143178827 z. -/
def route1075 : Chain :=
  ⟨⟨7420319506, 309237645312⟩, 35, [], 35⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7420319506 309237645312 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 201559 (mod 8388608): B = 7430272786 (mod 309237645312), clock 35, endpoint 754015034 + 31381059609 z. -/
def route1076 : Chain :=
  ⟨⟨7430272786, 309237645312⟩, 35, [], 35⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7430272786 309237645312 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 201743 (mod 8388608): B = 7437055762 (mod 309237645312), clock 35, endpoint 27951977 + 1162261467 z. -/
def route1077 : Chain :=
  ⟨⟨7437055762, 309237645312⟩, 35, [], 35⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7437055762 309237645312 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 201807 (mod 8388608): B = 7439415058 (mod 309237645312), clock 35, endpoint 754942781 + 31381059609 z. -/
def route1078 : Chain :=
  ⟨⟨7439415058, 309237645312⟩, 35, [], 35⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7439415058 309237645312 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 201815 (mod 8388608): B = 7439709970 (mod 309237645312), clock 35, endpoint 251657570 + 10460353203 z. -/
def route1079 : Chain :=
  ⟨⟨7439709970, 309237645312⟩, 35, [], 35⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7439709970 309237645312 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 201842 (mod 8388608): B = 7440705298 (mod 309237645312), clock 35, endpoint 251691239 + 10460353203 z. -/
def route1080 : Chain :=
  ⟨⟨7440705298, 309237645312⟩, 35, [], 35⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7440705298 309237645312 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 201888 (mod 8388608): B = 7442401042 (mod 309237645312), clock 35, endpoint 83916200 + 3486784401 z. -/
def route1081 : Chain :=
  ⟨⟨7442401042, 309237645312⟩, 35, [], 35⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7442401042 309237645312 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 201899 (mod 8388608): B = 7442806546 (mod 309237645312), clock 35, endpoint 83920772 + 3486784401 z. -/
def route1082 : Chain :=
  ⟨⟨7442806546, 309237645312⟩, 35, [], 35⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7442806546 309237645312 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 202426 (mod 8388608): B = 7462233874 (mod 309237645312), clock 35, endpoint 757258409 + 31381059609 z. -/
def route1083 : Chain :=
  ⟨⟨7462233874, 309237645312⟩, 35, [], 35⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7462233874 309237645312 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 202599 (mod 8388608): B = 7468611346 (mod 309237645312), clock 35, endpoint 252635195 + 10460353203 z. -/
def route1084 : Chain :=
  ⟨⟨7468611346, 309237645312⟩, 35, [], 35⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7468611346 309237645312 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 202612 (mod 8388608): B = 7469090578 (mod 309237645312), clock 35, endpoint 28072379 + 1162261467 z. -/
def route1085 : Chain :=
  ⟨⟨7469090578, 309237645312⟩, 35, [], 35⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7469090578 309237645312 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 202673 (mod 8388608): B = 7471339282 (mod 309237645312), clock 35, endpoint 252727472 + 10460353203 z. -/
def route1086 : Chain :=
  ⟨⟨7471339282, 309237645312⟩, 35, [], 35⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7471339282 309237645312 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 202809 (mod 8388608): B = 7476352786 (mod 309237645312), clock 35, endpoint 252897059 + 10460353203 z. -/
def route1087 : Chain :=
  ⟨⟨7476352786, 309237645312⟩, 35, [], 35⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7476352786 309237645312 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 203143 (mod 8388608): B = 7488665362 (mod 309237645312), clock 35, endpoint 759940643 + 31381059609 z. -/
def route1088 : Chain :=
  ⟨⟨7488665362, 309237645312⟩, 35, [], 35⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7488665362 309237645312 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 203724 (mod 8388608): B = 7510083346 (mod 309237645312), clock 35, endpoint 9408818 + 387420489 z. -/
def route1089 : Chain :=
  ⟨⟨7510083346, 309237645312⟩, 35, [], 35⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7510083346 309237645312 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 203749 (mod 8388608): B = 7511004946 (mod 309237645312), clock 35, endpoint 762207635 + 31381059609 z. -/
def route1090 : Chain :=
  ⟨⟨7511004946, 309237645312⟩, 35, [], 35⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511004946 309237645312 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 203751 (mod 8388608): B = 7511078674 (mod 309237645312), clock 35, endpoint 84690569 + 3486784401 z. -/
def route1091 : Chain :=
  ⟨⟨7511078674, 309237645312⟩, 35, [], 35⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511078674 309237645312 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 203889 (mod 8388608): B = 7516165906 (mod 309237645312), clock 35, endpoint 762731363 + 31381059609 z. -/
def route1092 : Chain :=
  ⟨⟨7516165906, 309237645312⟩, 35, [], 35⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7516165906 309237645312 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 203970 (mod 8388608): B = 7519151890 (mod 309237645312), clock 35, endpoint 28260533 + 1162261467 z. -/
def route1093 : Chain :=
  ⟨⟨7519151890, 309237645312⟩, 35, [], 35⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7519151890 309237645312 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 204046 (mod 8388608): B = 7521953554 (mod 309237645312), clock 35, endpoint 28271063 + 1162261467 z. -/
def route1094 : Chain :=
  ⟨⟨7521953554, 309237645312⟩, 35, [], 35⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7521953554 309237645312 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 204245 (mod 8388608): B = 7529289490 (mod 309237645312), clock 35, endpoint 84895904 + 3486784401 z. -/
def route1095 : Chain :=
  ⟨⟨7529289490, 309237645312⟩, 35, [], 35⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7529289490 309237645312 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 204283 (mod 8388608): B = 7530690322 (mod 309237645312), clock 35, endpoint 84911699 + 3486784401 z. -/
def route1096 : Chain :=
  ⟨⟨7530690322, 309237645312⟩, 35, [], 35⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7530690322 309237645312 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 204312 (mod 8388608): B = 7531759378 (mod 309237645312), clock 35, endpoint 28307918 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨7531759378, 309237645312⟩, 35, [], 35⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7531759378 309237645312 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 204457 (mod 8388608): B = 7537104658 (mod 309237645312), clock 35, endpoint 84984023 + 3486784401 z. -/
def route1098 : Chain :=
  ⟨⟨7537104658, 309237645312⟩, 35, [], 35⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7537104658 309237645312 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 204630 (mod 8388608): B = 7543482130 (mod 309237645312), clock 35, endpoint 85055933 + 3486784401 z. -/
def route1099 : Chain :=
  ⟨⟨7543482130, 309237645312⟩, 35, [], 35⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7543482130 309237645312 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 204833 (mod 8388608): B = 7550965522 (mod 309237645312), clock 35, endpoint 255420929 + 10460353203 z. -/
def route1100 : Chain :=
  ⟨⟨7550965522, 309237645312⟩, 35, [], 35⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7550965522 309237645312 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 205128 (mod 8388608): B = 7561840402 (mod 309237645312), clock 35, endpoint 2302099076 + 94143178827 z. -/
def route1101 : Chain :=
  ⟨⟨7561840402, 309237645312⟩, 35, [], 35⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7561840402 309237645312 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 205143 (mod 8388608): B = 7562393362 (mod 309237645312), clock 35, endpoint 767422469 + 31381059609 z. -/
def route1102 : Chain :=
  ⟨⟨7562393362, 309237645312⟩, 35, [], 35⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7562393362 309237645312 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 205341 (mod 8388608): B = 7569692434 (mod 309237645312), clock 35, endpoint 6913468523 + 282429536481 z. -/
def route1103 : Chain :=
  ⟨⟨7569692434, 309237645312⟩, 35, [], 35⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7569692434 309237645312 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 205382 (mod 8388608): B = 7571203858 (mod 309237645312), clock 35, endpoint 9485390 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨7571203858, 309237645312⟩, 35, [], 35⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7571203858 309237645312 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 205740 (mod 8388608): B = 7584401170 (mod 309237645312), clock 35, endpoint 256551932 + 10460353203 z. -/
def route1105 : Chain :=
  ⟨⟨7584401170, 309237645312⟩, 35, [], 35⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7584401170 309237645312 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 206119 (mod 8388608): B = 7598372626 (mod 309237645312), clock 35, endpoint 85674845 + 3486784401 z. -/
def route1106 : Chain :=
  ⟨⟨7598372626, 309237645312⟩, 35, [], 35⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7598372626 309237645312 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 206306 (mod 8388608): B = 7605266194 (mod 309237645312), clock 35, endpoint 257257721 + 10460353203 z. -/
def route1107 : Chain :=
  ⟨⟨7605266194, 309237645312⟩, 35, [], 35⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7605266194 309237645312 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 206309 (mod 8388608): B = 7605376786 (mod 309237645312), clock 35, endpoint 85753820 + 3486784401 z. -/
def route1108 : Chain :=
  ⟨⟨7605376786, 309237645312⟩, 35, [], 35⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7605376786 309237645312 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 206725 (mod 8388608): B = 7620712210 (mod 309237645312), clock 35, endpoint 2320021784 + 94143178827 z. -/
def route1109 : Chain :=
  ⟨⟨7620712210, 309237645312⟩, 35, [], 35⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620712210 309237645312 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 206919 (mod 8388608): B = 7627863826 (mod 309237645312), clock 35, endpoint 774066332 + 31381059609 z. -/
def route1110 : Chain :=
  ⟨⟨7627863826, 309237645312⟩, 35, [], 35⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7627863826 309237645312 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 207102 (mod 8388608): B = 7634609938 (mod 309237645312), clock 35, endpoint 86083436 + 3486784401 z. -/
def route1111 : Chain :=
  ⟨⟨7634609938, 309237645312⟩, 35, [], 35⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634609938 309237645312 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 207105 (mod 8388608): B = 7634720530 (mod 309237645312), clock 35, endpoint 258254048 + 10460353203 z. -/
def route1112 : Chain :=
  ⟨⟨7634720530, 309237645312⟩, 35, [], 35⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634720530 309237645312 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 207135 (mod 8388608): B = 7635826450 (mod 309237645312), clock 35, endpoint 774874370 + 31381059609 z. -/
def route1113 : Chain :=
  ⟨⟨7635826450, 309237645312⟩, 35, [], 35⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7635826450 309237645312 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 207143 (mod 8388608): B = 7636121362 (mod 309237645312), clock 35, endpoint 258301433 + 10460353203 z. -/
def route1114 : Chain :=
  ⟨⟨7636121362, 309237645312⟩, 35, [], 35⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7636121362 309237645312 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 207925 (mod 8388608): B = 7664949010 (mod 309237645312), clock 35, endpoint 259276565 + 10460353203 z. -/
def route1115 : Chain :=
  ⟨⟨7664949010, 309237645312⟩, 35, [], 35⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7664949010 309237645312 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 208267 (mod 8388608): B = 7677556498 (mod 309237645312), clock 35, endpoint 259703030 + 10460353203 z. -/
def route1116 : Chain :=
  ⟨⟨7677556498, 309237645312⟩, 35, [], 35⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7677556498 309237645312 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 208939 (mod 8388608): B = 7702329106 (mod 309237645312), clock 35, endpoint 260540993 + 10460353203 z. -/
def route1117 : Chain :=
  ⟨⟨7702329106, 309237645312⟩, 35, [], 35⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702329106 309237645312 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 209217 (mod 8388608): B = 7712577298 (mod 309237645312), clock 35, endpoint 782662952 + 31381059609 z. -/
def route1118 : Chain :=
  ⟨⟨7712577298, 309237645312⟩, 35, [], 35⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7712577298 309237645312 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 209324 (mod 8388608): B = 7716521746 (mod 309237645312), clock 35, endpoint 261021077 + 10460353203 z. -/
def route1119 : Chain :=
  ⟨⟨7716521746, 309237645312⟩, 35, [], 35⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7716521746 309237645312 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 209701 (mod 8388608): B = 7730419474 (mod 309237645312), clock 35, endpoint 261491186 + 10460353203 z. -/
def route1120 : Chain :=
  ⟨⟨7730419474, 309237645312⟩, 35, [], 35⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7730419474 309237645312 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 210053 (mod 8388608): B = 7743395602 (mod 309237645312), clock 35, endpoint 29103347 + 1162261467 z. -/
def route1121 : Chain :=
  ⟨⟨7743395602, 309237645312⟩, 35, [], 35⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7743395602 309237645312 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 210095 (mod 8388608): B = 7744943890 (mod 309237645312), clock 35, endpoint 785947475 + 31381059609 z. -/
def route1122 : Chain :=
  ⟨⟨7744943890, 309237645312⟩, 35, [], 35⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7744943890 309237645312 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 210357 (mod 8388608): B = 7754602258 (mod 309237645312), clock 35, endpoint 29145467 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨7754602258, 309237645312⟩, 35, [], 35⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7754602258 309237645312 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 210399 (mod 8388608): B = 7756150546 (mod 309237645312), clock 35, endpoint 787084715 + 31381059609 z. -/
def route1124 : Chain :=
  ⟨⟨7756150546, 309237645312⟩, 35, [], 35⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7756150546 309237645312 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 210768 (mod 8388608): B = 7769753362 (mod 309237645312), clock 35, endpoint 87607235 + 3486784401 z. -/
def route1125 : Chain :=
  ⟨⟨7769753362, 309237645312⟩, 35, [], 35⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7769753362 309237645312 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 211102 (mod 8388608): B = 7782065938 (mod 309237645312), clock 35, endpoint 263238194 + 10460353203 z. -/
def route1126 : Chain :=
  ⟨⟨7782065938, 309237645312⟩, 35, [], 35⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7782065938 309237645312 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 211263 (mod 8388608): B = 7788001042 (mod 309237645312), clock 35, endpoint 263438954 + 10460353203 z. -/
def route1127 : Chain :=
  ⟨⟨7788001042, 309237645312⟩, 35, [], 35⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7788001042 309237645312 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 211269 (mod 8388608): B = 7788222226 (mod 309237645312), clock 35, endpoint 263446436 + 10460353203 z. -/
def route1128 : Chain :=
  ⟨⟨7788222226, 309237645312⟩, 35, [], 35⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7788222226 309237645312 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 211307 (mod 8388608): B = 7789623058 (mod 309237645312), clock 35, endpoint 263493821 + 10460353203 z. -/
def route1129 : Chain :=
  ⟨⟨7789623058, 309237645312⟩, 35, [], 35⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7789623058 309237645312 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 211371 (mod 8388608): B = 7791982354 (mod 309237645312), clock 35, endpoint 87857876 + 3486784401 z. -/
def route1130 : Chain :=
  ⟨⟨7791982354, 309237645312⟩, 35, [], 35⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7791982354 309237645312 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 211556 (mod 8388608): B = 7798802194 (mod 309237645312), clock 35, endpoint 791412950 + 31381059609 z. -/
def route1131 : Chain :=
  ⟨⟨7798802194, 309237645312⟩, 35, [], 35⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7798802194 309237645312 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 212256 (mod 8388608): B = 7824606994 (mod 309237645312), clock 35, endpoint 88225733 + 3486784401 z. -/
def route1132 : Chain :=
  ⟨⟨7824606994, 309237645312⟩, 35, [], 35⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7824606994 309237645312 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 212323 (mod 8388608): B = 7827076882 (mod 309237645312), clock 35, endpoint 29417861 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨7827076882, 309237645312⟩, 35, [], 35⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7827076882 309237645312 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 212392 (mod 8388608): B = 7829620498 (mod 309237645312), clock 35, endpoint 88282262 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨7829620498, 309237645312⟩, 35, [], 35⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7829620498 309237645312 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 212702 (mod 8388608): B = 7841048338 (mod 309237645312), clock 35, endpoint 64451703017 + 2541865828329 z. -/
def route1135 : Chain :=
  ⟨⟨7841048338, 309237645312⟩, 35, [], 35⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7841048338 309237645312 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 212807 (mod 8388608): B = 7844919058 (mod 309237645312), clock 35, endpoint 796092833 + 31381059609 z. -/
def route1136 : Chain :=
  ⟨⟨7844919058, 309237645312⟩, 35, [], 35⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7844919058 309237645312 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 213378 (mod 8388608): B = 7865968402 (mod 309237645312), clock 35, endpoint 266076299 + 10460353203 z. -/
def route1137 : Chain :=
  ⟨⟨7865968402, 309237645312⟩, 35, [], 35⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7865968402 309237645312 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 213457 (mod 8388608): B = 7868880658 (mod 309237645312), clock 35, endpoint 7186719836 + 282429536481 z. -/
def route1138 : Chain :=
  ⟨⟨7868880658, 309237645312⟩, 35, [], 35⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7868880658 309237645312 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 213609 (mod 8388608): B = 7874483986 (mod 309237645312), clock 35, endpoint 799093046 + 31381059609 z. -/
def route1139 : Chain :=
  ⟨⟨7874483986, 309237645312⟩, 35, [], 35⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7874483986 309237645312 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 214239 (mod 8388608): B = 7897708306 (mod 309237645312), clock 35, endpoint 801449822 + 31381059609 z. -/
def route1140 : Chain :=
  ⟨⟨7897708306, 309237645312⟩, 35, [], 35⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897708306 309237645312 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 214282 (mod 8388608): B = 7899293458 (mod 309237645312), clock 35, endpoint 89067854 + 3486784401 z. -/
def route1141 : Chain :=
  ⟨⟨7899293458, 309237645312⟩, 35, [], 35⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7899293458 309237645312 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 214412 (mod 8388608): B = 7904085778 (mod 309237645312), clock 35, endpoint 802097012 + 31381059609 z. -/
def route1142 : Chain :=
  ⟨⟨7904085778, 309237645312⟩, 35, [], 35⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7904085778 309237645312 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 214763 (mod 8388608): B = 7917025042 (mod 309237645312), clock 35, endpoint 267803354 + 10460353203 z. -/
def route1143 : Chain :=
  ⟨⟨7917025042, 309237645312⟩, 35, [], 35⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7917025042 309237645312 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 214901 (mod 8388608): B = 7922112274 (mod 309237645312), clock 35, endpoint 89325146 + 3486784401 z. -/
def route1144 : Chain :=
  ⟨⟨7922112274, 309237645312⟩, 35, [], 35⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7922112274 309237645312 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 214912 (mod 8388608): B = 7922517778 (mod 309237645312), clock 35, endpoint 89329718 + 3486784401 z. -/
def route1145 : Chain :=
  ⟨⟨7922517778, 309237645312⟩, 35, [], 35⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7922517778 309237645312 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 214999 (mod 8388608): B = 7925724946 (mod 309237645312), clock 35, endpoint 89365880 + 3486784401 z. -/
def route1146 : Chain :=
  ⟨⟨7925724946, 309237645312⟩, 35, [], 35⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7925724946 309237645312 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 216072 (mod 8388608): B = 7965280018 (mod 309237645312), clock 35, endpoint 269435639 + 10460353203 z. -/
def route1147 : Chain :=
  ⟨⟨7965280018, 309237645312⟩, 35, [], 35⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7965280018 309237645312 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 216520 (mod 8388608): B = 7981795090 (mod 309237645312), clock 35, endpoint 809982848 + 31381059609 z. -/
def route1148 : Chain :=
  ⟨⟨7981795090, 309237645312⟩, 35, [], 35⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7981795090 309237645312 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 216544 (mod 8388608): B = 7982679826 (mod 309237645312), clock 35, endpoint 270024212 + 10460353203 z. -/
def route1149 : Chain :=
  ⟨⟨7982679826, 309237645312⟩, 35, [], 35⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7982679826 309237645312 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 217060 (mod 8388608): B = 8001701650 (mod 309237645312), clock 35, endpoint 2436008816 + 94143178827 z. -/
def route1150 : Chain :=
  ⟨⟨8001701650, 309237645312⟩, 35, [], 35⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8001701650 309237645312 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 217081 (mod 8388608): B = 8002475794 (mod 309237645312), clock 35, endpoint 30077093 + 1162261467 z. -/
def route1151 : Chain :=
  ⟨⟨8002475794, 309237645312⟩, 35, [], 35⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8002475794 309237645312 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 217275 (mod 8388608): B = 8009627410 (mod 309237645312), clock 35, endpoint 812807237 + 31381059609 z. -/
def route1152 : Chain :=
  ⟨⟨8009627410, 309237645312⟩, 35, [], 35⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8009627410 309237645312 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 217796 (mod 8388608): B = 8028833554 (mod 309237645312), clock 35, endpoint 90528473 + 3486784401 z. -/
def route1153 : Chain :=
  ⟨⟨8028833554, 309237645312⟩, 35, [], 35⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8028833554 309237645312 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 217883 (mod 8388608): B = 8032040722 (mod 309237645312), clock 35, endpoint 90564635 + 3486784401 z. -/
def route1154 : Chain :=
  ⟨⟨8032040722, 309237645312⟩, 35, [], 35⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8032040722 309237645312 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 218178 (mod 8388608): B = 8042915602 (mod 309237645312), clock 35, endpoint 30229085 + 1162261467 z. -/
def route1155 : Chain :=
  ⟨⟨8042915602, 309237645312⟩, 35, [], 35⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042915602 309237645312 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 218373 (mod 8388608): B = 8050104082 (mod 309237645312), clock 35, endpoint 272304920 + 10460353203 z. -/
def route1156 : Chain :=
  ⟨⟨8050104082, 309237645312⟩, 35, [], 35⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8050104082 309237645312 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 218448 (mod 8388608): B = 8052868882 (mod 309237645312), clock 35, endpoint 817195331 + 31381059609 z. -/
def route1157 : Chain :=
  ⟨⟨8052868882, 309237645312⟩, 35, [], 35⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8052868882 309237645312 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 218578 (mod 8388608): B = 8057661202 (mod 309237645312), clock 35, endpoint 817681646 + 31381059609 z. -/
def route1158 : Chain :=
  ⟨⟨8057661202, 309237645312⟩, 35, [], 35⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8057661202 309237645312 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 218584 (mod 8388608): B = 8057882386 (mod 309237645312), clock 35, endpoint 817704092 + 31381059609 z. -/
def route1159 : Chain :=
  ⟨⟨8057882386, 309237645312⟩, 35, [], 35⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8057882386 309237645312 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 218819 (mod 8388608): B = 8066545426 (mod 309237645312), clock 35, endpoint 30317897 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨8066545426, 309237645312⟩, 35, [], 35⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8066545426 309237645312 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 218836 (mod 8388608): B = 8067172114 (mod 309237645312), clock 35, endpoint 2455940405 + 94143178827 z. -/
def route1161 : Chain :=
  ⟨⟨8067172114, 309237645312⟩, 35, [], 35⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8067172114 309237645312 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 218925 (mod 8388608): B = 8070453010 (mod 309237645312), clock 35, endpoint 818979743 + 31381059609 z. -/
def route1162 : Chain :=
  ⟨⟨8070453010, 309237645312⟩, 35, [], 35⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8070453010 309237645312 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 219284 (mod 8388608): B = 8083687186 (mod 309237645312), clock 35, endpoint 91146971 + 3486784401 z. -/
def route1163 : Chain :=
  ⟨⟨8083687186, 309237645312⟩, 35, [], 35⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8083687186 309237645312 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 219378 (mod 8388608): B = 8087152402 (mod 309237645312), clock 35, endpoint 820674377 + 31381059609 z. -/
def route1164 : Chain :=
  ⟨⟨8087152402, 309237645312⟩, 35, [], 35⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8087152402 309237645312 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 219749 (mod 8388608): B = 8100828946 (mod 309237645312), clock 35, endpoint 2466186770 + 94143178827 z. -/
def route1165 : Chain :=
  ⟨⟨8100828946, 309237645312⟩, 35, [], 35⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8100828946 309237645312 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 220191 (mod 8388608): B = 8117122834 (mod 309237645312), clock 35, endpoint 91523972 + 3486784401 z. -/
def route1166 : Chain :=
  ⟨⟨8117122834, 309237645312⟩, 35, [], 35⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8117122834 309237645312 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 220234 (mod 8388608): B = 8118707986 (mod 309237645312), clock 35, endpoint 91541846 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨8118707986, 309237645312⟩, 35, [], 35⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8118707986 309237645312 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 220386 (mod 8388608): B = 8124311314 (mod 309237645312), clock 35, endpoint 91605026 + 3486784401 z. -/
def route1168 : Chain :=
  ⟨⟨8124311314, 309237645312⟩, 35, [], 35⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8124311314 309237645312 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 220395 (mod 8388608): B = 8124643090 (mod 309237645312), clock 35, endpoint 274826297 + 10460353203 z. -/
def route1169 : Chain :=
  ⟨⟨8124643090, 309237645312⟩, 35, [], 35⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8124643090 309237645312 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 220472 (mod 8388608): B = 8127481618 (mod 309237645312), clock 35, endpoint 2474300810 + 94143178827 z. -/
def route1170 : Chain :=
  ⟨⟨8127481618, 309237645312⟩, 35, [], 35⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8127481618 309237645312 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 220846 (mod 8388608): B = 8141268754 (mod 309237645312), clock 35, endpoint 2478498122 + 94143178827 z. -/
def route1171 : Chain :=
  ⟨⟨8141268754, 309237645312⟩, 35, [], 35⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8141268754 309237645312 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 221214 (mod 8388608): B = 8154834706 (mod 309237645312), clock 35, endpoint 10216577 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨8154834706, 309237645312⟩, 35, [], 35⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8154834706 309237645312 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 221223 (mod 8388608): B = 8155166482 (mod 309237645312), clock 35, endpoint 827576363 + 31381059609 z. -/
def route1173 : Chain :=
  ⟨⟨8155166482, 309237645312⟩, 35, [], 35⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8155166482 309237645312 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 221351 (mod 8388608): B = 8159885074 (mod 309237645312), clock 35, endpoint 276018401 + 10460353203 z. -/
def route1174 : Chain :=
  ⟨⟨8159885074, 309237645312⟩, 35, [], 35⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8159885074 309237645312 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 221362 (mod 8388608): B = 8160290578 (mod 309237645312), clock 35, endpoint 276032117 + 10460353203 z. -/
def route1175 : Chain :=
  ⟨⟨8160290578, 309237645312⟩, 35, [], 35⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160290578 309237645312 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 221386 (mod 8388608): B = 8161175314 (mod 309237645312), clock 35, endpoint 92020682 + 3486784401 z. -/
def route1176 : Chain :=
  ⟨⟨8161175314, 309237645312⟩, 35, [], 35⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8161175314 309237645312 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 221497 (mod 8388608): B = 8165267218 (mod 309237645312), clock 35, endpoint 7457412359 + 282429536481 z. -/
def route1177 : Chain :=
  ⟨⟨8165267218, 309237645312⟩, 35, [], 35⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8165267218 309237645312 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 221587 (mod 8388608): B = 8168584978 (mod 309237645312), clock 35, endpoint 828938063 + 31381059609 z. -/
def route1178 : Chain :=
  ⟨⟨8168584978, 309237645312⟩, 35, [], 35⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8168584978 309237645312 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 221611 (mod 8388608): B = 8169469714 (mod 309237645312), clock 35, endpoint 829027838 + 31381059609 z. -/
def route1179 : Chain :=
  ⟨⟨8169469714, 309237645312⟩, 35, [], 35⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169469714 309237645312 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 221656 (mod 8388608): B = 8171128594 (mod 309237645312), clock 35, endpoint 2487588536 + 94143178827 z. -/
def route1180 : Chain :=
  ⟨⟨8171128594, 309237645312⟩, 35, [], 35⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8171128594 309237645312 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 221981 (mod 8388608): B = 8183109394 (mod 309237645312), clock 35, endpoint 7473707777 + 282429536481 z. -/
def route1181 : Chain :=
  ⟨⟨8183109394, 309237645312⟩, 35, [], 35⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8183109394 309237645312 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 222479 (mod 8388608): B = 8201467666 (mod 309237645312), clock 35, endpoint 277424984 + 10460353203 z. -/
def route1182 : Chain :=
  ⟨⟨8201467666, 309237645312⟩, 35, [], 35⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8201467666 309237645312 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 222722 (mod 8388608): B = 8210425618 (mod 309237645312), clock 35, endpoint 92576000 + 3486784401 z. -/
def route1183 : Chain :=
  ⟨⟨8210425618, 309237645312⟩, 35, [], 35⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8210425618 309237645312 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 222836 (mod 8388608): B = 8214628114 (mod 309237645312), clock 35, endpoint 92623385 + 3486784401 z. -/
def route1184 : Chain :=
  ⟨⟨8214628114, 309237645312⟩, 35, [], 35⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8214628114 309237645312 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 222874 (mod 8388608): B = 8216028946 (mod 309237645312), clock 35, endpoint 92639180 + 3486784401 z. -/
def route1185 : Chain :=
  ⟨⟨8216028946, 309237645312⟩, 35, [], 35⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8216028946 309237645312 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 222972 (mod 8388608): B = 8219641618 (mod 309237645312), clock 35, endpoint 92679914 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨8219641618, 309237645312⟩, 35, [], 35⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8219641618 309237645312 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 223102 (mod 8388608): B = 8224433938 (mod 309237645312), clock 35, endpoint 92733950 + 3486784401 z. -/
def route1187 : Chain :=
  ⟨⟨8224433938, 309237645312⟩, 35, [], 35⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8224433938 309237645312 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 223249 (mod 8388608): B = 8229852946 (mod 309237645312), clock 35, endpoint 92795051 + 3486784401 z. -/
def route1188 : Chain :=
  ⟨⟨8229852946, 309237645312⟩, 35, [], 35⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8229852946 309237645312 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 223546 (mod 8388608): B = 8240801554 (mod 309237645312), clock 35, endpoint 2508799517 + 94143178827 z. -/
def route1189 : Chain :=
  ⟨⟨8240801554, 309237645312⟩, 35, [], 35⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8240801554 309237645312 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 223663 (mod 8388608): B = 8245114642 (mod 309237645312), clock 35, endpoint 278901398 + 10460353203 z. -/
def route1190 : Chain :=
  ⟨⟨8245114642, 309237645312⟩, 35, [], 35⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8245114642 309237645312 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 224007 (mod 8388608): B = 8257795858 (mod 309237645312), clock 35, endpoint 279330356 + 10460353203 z. -/
def route1191 : Chain :=
  ⟨⟨8257795858, 309237645312⟩, 35, [], 35⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8257795858 309237645312 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 224157 (mod 8388608): B = 8263325458 (mod 309237645312), clock 35, endpoint 2515656611 + 94143178827 z. -/
def route1192 : Chain :=
  ⟨⟨8263325458, 309237645312⟩, 35, [], 35⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8263325458 309237645312 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 224213 (mod 8388608): B = 8265389842 (mod 309237645312), clock 35, endpoint 279587234 + 10460353203 z. -/
def route1193 : Chain :=
  ⟨⟨8265389842, 309237645312⟩, 35, [], 35⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8265389842 309237645312 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 224289 (mod 8388608): B = 8268191506 (mod 309237645312), clock 35, endpoint 279682004 + 10460353203 z. -/
def route1194 : Chain :=
  ⟨⟨8268191506, 309237645312⟩, 35, [], 35⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8268191506 309237645312 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 224824 (mod 8388608): B = 8287913746 (mod 309237645312), clock 35, endpoint 93449711 + 3486784401 z. -/
def route1195 : Chain :=
  ⟨⟨8287913746, 309237645312⟩, 35, [], 35⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8287913746 309237645312 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 224912 (mod 8388608): B = 8291157778 (mod 309237645312), clock 35, endpoint 31162097 + 1162261467 z. -/
def route1196 : Chain :=
  ⟨⟨8291157778, 309237645312⟩, 35, [], 35⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8291157778 309237645312 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 224949 (mod 8388608): B = 8292521746 (mod 309237645312), clock 35, endpoint 93501668 + 3486784401 z. -/
def route1197 : Chain :=
  ⟨⟨8292521746, 309237645312⟩, 35, [], 35⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8292521746 309237645312 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 225025 (mod 8388608): B = 8295323410 (mod 309237645312), clock 35, endpoint 93533258 + 3486784401 z. -/
def route1198 : Chain :=
  ⟨⟨8295323410, 309237645312⟩, 35, [], 35⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8295323410 309237645312 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 225194 (mod 8388608): B = 8301553426 (mod 309237645312), clock 35, endpoint 280810511 + 10460353203 z. -/
def route1199 : Chain :=
  ⟨⟨8301553426, 309237645312⟩, 35, [], 35⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8301553426 309237645312 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 225244 (mod 8388608): B = 8303396626 (mod 309237645312), clock 35, endpoint 31208096 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨8303396626, 309237645312⟩, 35, [], 35⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8303396626 309237645312 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 225419 (mod 8388608): B = 8309847826 (mod 309237645312), clock 35, endpoint 281091080 + 10460353203 z. -/
def route1201 : Chain :=
  ⟨⟨8309847826, 309237645312⟩, 35, [], 35⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8309847826 309237645312 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 225764 (mod 8388608): B = 8322565906 (mod 309237645312), clock 35, endpoint 844563854 + 31381059609 z. -/
def route1202 : Chain :=
  ⟨⟨8322565906, 309237645312⟩, 35, [], 35⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8322565906 309237645312 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 225807 (mod 8388608): B = 8324151058 (mod 309237645312), clock 35, endpoint 93858302 + 3486784401 z. -/
def route1203 : Chain :=
  ⟨⟨8324151058, 309237645312⟩, 35, [], 35⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8324151058 309237645312 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 226478 (mod 8388608): B = 8348886802 (mod 309237645312), clock 35, endpoint 282411623 + 10460353203 z. -/
def route1204 : Chain :=
  ⟨⟨8348886802, 309237645312⟩, 35, [], 35⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348886802 309237645312 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 226556 (mod 8388608): B = 8351762194 (mod 309237645312), clock 35, endpoint 282508886 + 10460353203 z. -/
def route1205 : Chain :=
  ⟨⟨8351762194, 309237645312⟩, 35, [], 35⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351762194 309237645312 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 226565 (mod 8388608): B = 8352093970 (mod 309237645312), clock 35, endpoint 282520109 + 10460353203 z. -/
def route1206 : Chain :=
  ⟨⟨8352093970, 309237645312⟩, 35, [], 35⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8352093970 309237645312 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 226580 (mod 8388608): B = 8352646930 (mod 309237645312), clock 35, endpoint 10464401 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨8352646930, 309237645312⟩, 35, [], 35⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8352646930 309237645312 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 226694 (mod 8388608): B = 8356849426 (mod 309237645312), clock 35, endpoint 10469666 + 387420489 z. -/
def route1208 : Chain :=
  ⟨⟨8356849426, 309237645312⟩, 35, [], 35⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8356849426 309237645312 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 226898 (mod 8388608): B = 8364369682 (mod 309237645312), clock 35, endpoint 848806049 + 31381059609 z. -/
def route1209 : Chain :=
  ⟨⟨8364369682, 309237645312⟩, 35, [], 35⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8364369682 309237645312 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 227311 (mod 8388608): B = 8379594514 (mod 309237645312), clock 35, endpoint 283450349 + 10460353203 z. -/
def route1210 : Chain :=
  ⟨⟨8379594514, 309237645312⟩, 35, [], 35⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379594514 309237645312 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 227540 (mod 8388608): B = 8388036370 (mod 309237645312), clock 35, endpoint 851207717 + 31381059609 z. -/
def route1211 : Chain :=
  ⟨⟨8388036370, 309237645312⟩, 35, [], 35⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8388036370 309237645312 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 227568 (mod 8388608): B = 8389068562 (mod 309237645312), clock 35, endpoint 10510031 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨8389068562, 309237645312⟩, 35, [], 35⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389068562 309237645312 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 227668 (mod 8388608): B = 8392754962 (mod 309237645312), clock 35, endpoint 851686553 + 31381059609 z. -/
def route1213 : Chain :=
  ⟨⟨8392754962, 309237645312⟩, 35, [], 35⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8392754962 309237645312 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 227686 (mod 8388608): B = 8393418514 (mod 309237645312), clock 35, endpoint 31546442 + 1162261467 z. -/
def route1214 : Chain :=
  ⟨⟨8393418514, 309237645312⟩, 35, [], 35⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8393418514 309237645312 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 227724 (mod 8388608): B = 8394819346 (mod 309237645312), clock 35, endpoint 31551707 + 1162261467 z. -/
def route1215 : Chain :=
  ⟨⟨8394819346, 309237645312⟩, 35, [], 35⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8394819346 309237645312 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 227889 (mod 8388608): B = 8400901906 (mod 309237645312), clock 35, endpoint 31574567 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨8400901906, 309237645312⟩, 35, [], 35⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8400901906 309237645312 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 228151 (mod 8388608): B = 8410560274 (mod 309237645312), clock 35, endpoint 284497805 + 10460353203 z. -/
def route1217 : Chain :=
  ⟨⟨8410560274, 309237645312⟩, 35, [], 35⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8410560274 309237645312 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 228338 (mod 8388608): B = 8417453842 (mod 309237645312), clock 35, endpoint 94910330 + 3486784401 z. -/
def route1218 : Chain :=
  ⟨⟨8417453842, 309237645312⟩, 35, [], 35⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417453842 309237645312 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 228414 (mod 8388608): B = 8420255506 (mod 309237645312), clock 35, endpoint 94941920 + 3486784401 z. -/
def route1219 : Chain :=
  ⟨⟨8420255506, 309237645312⟩, 35, [], 35⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8420255506 309237645312 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 228417 (mod 8388608): B = 8420366098 (mod 309237645312), clock 35, endpoint 284829500 + 10460353203 z. -/
def route1220 : Chain :=
  ⟨⟨8420366098, 309237645312⟩, 35, [], 35⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8420366098 309237645312 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 228610 (mod 8388608): B = 8427480850 (mod 309237645312), clock 35, endpoint 7696894448 + 282429536481 z. -/
def route1221 : Chain :=
  ⟨⟨8427480850, 309237645312⟩, 35, [], 35⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8427480850 309237645312 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 228677 (mod 8388608): B = 8429950738 (mod 309237645312), clock 35, endpoint 855461135 + 31381059609 z. -/
def route1222 : Chain :=
  ⟨⟨8429950738, 309237645312⟩, 35, [], 35⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8429950738 309237645312 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 228758 (mod 8388608): B = 8432936722 (mod 309237645312), clock 35, endpoint 31694969 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨8432936722, 309237645312⟩, 35, [], 35⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8432936722 309237645312 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 228917 (mod 8388608): B = 8438798098 (mod 309237645312), clock 35, endpoint 856358954 + 31381059609 z. -/
def route1224 : Chain :=
  ⟨⟨8438798098, 309237645312⟩, 35, [], 35⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8438798098 309237645312 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 228952 (mod 8388608): B = 8440088338 (mod 309237645312), clock 35, endpoint 856489889 + 31381059609 z. -/
def route1225 : Chain :=
  ⟨⟨8440088338, 309237645312⟩, 35, [], 35⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8440088338 309237645312 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 229015 (mod 8388608): B = 8442410770 (mod 309237645312), clock 35, endpoint 7710530069 + 282429536481 z. -/
def route1226 : Chain :=
  ⟨⟨8442410770, 309237645312⟩, 35, [], 35⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8442410770 309237645312 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 229230 (mod 8388608): B = 8450336530 (mod 309237645312), clock 35, endpoint 285843287 + 10460353203 z. -/
def route1227 : Chain :=
  ⟨⟨8450336530, 309237645312⟩, 35, [], 35⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8450336530 309237645312 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 229790 (mod 8388608): B = 8470980370 (mod 309237645312), clock 35, endpoint 3537551 + 129140163 z. -/
def route1228 : Chain :=
  ⟨⟨8470980370, 309237645312⟩, 35, [], 35⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8470980370 309237645312 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 230175 (mod 8388608): B = 8485173010 (mod 309237645312), clock 35, endpoint 287021675 + 10460353203 z. -/
def route1229 : Chain :=
  ⟨⟨8485173010, 309237645312⟩, 35, [], 35⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8485173010 309237645312 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 230190 (mod 8388608): B = 8485725970 (mod 309237645312), clock 35, endpoint 95680127 + 3486784401 z. -/
def route1230 : Chain :=
  ⟨⟨8485725970, 309237645312⟩, 35, [], 35⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8485725970 309237645312 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 230695 (mod 8388608): B = 8504342290 (mod 309237645312), clock 35, endpoint 863010299 + 31381059609 z. -/
def route1231 : Chain :=
  ⟨⟨8504342290, 309237645312⟩, 35, [], 35⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8504342290 309237645312 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 230885 (mod 8388608): B = 8511346450 (mod 309237645312), clock 35, endpoint 95969009 + 3486784401 z. -/
def route1232 : Chain :=
  ⟨⟨8511346450, 309237645312⟩, 35, [], 35⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511346450 309237645312 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 230907 (mod 8388608): B = 8512157458 (mod 309237645312), clock 35, endpoint 95978153 + 3486784401 z. -/
def route1233 : Chain :=
  ⟨⟨8512157458, 309237645312⟩, 35, [], 35⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8512157458 309237645312 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 230945 (mod 8388608): B = 8513558290 (mod 309237645312), clock 35, endpoint 95993948 + 3486784401 z. -/
def route1234 : Chain :=
  ⟨⟨8513558290, 309237645312⟩, 35, [], 35⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8513558290 309237645312 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 231045 (mod 8388608): B = 8517244690 (mod 309237645312), clock 35, endpoint 864319619 + 31381059609 z. -/
def route1235 : Chain :=
  ⟨⟨8517244690, 309237645312⟩, 35, [], 35⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8517244690 309237645312 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 231184 (mod 8388608): B = 8522368786 (mod 309237645312), clock 35, endpoint 96093290 + 3486784401 z. -/
def route1236 : Chain :=
  ⟨⟨8522368786, 309237645312⟩, 35, [], 35⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8522368786 309237645312 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 231844 (mod 8388608): B = 8546699026 (mod 309237645312), clock 35, endpoint 289102871 + 10460353203 z. -/
def route1237 : Chain :=
  ⟨⟨8546699026, 309237645312⟩, 35, [], 35⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8546699026 309237645312 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 231913 (mod 8388608): B = 8549242642 (mod 309237645312), clock 35, endpoint 289188911 + 10460353203 z. -/
def route1238 : Chain :=
  ⟨⟨8549242642, 309237645312⟩, 35, [], 35⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549242642 309237645312 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 231931 (mod 8388608): B = 8549906194 (mod 309237645312), clock 35, endpoint 289211357 + 10460353203 z. -/
def route1239 : Chain :=
  ⟨⟨8549906194, 309237645312⟩, 35, [], 35⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549906194 309237645312 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 232274 (mod 8388608): B = 8562550546 (mod 309237645312), clock 35, endpoint 2606751605 + 94143178827 z. -/
def route1240 : Chain :=
  ⟨⟨8562550546, 309237645312⟩, 35, [], 35⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8562550546 309237645312 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 232314 (mod 8388608): B = 8564025106 (mod 309237645312), clock 35, endpoint 869066840 + 31381059609 z. -/
def route1241 : Chain :=
  ⟨⟨8564025106, 309237645312⟩, 35, [], 35⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8564025106 309237645312 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 232414 (mod 8388608): B = 8567711506 (mod 309237645312), clock 35, endpoint 289813646 + 10460353203 z. -/
def route1242 : Chain :=
  ⟨⟨8567711506, 309237645312⟩, 35, [], 35⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8567711506 309237645312 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 232506 (mod 8388608): B = 8571102994 (mod 309237645312), clock 35, endpoint 869785094 + 31381059609 z. -/
def route1243 : Chain :=
  ⟨⟨8571102994, 309237645312⟩, 35, [], 35⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8571102994 309237645312 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 232653 (mod 8388608): B = 8576522002 (mod 309237645312), clock 35, endpoint 2611005023 + 94143178827 z. -/
def route1244 : Chain :=
  ⟨⟨8576522002, 309237645312⟩, 35, [], 35⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576522002 309237645312 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 232697 (mod 8388608): B = 8578144018 (mod 309237645312), clock 35, endpoint 2611498826 + 94143178827 z. -/
def route1245 : Chain :=
  ⟨⟨8578144018, 309237645312⟩, 35, [], 35⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8578144018 309237645312 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 232876 (mod 8388608): B = 8584742674 (mod 309237645312), clock 35, endpoint 290389745 + 10460353203 z. -/
def route1246 : Chain :=
  ⟨⟨8584742674, 309237645312⟩, 35, [], 35⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8584742674 309237645312 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 233479 (mod 8388608): B = 8606971666 (mod 309237645312), clock 35, endpoint 291141668 + 10460353203 z. -/
def route1247 : Chain :=
  ⟨⟨8606971666, 309237645312⟩, 35, [], 35⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8606971666 309237645312 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 233582 (mod 8388608): B = 8610768658 (mod 309237645312), clock 35, endpoint 873810317 + 31381059609 z. -/
def route1248 : Chain :=
  ⟨⟨8610768658, 309237645312⟩, 35, [], 35⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610768658 309237645312 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 233696 (mod 8388608): B = 8614971154 (mod 309237645312), clock 35, endpoint 291412262 + 10460353203 z. -/
def route1249 : Chain :=
  ⟨⟨8614971154, 309237645312⟩, 35, [], 35⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8614971154 309237645312 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 234386 (mod 8388608): B = 8640407314 (mod 309237645312), clock 35, endpoint 292272671 + 10460353203 z. -/
def route1250 : Chain :=
  ⟨⟨8640407314, 309237645312⟩, 35, [], 35⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8640407314 309237645312 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 234732 (mod 8388608): B = 8653162258 (mod 309237645312), clock 35, endpoint 32522681 + 1162261467 z. -/
def route1251 : Chain :=
  ⟨⟨8653162258, 309237645312⟩, 35, [], 35⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8653162258 309237645312 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 234989 (mod 8388608): B = 8662636306 (mod 309237645312), clock 35, endpoint 2637221348 + 94143178827 z. -/
def route1252 : Chain :=
  ⟨⟨8662636306, 309237645312⟩, 35, [], 35⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8662636306 309237645312 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 235214 (mod 8388608): B = 8670930706 (mod 309237645312), clock 35, endpoint 97768388 + 3486784401 z. -/
def route1253 : Chain :=
  ⟨⟨8670930706, 309237645312⟩, 35, [], 35⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8670930706 309237645312 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 235324 (mod 8388608): B = 8674985746 (mod 309237645312), clock 35, endpoint 880326989 + 31381059609 z. -/
def route1254 : Chain :=
  ⟨⟨8674985746, 309237645312⟩, 35, [], 35⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8674985746 309237645312 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 235617 (mod 8388608): B = 8685786898 (mod 309237645312), clock 35, endpoint 293807693 + 10460353203 z. -/
def route1255 : Chain :=
  ⟨⟨8685786898, 309237645312⟩, 35, [], 35⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8685786898 309237645312 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 235952 (mod 8388608): B = 8698136338 (mod 309237645312), clock 35, endpoint 98075144 + 3486784401 z. -/
def route1256 : Chain :=
  ⟨⟨8698136338, 309237645312⟩, 35, [], 35⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8698136338 309237645312 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 235976 (mod 8388608): B = 8699021074 (mod 309237645312), clock 35, endpoint 32695040 + 1162261467 z. -/
def route1257 : Chain :=
  ⟨⟨8699021074, 309237645312⟩, 35, [], 35⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8699021074 309237645312 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 235985 (mod 8388608): B = 8699352850 (mod 309237645312), clock 35, endpoint 882799733 + 31381059609 z. -/
def route1258 : Chain :=
  ⟨⟨8699352850, 309237645312⟩, 35, [], 35⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8699352850 309237645312 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 236066 (mod 8388608): B = 8702338834 (mod 309237645312), clock 35, endpoint 98122529 + 3486784401 z. -/
def route1259 : Chain :=
  ⟨⟨8702338834, 309237645312⟩, 35, [], 35⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8702338834 309237645312 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 236166 (mod 8388608): B = 8706025234 (mod 309237645312), clock 35, endpoint 32721365 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨8706025234, 309237645312⟩, 35, [], 35⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8706025234 309237645312 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 236204 (mod 8388608): B = 8707426066 (mod 309237645312), clock 35, endpoint 32726630 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨8707426066, 309237645312⟩, 35, [], 35⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8707426066 309237645312 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 236235 (mod 8388608): B = 8708568850 (mod 309237645312), clock 35, endpoint 98192774 + 3486784401 z. -/
def route1262 : Chain :=
  ⟨⟨8708568850, 309237645312⟩, 35, [], 35⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8708568850 309237645312 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 236344 (mod 8388608): B = 8712587026 (mod 309237645312), clock 35, endpoint 884142722 + 31381059609 z. -/
def route1263 : Chain :=
  ⟨⟨8712587026, 309237645312⟩, 35, [], 35⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8712587026 309237645312 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 236432 (mod 8388608): B = 8715831058 (mod 309237645312), clock 35, endpoint 32758220 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨8715831058, 309237645312⟩, 35, [], 35⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8715831058 309237645312 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 236450 (mod 8388608): B = 8716494610 (mod 309237645312), clock 35, endpoint 214943039633 + 7625597484987 z. -/
def route1265 : Chain :=
  ⟨⟨8716494610, 309237645312⟩, 35, [], 35⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8716494610 309237645312 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 236765 (mod 8388608): B = 8728106770 (mod 309237645312), clock 35, endpoint 2657152937 + 94143178827 z. -/
def route1266 : Chain :=
  ⟨⟨8728106770, 309237645312⟩, 35, [], 35⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728106770 309237645312 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 236769 (mod 8388608): B = 8728254226 (mod 309237645312), clock 35, endpoint 32804912 + 1162261467 z. -/
def route1267 : Chain :=
  ⟨⟨8728254226, 309237645312⟩, 35, [], 35⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8728254226 309237645312 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 237020 (mod 8388608): B = 8737507090 (mod 309237645312), clock 35, endpoint 2660014748 + 94143178827 z. -/
def route1268 : Chain :=
  ⟨⟨8737507090, 309237645312⟩, 35, [], 35⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8737507090 309237645312 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 237199 (mod 8388608): B = 8744105746 (mod 309237645312), clock 35, endpoint 887341202 + 31381059609 z. -/
def route1269 : Chain :=
  ⟨⟨8744105746, 309237645312⟩, 35, [], 35⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8744105746 309237645312 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 237236 (mod 8388608): B = 8745469714 (mod 309237645312), clock 35, endpoint 10956539 + 387420489 z. -/
def route1270 : Chain :=
  ⟨⟨8745469714, 309237645312⟩, 35, [], 35⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8745469714 309237645312 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 237388 (mod 8388608): B = 8751073042 (mod 309237645312), clock 35, endpoint 10963559 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨8751073042, 309237645312⟩, 35, [], 35⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8751073042 309237645312 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 237528 (mod 8388608): B = 8756234002 (mod 309237645312), clock 35, endpoint 888571964 + 31381059609 z. -/
def route1272 : Chain :=
  ⟨⟨8756234002, 309237645312⟩, 35, [], 35⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8756234002 309237645312 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 238148 (mod 8388608): B = 8779089682 (mod 309237645312), clock 35, endpoint 296963777 + 10460353203 z. -/
def route1273 : Chain :=
  ⟨⟨8779089682, 309237645312⟩, 35, [], 35⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8779089682 309237645312 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 238702 (mod 8388608): B = 8799512338 (mod 309237645312), clock 35, endpoint 297654599 + 10460353203 z. -/
def route1274 : Chain :=
  ⟨⟨8799512338, 309237645312⟩, 35, [], 35⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8799512338 309237645312 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 238807 (mod 8388608): B = 8803383058 (mod 309237645312), clock 35, endpoint 297785531 + 10460353203 z. -/
def route1275 : Chain :=
  ⟨⟨8803383058, 309237645312⟩, 35, [], 35⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8803383058 309237645312 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 238858 (mod 8388608): B = 8805263122 (mod 309237645312), clock 35, endpoint 99283043 + 3486784401 z. -/
def route1276 : Chain :=
  ⟨⟨8805263122, 309237645312⟩, 35, [], 35⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8805263122 309237645312 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 238910 (mod 8388608): B = 8807180050 (mod 309237645312), clock 35, endpoint 893741906 + 31381059609 z. -/
def route1277 : Chain :=
  ⟨⟨8807180050, 309237645312⟩, 35, [], 35⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8807180050 309237645312 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 238951 (mod 8388608): B = 8808691474 (mod 309237645312), clock 35, endpoint 893895284 + 31381059609 z. -/
def route1278 : Chain :=
  ⟨⟨8808691474, 309237645312⟩, 35, [], 35⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8808691474 309237645312 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 238959 (mod 8388608): B = 8808986386 (mod 309237645312), clock 35, endpoint 297975071 + 10460353203 z. -/
def route1279 : Chain :=
  ⟨⟨8808986386, 309237645312⟩, 35, [], 35⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8808986386 309237645312 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 239197 (mod 8388608): B = 8817760018 (mod 309237645312), clock 35, endpoint 2684446643 + 94143178827 z. -/
def route1280 : Chain :=
  ⟨⟨8817760018, 309237645312⟩, 35, [], 35⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8817760018 309237645312 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 239285 (mod 8388608): B = 8821004050 (mod 309237645312), clock 35, endpoint 2685434249 + 94143178827 z. -/
def route1281 : Chain :=
  ⟨⟨8821004050, 309237645312⟩, 35, [], 35⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8821004050 309237645312 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 239400 (mod 8388608): B = 8825243410 (mod 309237645312), clock 35, endpoint 895574954 + 31381059609 z. -/
def route1282 : Chain :=
  ⟨⟨8825243410, 309237645312⟩, 35, [], 35⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8825243410 309237645312 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 239828 (mod 8388608): B = 8841021202 (mod 309237645312), clock 35, endpoint 299058689 + 10460353203 z. -/
def route1283 : Chain :=
  ⟨⟨8841021202, 309237645312⟩, 35, [], 35⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8841021202 309237645312 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 239858 (mod 8388608): B = 8842127122 (mod 309237645312), clock 35, endpoint 897288293 + 31381059609 z. -/
def route1284 : Chain :=
  ⟨⟨8842127122, 309237645312⟩, 35, [], 35⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8842127122 309237645312 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 239915 (mod 8388608): B = 8844228370 (mod 309237645312), clock 35, endpoint 299167175 + 10460353203 z. -/
def route1285 : Chain :=
  ⟨⟨8844228370, 309237645312⟩, 35, [], 35⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8844228370 309237645312 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 240021 (mod 8388608): B = 8848135954 (mod 309237645312), clock 35, endpoint 8081082551 + 282429536481 z. -/
def route1286 : Chain :=
  ⟨⟨8848135954, 309237645312⟩, 35, [], 35⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848135954 309237645312 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 240121 (mod 8388608): B = 8851822354 (mod 309237645312), clock 35, endpoint 299424053 + 10460353203 z. -/
def route1287 : Chain :=
  ⟨⟨8851822354, 309237645312⟩, 35, [], 35⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8851822354 309237645312 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 240479 (mod 8388608): B = 8865019666 (mod 309237645312), clock 35, endpoint 899611400 + 31381059609 z. -/
def route1288 : Chain :=
  ⟨⟨8865019666, 309237645312⟩, 35, [], 35⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8865019666 309237645312 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 240520 (mod 8388608): B = 8866531090 (mod 309237645312), clock 35, endpoint 99973865 + 3486784401 z. -/
def route1289 : Chain :=
  ⟨⟨8866531090, 309237645312⟩, 35, [], 35⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866531090 309237645312 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 240797 (mod 8388608): B = 8876742418 (mod 309237645312), clock 35, endpoint 2702403029 + 94143178827 z. -/
def route1290 : Chain :=
  ⟨⟨8876742418, 309237645312⟩, 35, [], 35⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8876742418 309237645312 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 240808 (mod 8388608): B = 8877147922 (mod 309237645312), clock 35, endpoint 100093574 + 3486784401 z. -/
def route1291 : Chain :=
  ⟨⟨8877147922, 309237645312⟩, 35, [], 35⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8877147922 309237645312 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 241038 (mod 8388608): B = 8885626642 (mod 309237645312), clock 35, endpoint 33396392 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨8885626642, 309237645312⟩, 35, [], 35⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885626642 309237645312 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 241302 (mod 8388608): B = 8895358738 (mod 309237645312), clock 35, endpoint 11144324 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨8895358738, 309237645312⟩, 35, [], 35⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8895358738 309237645312 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 241365 (mod 8388608): B = 8897681170 (mod 309237645312), clock 35, endpoint 300975284 + 10460353203 z. -/
def route1294 : Chain :=
  ⟨⟨8897681170, 309237645312⟩, 35, [], 35⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8897681170 309237645312 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 241441 (mod 8388608): B = 8900482834 (mod 309237645312), clock 35, endpoint 301070054 + 10460353203 z. -/
def route1295 : Chain :=
  ⟨⟨8900482834, 309237645312⟩, 35, [], 35⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8900482834 309237645312 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 241555 (mod 8388608): B = 8904685330 (mod 309237645312), clock 35, endpoint 301212209 + 10460353203 z. -/
def route1296 : Chain :=
  ⟨⟨8904685330, 309237645312⟩, 35, [], 35⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8904685330 309237645312 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 241883 (mod 8388608): B = 8916776722 (mod 309237645312), clock 35, endpoint 2714590928 + 94143178827 z. -/
def route1297 : Chain :=
  ⟨⟨8916776722, 309237645312⟩, 35, [], 35⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8916776722 309237645312 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 241939 (mod 8388608): B = 8918841106 (mod 309237645312), clock 35, endpoint 301691045 + 10460353203 z. -/
def route1298 : Chain :=
  ⟨⟨8918841106, 309237645312⟩, 35, [], 35⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8918841106 309237645312 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 241950 (mod 8388608): B = 8919246610 (mod 309237645312), clock 35, endpoint 33522752 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨8919246610, 309237645312⟩, 35, [], 35⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8919246610 309237645312 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 242146 (mod 8388608): B = 8926471954 (mod 309237645312), clock 35, endpoint 11183303 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨8926471954, 309237645312⟩, 35, [], 35⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8926471954 309237645312 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 242216 (mod 8388608): B = 8929052434 (mod 309237645312), clock 35, endpoint 302036456 + 10460353203 z. -/
def route1301 : Chain :=
  ⟨⟨8929052434, 309237645312⟩, 35, [], 35⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8929052434 309237645312 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 242526 (mod 8388608): B = 8940480274 (mod 309237645312), clock 35, endpoint 11200853 + 387420489 z. -/
def route1302 : Chain :=
  ⟨⟨8940480274, 309237645312⟩, 35, [], 35⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8940480274 309237645312 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 242944 (mod 8388608): B = 8955889426 (mod 309237645312), clock 35, endpoint 11220158 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨8955889426, 309237645312⟩, 35, [], 35⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8955889426 309237645312 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 243448 (mod 8388608): B = 8974468882 (mod 309237645312), clock 35, endpoint 910718174 + 31381059609 z. -/
def route1304 : Chain :=
  ⟨⟨8974468882, 309237645312⟩, 35, [], 35⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8974468882 309237645312 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 243628 (mod 8388608): B = 8981104402 (mod 309237645312), clock 35, endpoint 303797180 + 10460353203 z. -/
def route1305 : Chain :=
  ⟨⟨8981104402, 309237645312⟩, 35, [], 35⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8981104402 309237645312 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 243670 (mod 8388608): B = 8982652690 (mod 309237645312), clock 35, endpoint 33761063 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨8982652690, 309237645312⟩, 35, [], 35⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8982652690 309237645312 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 244200 (mod 8388608): B = 9002190610 (mod 309237645312), clock 35, endpoint 304510448 + 10460353203 z. -/
def route1307 : Chain :=
  ⟨⟨9002190610, 309237645312⟩, 35, [], 35⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9002190610 309237645312 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 244238 (mod 8388608): B = 9003591442 (mod 309237645312), clock 35, endpoint 304557833 + 10460353203 z. -/
def route1308 : Chain :=
  ⟨⟨9003591442, 309237645312⟩, 35, [], 35⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9003591442 309237645312 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 244262 (mod 8388608): B = 9004476178 (mod 309237645312), clock 35, endpoint 101529254 + 3486784401 z. -/
def route1309 : Chain :=
  ⟨⟨9004476178, 309237645312⟩, 35, [], 35⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9004476178 309237645312 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 244284 (mod 8388608): B = 9005287186 (mod 309237645312), clock 35, endpoint 101538398 + 3486784401 z. -/
def route1310 : Chain :=
  ⟨⟨9005287186, 309237645312⟩, 35, [], 35⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9005287186 309237645312 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 244390 (mod 8388608): B = 9009194770 (mod 309237645312), clock 35, endpoint 304747373 + 10460353203 z. -/
def route1311 : Chain :=
  ⟨⟨9009194770, 309237645312⟩, 35, [], 35⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9009194770 309237645312 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 244628 (mod 8388608): B = 9017968402 (mod 309237645312), clock 35, endpoint 33893795 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨9017968402, 309237645312⟩, 35, [], 35⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9017968402 309237645312 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 245138 (mod 8388608): B = 9036769042 (mod 309237645312), clock 35, endpoint 305680106 + 10460353203 z. -/
def route1313 : Chain :=
  ⟨⟨9036769042, 309237645312⟩, 35, [], 35⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9036769042 309237645312 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 245164 (mod 8388608): B = 9037727506 (mod 309237645312), clock 35, endpoint 917137586 + 31381059609 z. -/
def route1314 : Chain :=
  ⟨⟨9037727506, 309237645312⟩, 35, [], 35⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9037727506 309237645312 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 245801 (mod 8388608): B = 9061209874 (mod 309237645312), clock 35, endpoint 919520543 + 31381059609 z. -/
def route1315 : Chain :=
  ⟨⟨9061209874, 309237645312⟩, 35, [], 35⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9061209874 309237645312 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 245865 (mod 8388608): B = 9063569170 (mod 309237645312), clock 35, endpoint 8277839651 + 282429536481 z. -/
def route1316 : Chain :=
  ⟨⟨9063569170, 309237645312⟩, 35, [], 35⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9063569170 309237645312 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 245946 (mod 8388608): B = 9066555154 (mod 309237645312), clock 35, endpoint 102229220 + 3486784401 z. -/
def route1317 : Chain :=
  ⟨⟨9066555154, 309237645312⟩, 35, [], 35⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9066555154 309237645312 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 246055 (mod 8388608): B = 9070573330 (mod 309237645312), clock 35, endpoint 920470736 + 31381059609 z. -/
def route1318 : Chain :=
  ⟨⟨9070573330, 309237645312⟩, 35, [], 35⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9070573330 309237645312 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 246337 (mod 8388608): B = 9080968978 (mod 309237645312), clock 35, endpoint 102391742 + 3486784401 z. -/
def route1319 : Chain :=
  ⟨⟨9080968978, 309237645312⟩, 35, [], 35⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9080968978 309237645312 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 246815 (mod 8388608): B = 9098589970 (mod 309237645312), clock 35, endpoint 102590426 + 3486784401 z. -/
def route1320 : Chain :=
  ⟨⟨9098589970, 309237645312⟩, 35, [], 35⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9098589970 309237645312 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 246894 (mod 8388608): B = 9101502226 (mod 309237645312), clock 35, endpoint 307869788 + 10460353203 z. -/
def route1321 : Chain :=
  ⟨⟨9101502226, 309237645312⟩, 35, [], 35⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9101502226 309237645312 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 246907 (mod 8388608): B = 9101981458 (mod 309237645312), clock 35, endpoint 102628667 + 3486784401 z. -/
def route1322 : Chain :=
  ⟨⟨9101981458, 309237645312⟩, 35, [], 35⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9101981458 309237645312 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 246970 (mod 8388608): B = 9104303890 (mod 309237645312), clock 35, endpoint 307964558 + 10460353203 z. -/
def route1323 : Chain :=
  ⟨⟨9104303890, 309237645312⟩, 35, [], 35⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9104303890 309237645312 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 247052 (mod 8388608): B = 9107326738 (mod 309237645312), clock 35, endpoint 34229648 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨9107326738, 309237645312⟩, 35, [], 35⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9107326738 309237645312 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 247206 (mod 8388608): B = 9113003794 (mod 309237645312), clock 35, endpoint 102752948 + 3486784401 z. -/
def route1325 : Chain :=
  ⟨⟨9113003794, 309237645312⟩, 35, [], 35⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9113003794 309237645312 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 247517 (mod 8388608): B = 9124468498 (mod 309237645312), clock 35, endpoint 2777819852 + 94143178827 z. -/
def route1326 : Chain :=
  ⟨⟨9124468498, 309237645312⟩, 35, [], 35⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9124468498 309237645312 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 247558 (mod 8388608): B = 9125979922 (mod 309237645312), clock 35, endpoint 102899261 + 3486784401 z. -/
def route1327 : Chain :=
  ⟨⟨9125979922, 309237645312⟩, 35, [], 35⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9125979922 309237645312 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 247749 (mod 8388608): B = 9133020946 (mod 309237645312), clock 35, endpoint 926807843 + 31381059609 z. -/
def route1328 : Chain :=
  ⟨⟨9133020946, 309237645312⟩, 35, [], 35⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9133020946 309237645312 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 247783 (mod 8388608): B = 9134274322 (mod 309237645312), clock 35, endpoint 308978345 + 10460353203 z. -/
def route1329 : Chain :=
  ⟨⟨9134274322, 309237645312⟩, 35, [], 35⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9134274322 309237645312 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 247790 (mod 8388608): B = 9134532370 (mod 309237645312), clock 35, endpoint 308987075 + 10460353203 z. -/
def route1330 : Chain :=
  ⟨⟨9134532370, 309237645312⟩, 35, [], 35⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9134532370 309237645312 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 247852 (mod 8388608): B = 9136817938 (mod 309237645312), clock 35, endpoint 103021463 + 3486784401 z. -/
def route1331 : Chain :=
  ⟨⟨9136817938, 309237645312⟩, 35, [], 35⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9136817938 309237645312 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 247900 (mod 8388608): B = 9138587410 (mod 309237645312), clock 35, endpoint 103041416 + 3486784401 z. -/
def route1332 : Chain :=
  ⟨⟨9138587410, 309237645312⟩, 35, [], 35⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9138587410 309237645312 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 248146 (mod 8388608): B = 9147655954 (mod 309237645312), clock 35, endpoint 928292987 + 31381059609 z. -/
def route1333 : Chain :=
  ⟨⟨9147655954, 309237645312⟩, 35, [], 35⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9147655954 309237645312 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 248260 (mod 8388608): B = 9151858450 (mod 309237645312), clock 35, endpoint 928719452 + 31381059609 z. -/
def route1334 : Chain :=
  ⟨⟨9151858450, 309237645312⟩, 35, [], 35⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9151858450 309237645312 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 248705 (mod 8388608): B = 9168262930 (mod 309237645312), clock 35, endpoint 103376018 + 3486784401 z. -/
def route1335 : Chain :=
  ⟨⟨9168262930, 309237645312⟩, 35, [], 35⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9168262930 309237645312 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 248743 (mod 8388608): B = 9169663762 (mod 309237645312), clock 35, endpoint 103391813 + 3486784401 z. -/
def route1336 : Chain :=
  ⟨⟨9169663762, 309237645312⟩, 35, [], 35⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9169663762 309237645312 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 248859 (mod 8388608): B = 9173939986 (mod 309237645312), clock 35, endpoint 34480010 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨9173939986, 309237645312⟩, 35, [], 35⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9173939986 309237645312 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 248944 (mod 8388608): B = 9177073426 (mod 309237645312), clock 35, endpoint 103475360 + 3486784401 z. -/
def route1338 : Chain :=
  ⟨⟨9177073426, 309237645312⟩, 35, [], 35⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9177073426 309237645312 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 249422 (mod 8388608): B = 9194694418 (mod 309237645312), clock 35, endpoint 103674044 + 3486784401 z. -/
def route1339 : Chain :=
  ⟨⟨9194694418, 309237645312⟩, 35, [], 35⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9194694418 309237645312 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 249597 (mod 8388608): B = 9201145618 (mod 309237645312), clock 35, endpoint 311240351 + 10460353203 z. -/
def route1340 : Chain :=
  ⟨⟨9201145618, 309237645312⟩, 35, [], 35⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9201145618 309237645312 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 249699 (mod 8388608): B = 9204905746 (mod 309237645312), clock 35, endpoint 103789181 + 3486784401 z. -/
def route1341 : Chain :=
  ⟨⟨9204905746, 309237645312⟩, 35, [], 35⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9204905746 309237645312 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 249789 (mod 8388608): B = 9208223506 (mod 309237645312), clock 35, endpoint 2803317923 + 94143178827 z. -/
def route1342 : Chain :=
  ⟨⟨9208223506, 309237645312⟩, 35, [], 35⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9208223506 309237645312 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 249828 (mod 8388608): B = 9209661202 (mod 309237645312), clock 35, endpoint 2803755608 + 94143178827 z. -/
def route1343 : Chain :=
  ⟨⟨9209661202, 309237645312⟩, 35, [], 35⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9209661202 309237645312 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 249842 (mod 8388608): B = 9210177298 (mod 309237645312), clock 35, endpoint 34616207 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨9210177298, 309237645312⟩, 35, [], 35⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9210177298 309237645312 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 250120 (mod 8388608): B = 9220425490 (mod 309237645312), clock 35, endpoint 935677550 + 31381059609 z. -/
def route1345 : Chain :=
  ⟨⟨9220425490, 309237645312⟩, 35, [], 35⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9220425490 309237645312 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 250264 (mod 8388608): B = 9225733906 (mod 309237645312), clock 35, endpoint 936216245 + 31381059609 z. -/
def route1346 : Chain :=
  ⟨⟨9225733906, 309237645312⟩, 35, [], 35⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9225733906 309237645312 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 250690 (mod 8388608): B = 9241437970 (mod 309237645312), clock 35, endpoint 2813429612 + 94143178827 z. -/
def route1347 : Chain :=
  ⟨⟨9241437970, 309237645312⟩, 35, [], 35⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9241437970 309237645312 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 250791 (mod 8388608): B = 9245161234 (mod 309237645312), clock 35, endpoint 938187704 + 31381059609 z. -/
def route1348 : Chain :=
  ⟨⟨9245161234, 309237645312⟩, 35, [], 35⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9245161234 309237645312 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 250829 (mod 8388608): B = 9246562066 (mod 309237645312), clock 35, endpoint 938329859 + 31381059609 z. -/
def route1349 : Chain :=
  ⟨⟨9246562066, 309237645312⟩, 35, [], 35⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9246562066 309237645312 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 251096 (mod 8388608): B = 9256404754 (mod 309237645312), clock 35, endpoint 313109561 + 10460353203 z. -/
def route1350 : Chain :=
  ⟨⟨9256404754, 309237645312⟩, 35, [], 35⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9256404754 309237645312 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 251362 (mod 8388608): B = 9266210578 (mod 309237645312), clock 35, endpoint 34826807 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨9266210578, 309237645312⟩, 35, [], 35⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9266210578 309237645312 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 251565 (mod 8388608): B = 9273693970 (mod 309237645312), clock 35, endpoint 2823249512 + 94143178827 z. -/
def route1352 : Chain :=
  ⟨⟨9273693970, 309237645312⟩, 35, [], 35⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9273693970 309237645312 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 251604 (mod 8388608): B = 9275131666 (mod 309237645312), clock 35, endpoint 2823687197 + 94143178827 z. -/
def route1353 : Chain :=
  ⟨⟨9275131666, 309237645312⟩, 35, [], 35⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9275131666 309237645312 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 251656 (mod 8388608): B = 9277048594 (mod 309237645312), clock 35, endpoint 34867541 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨9277048594, 309237645312⟩, 35, [], 35⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9277048594 309237645312 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 251869 (mod 8388608): B = 9284900626 (mod 309237645312), clock 35, endpoint 314073470 + 10460353203 z. -/
def route1355 : Chain :=
  ⟨⟨9284900626, 309237645312⟩, 35, [], 35⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9284900626 309237645312 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 251945 (mod 8388608): B = 9287702290 (mod 309237645312), clock 35, endpoint 314168240 + 10460353203 z. -/
def route1356 : Chain :=
  ⟨⟨9287702290, 309237645312⟩, 35, [], 35⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9287702290 309237645312 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 251998 (mod 8388608): B = 9289656082 (mod 309237645312), clock 35, endpoint 34914926 + 1162261467 z. -/
def route1357 : Chain :=
  ⟨⟨9289656082, 309237645312⟩, 35, [], 35⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9289656082 309237645312 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 252188 (mod 8388608): B = 9296660242 (mod 309237645312), clock 35, endpoint 34941251 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨9296660242, 309237645312⟩, 35, [], 35⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296660242 309237645312 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 252215 (mod 8388608): B = 9297655570 (mod 309237645312), clock 35, endpoint 25474898621 + 847288609443 z. -/
def route1359 : Chain :=
  ⟨⟨9297655570, 309237645312⟩, 35, [], 35⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9297655570 309237645312 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 252237 (mod 8388608): B = 9298466578 (mod 309237645312), clock 35, endpoint 943597064 + 31381059609 z. -/
def route1360 : Chain :=
  ⟨⟨9298466578, 309237645312⟩, 35, [], 35⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9298466578 309237645312 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 252502 (mod 8388608): B = 9308235538 (mod 309237645312), clock 35, endpoint 34984757 + 1162261467 z. -/
def route1361 : Chain :=
  ⟨⟨9308235538, 309237645312⟩, 35, [], 35⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9308235538 309237645312 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 252601 (mod 8388608): B = 9311885074 (mod 309237645312), clock 35, endpoint 34998473 + 1162261467 z. -/
def route1362 : Chain :=
  ⟨⟨9311885074, 309237645312⟩, 35, [], 35⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9311885074 309237645312 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 252657 (mod 8388608): B = 9313949458 (mod 309237645312), clock 35, endpoint 945168248 + 31381059609 z. -/
def route1363 : Chain :=
  ⟨⟨9313949458, 309237645312⟩, 35, [], 35⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9313949458 309237645312 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 252836 (mod 8388608): B = 9320548114 (mod 309237645312), clock 35, endpoint 945837872 + 31381059609 z. -/
def route1364 : Chain :=
  ⟨⟨9320548114, 309237645312⟩, 35, [], 35⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9320548114 309237645312 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 252871 (mod 8388608): B = 9321838354 (mod 309237645312), clock 35, endpoint 945968807 + 31381059609 z. -/
def route1365 : Chain :=
  ⟨⟨9321838354, 309237645312⟩, 35, [], 35⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9321838354 309237645312 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 252901 (mod 8388608): B = 9322944274 (mod 309237645312), clock 35, endpoint 315360344 + 10460353203 z. -/
def route1366 : Chain :=
  ⟨⟨9322944274, 309237645312⟩, 35, [], 35⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9322944274 309237645312 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 253278 (mod 8388608): B = 9336842002 (mod 309237645312), clock 35, endpoint 105276818 + 3486784401 z. -/
def route1367 : Chain :=
  ⟨⟨9336842002, 309237645312⟩, 35, [], 35⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9336842002 309237645312 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 253430 (mod 8388608): B = 9342445330 (mod 309237645312), clock 35, endpoint 105339998 + 3486784401 z. -/
def route1368 : Chain :=
  ⟨⟨9342445330, 309237645312⟩, 35, [], 35⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9342445330 309237645312 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 253881 (mod 8388608): B = 9359070994 (mod 309237645312), clock 35, endpoint 105527459 + 3486784401 z. -/
def route1369 : Chain :=
  ⟨⟨9359070994, 309237645312⟩, 35, [], 35⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9359070994 309237645312 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 254918 (mod 8388608): B = 9397298962 (mod 309237645312), clock 35, endpoint 105958496 + 3486784401 z. -/
def route1370 : Chain :=
  ⟨⟨9397298962, 309237645312⟩, 35, [], 35⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9397298962 309237645312 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 255213 (mod 8388608): B = 9408173842 (mod 309237645312), clock 35, endpoint 2864190071 + 94143178827 z. -/
def route1371 : Chain :=
  ⟨⟨9408173842, 309237645312⟩, 35, [], 35⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9408173842 309237645312 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 255687 (mod 8388608): B = 9425647378 (mod 309237645312), clock 35, endpoint 318834407 + 10460353203 z. -/
def route1372 : Chain :=
  ⟨⟨9425647378, 309237645312⟩, 35, [], 35⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9425647378 309237645312 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 255823 (mod 8388608): B = 9430660882 (mod 309237645312), clock 35, endpoint 319003994 + 10460353203 z. -/
def route1373 : Chain :=
  ⟨⟨9430660882, 309237645312⟩, 35, [], 35⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9430660882 309237645312 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 255871 (mod 8388608): B = 9432430354 (mod 309237645312), clock 35, endpoint 957191546 + 31381059609 z. -/
def route1374 : Chain :=
  ⟨⟨9432430354, 309237645312⟩, 35, [], 35⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9432430354 309237645312 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 256386 (mod 8388608): B = 9451415314 (mod 309237645312), clock 35, endpoint 319706039 + 10460353203 z. -/
def route1375 : Chain :=
  ⟨⟨9451415314, 309237645312⟩, 35, [], 35⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9451415314 309237645312 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 256663 (mod 8388608): B = 9461626642 (mod 309237645312), clock 35, endpoint 320051450 + 10460353203 z. -/
def route1376 : Chain :=
  ⟨⟨9461626642, 309237645312⟩, 35, [], 35⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9461626642 309237645312 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 257326 (mod 8388608): B = 9486067474 (mod 309237645312), clock 35, endpoint 35653133 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨9486067474, 309237645312⟩, 35, [], 35⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9486067474 309237645312 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 257437 (mod 8388608): B = 9490159378 (mod 309237645312), clock 35, endpoint 2889149447 + 94143178827 z. -/
def route1378 : Chain :=
  ⟨⟨9490159378, 309237645312⟩, 35, [], 35⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490159378 309237645312 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 257512 (mod 8388608): B = 9492924178 (mod 309237645312), clock 35, endpoint 321110129 + 10460353203 z. -/
def route1379 : Chain :=
  ⟨⟨9492924178, 309237645312⟩, 35, [], 35⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9492924178 309237645312 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 257710 (mod 8388608): B = 9500223250 (mod 309237645312), clock 35, endpoint 107119010 + 3486784401 z. -/
def route1380 : Chain :=
  ⟨⟨9500223250, 309237645312⟩, 35, [], 35⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9500223250 309237645312 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 257929 (mod 8388608): B = 9508296466 (mod 309237645312), clock 35, endpoint 35736680 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨9508296466, 309237645312⟩, 35, [], 35⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9508296466 309237645312 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 257953 (mod 8388608): B = 9509181202 (mod 309237645312), clock 35, endpoint 964980128 + 31381059609 z. -/
def route1382 : Chain :=
  ⟨⟨9509181202, 309237645312⟩, 35, [], 35⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9509181202 309237645312 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 258047 (mod 8388608): B = 9512646418 (mod 309237645312), clock 35, endpoint 965331776 + 31381059609 z. -/
def route1383 : Chain :=
  ⟨⟨9512646418, 309237645312⟩, 35, [], 35⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9512646418 309237645312 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 258081 (mod 8388608): B = 9513899794 (mod 309237645312), clock 35, endpoint 35757740 + 1162261467 z. -/
def route1384 : Chain :=
  ⟨⟨9513899794, 309237645312⟩, 35, [], 35⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9513899794 309237645312 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 258123 (mod 8388608): B = 9515448082 (mod 309237645312), clock 35, endpoint 965616086 + 31381059609 z. -/
def route1385 : Chain :=
  ⟨⟨9515448082, 309237645312⟩, 35, [], 35⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9515448082 309237645312 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 258125 (mod 8388608): B = 9515521810 (mod 309237645312), clock 35, endpoint 965623565 + 31381059609 z. -/
def route1386 : Chain :=
  ⟨⟨9515521810, 309237645312⟩, 35, [], 35⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9515521810 309237645312 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 258164 (mod 8388608): B = 9516959506 (mod 309237645312), clock 35, endpoint 965769461 + 31381059609 z. -/
def route1387 : Chain :=
  ⟨⟨9516959506, 309237645312⟩, 35, [], 35⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9516959506 309237645312 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 258439 (mod 8388608): B = 9527097106 (mod 309237645312), clock 35, endpoint 322266071 + 10460353203 z. -/
def route1388 : Chain :=
  ⟨⟨9527097106, 309237645312⟩, 35, [], 35⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527097106 309237645312 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 258454 (mod 8388608): B = 9527650066 (mod 309237645312), clock 35, endpoint 107428259 + 3486784401 z. -/
def route1389 : Chain :=
  ⟨⟨9527650066, 309237645312⟩, 35, [], 35⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527650066 309237645312 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 258478 (mod 8388608): B = 9528534802 (mod 309237645312), clock 35, endpoint 966944108 + 31381059609 z. -/
def route1390 : Chain :=
  ⟨⟨9528534802, 309237645312⟩, 35, [], 35⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9528534802 309237645312 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 258878 (mod 8388608): B = 9543280402 (mod 309237645312), clock 35, endpoint 968440475 + 31381059609 z. -/
def route1391 : Chain :=
  ⟨⟨9543280402, 309237645312⟩, 35, [], 35⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9543280402 309237645312 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 259069 (mod 8388608): B = 9550321426 (mod 309237645312), clock 35, endpoint 323051663 + 10460353203 z. -/
def route1392 : Chain :=
  ⟨⟨9550321426, 309237645312⟩, 35, [], 35⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9550321426 309237645312 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 259326 (mod 8388608): B = 9559795474 (mod 309237645312), clock 35, endpoint 323372135 + 10460353203 z. -/
def route1393 : Chain :=
  ⟨⟨9559795474, 309237645312⟩, 35, [], 35⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9559795474 309237645312 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 259705 (mod 8388608): B = 9573766930 (mod 309237645312), clock 35, endpoint 35982749 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨9573766930, 309237645312⟩, 35, [], 35⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9573766930 309237645312 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 259777 (mod 8388608): B = 9576421138 (mod 309237645312), clock 35, endpoint 2915410664 + 94143178827 z. -/
def route1395 : Chain :=
  ⟨⟨9576421138, 309237645312⟩, 35, [], 35⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9576421138 309237645312 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 259916 (mod 8388608): B = 9581545234 (mod 309237645312), clock 35, endpoint 12003995 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨9581545234, 309237645312⟩, 35, [], 35⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9581545234 309237645312 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 260094 (mod 8388608): B = 9588107026 (mod 309237645312), clock 35, endpoint 108109937 + 3486784401 z. -/
def route1397 : Chain :=
  ⟨⟨9588107026, 309237645312⟩, 35, [], 35⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9588107026 309237645312 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 260146 (mod 8388608): B = 9590023954 (mod 309237645312), clock 35, endpoint 324394652 + 10460353203 z. -/
def route1398 : Chain :=
  ⟨⟨9590023954, 309237645312⟩, 35, [], 35⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9590023954 309237645312 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 260312 (mod 8388608): B = 9596143378 (mod 309237645312), clock 35, endpoint 78878200403 + 2541865828329 z. -/
def route1399 : Chain :=
  ⟨⟨9596143378, 309237645312⟩, 35, [], 35⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9596143378 309237645312 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 260322 (mod 8388608): B = 9596512018 (mod 309237645312), clock 35, endpoint 108204707 + 3486784401 z. -/
def route1400 : Chain :=
  ⟨⟨9596512018, 309237645312⟩, 35, [], 35⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9596512018 309237645312 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 260530 (mod 8388608): B = 9604179730 (mod 309237645312), clock 35, endpoint 324873488 + 10460353203 z. -/
def route1401 : Chain :=
  ⟨⟨9604179730, 309237645312⟩, 35, [], 35⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9604179730 309237645312 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 260846 (mod 8388608): B = 9615828754 (mod 309237645312), clock 35, endpoint 975802592 + 31381059609 z. -/
def route1402 : Chain :=
  ⟨⟨9615828754, 309237645312⟩, 35, [], 35⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9615828754 309237645312 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 261102 (mod 8388608): B = 9625265938 (mod 309237645312), clock 35, endpoint 325586756 + 10460353203 z. -/
def route1403 : Chain :=
  ⟨⟨9625265938, 309237645312⟩, 35, [], 35⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9625265938 309237645312 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 261565 (mod 8388608): B = 9642333970 (mod 309237645312), clock 35, endpoint 8806430771 + 282429536481 z. -/
def route1404 : Chain :=
  ⟨⟨9642333970, 309237645312⟩, 35, [], 35⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9642333970 309237645312 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 261778 (mod 8388608): B = 9650186002 (mod 309237645312), clock 35, endpoint 108809903 + 3486784401 z. -/
def route1405 : Chain :=
  ⟨⟨9650186002, 309237645312⟩, 35, [], 35⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9650186002 309237645312 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 262082 (mod 8388608): B = 9661392658 (mod 309237645312), clock 35, endpoint 108936263 + 3486784401 z. -/
def route1406 : Chain :=
  ⟨⟨9661392658, 309237645312⟩, 35, [], 35⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9661392658 309237645312 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 262777 (mod 8388608): B = 9687013138 (mod 309237645312), clock 35, endpoint 109225145 + 3486784401 z. -/
def route1407 : Chain :=
  ⟨⟨9687013138, 309237645312⟩, 35, [], 35⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9687013138 309237645312 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 262782 (mod 8388608): B = 9687197458 (mod 309237645312), clock 35, endpoint 109227224 + 3486784401 z. -/
def route1408 : Chain :=
  ⟨⟨9687197458, 309237645312⟩, 35, [], 35⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9687197458 309237645312 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 263099 (mod 8388608): B = 9698883346 (mod 309237645312), clock 35, endpoint 328076957 + 10460353203 z. -/
def route1409 : Chain :=
  ⟨⟨9698883346, 309237645312⟩, 35, [], 35⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9698883346 309237645312 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 263466 (mod 8388608): B = 9712412434 (mod 309237645312), clock 35, endpoint 109511534 + 3486784401 z. -/
def route1410 : Chain :=
  ⟨⟨9712412434, 309237645312⟩, 35, [], 35⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9712412434 309237645312 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 263490 (mod 8388608): B = 9713297170 (mod 309237645312), clock 35, endpoint 328564523 + 10460353203 z. -/
def route1411 : Chain :=
  ⟨⟨9713297170, 309237645312⟩, 35, [], 35⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9713297170 309237645312 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 264078 (mod 8388608): B = 9734973202 (mod 309237645312), clock 35, endpoint 329297744 + 10460353203 z. -/
def route1412 : Chain :=
  ⟨⟨9734973202, 309237645312⟩, 35, [], 35⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9734973202 309237645312 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 264150 (mod 8388608): B = 9737627410 (mod 309237645312), clock 35, endpoint 109795844 + 3486784401 z. -/
def route1413 : Chain :=
  ⟨⟨9737627410, 309237645312⟩, 35, [], 35⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9737627410 309237645312 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 264402 (mod 8388608): B = 9746917138 (mod 309237645312), clock 35, endpoint 2967315842 + 94143178827 z. -/
def route1414 : Chain :=
  ⟨⟨9746917138, 309237645312⟩, 35, [], 35⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9746917138 309237645312 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 264423 (mod 8388608): B = 9747691282 (mod 309237645312), clock 35, endpoint 109909316 + 3486784401 z. -/
def route1415 : Chain :=
  ⟨⟨9747691282, 309237645312⟩, 35, [], 35⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9747691282 309237645312 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 264669 (mod 8388608): B = 9756759826 (mod 309237645312), clock 35, endpoint 990104105 + 31381059609 z. -/
def route1416 : Chain :=
  ⟨⟨9756759826, 309237645312⟩, 35, [], 35⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9756759826 309237645312 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 264852 (mod 8388608): B = 9763505938 (mod 309237645312), clock 35, endpoint 110087633 + 3486784401 z. -/
def route1417 : Chain :=
  ⟨⟨9763505938, 309237645312⟩, 35, [], 35⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9763505938 309237645312 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 264987 (mod 8388608): B = 9768482578 (mod 309237645312), clock 35, endpoint 991293716 + 31381059609 z. -/
def route1418 : Chain :=
  ⟨⟨9768482578, 309237645312⟩, 35, [], 35⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9768482578 309237645312 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 265368 (mod 8388608): B = 9782527762 (mod 309237645312), clock 35, endpoint 110302112 + 3486784401 z. -/
def route1419 : Chain :=
  ⟨⟨9782527762, 309237645312⟩, 35, [], 35⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9782527762 309237645312 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 265373 (mod 8388608): B = 9782712082 (mod 309237645312), clock 35, endpoint 26803918109 + 847288609443 z. -/
def route1420 : Chain :=
  ⟨⟨9782712082, 309237645312⟩, 35, [], 35⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9782712082 309237645312 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 265474 (mod 8388608): B = 9786435346 (mod 309237645312), clock 35, endpoint 331038515 + 10460353203 z. -/
def route1421 : Chain :=
  ⟨⟨9786435346, 309237645312⟩, 35, [], 35⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9786435346 309237645312 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 265520 (mod 8388608): B = 9788131090 (mod 309237645312), clock 35, endpoint 110365292 + 3486784401 z. -/
def route1422 : Chain :=
  ⟨⟨9788131090, 309237645312⟩, 35, [], 35⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9788131090 309237645312 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 265543 (mod 8388608): B = 9788978962 (mod 309237645312), clock 35, endpoint 331124555 + 10460353203 z. -/
def route1423 : Chain :=
  ⟨⟨9788978962, 309237645312⟩, 35, [], 35⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9788978962 309237645312 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 265788 (mod 8388608): B = 9798010642 (mod 309237645312), clock 35, endpoint 36825563 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨9798010642, 309237645312⟩, 35, [], 35⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9798010642 309237645312 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 265864 (mod 8388608): B = 9800812306 (mod 309237645312), clock 35, endpoint 36836093 + 1162261467 z. -/
def route1425 : Chain :=
  ⟨⟨9800812306, 309237645312⟩, 35, [], 35⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9800812306 309237645312 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 265906 (mod 8388608): B = 9802360594 (mod 309237645312), clock 35, endpoint 994731617 + 31381059609 z. -/
def route1426 : Chain :=
  ⟨⟨9802360594, 309237645312⟩, 35, [], 35⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9802360594 309237645312 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 265944 (mod 8388608): B = 9803761426 (mod 309237645312), clock 35, endpoint 994873772 + 31381059609 z. -/
def route1427 : Chain :=
  ⟨⟨9803761426, 309237645312⟩, 35, [], 35⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9803761426 309237645312 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 266097 (mod 8388608): B = 9809401618 (mod 309237645312), clock 35, endpoint 331815377 + 10460353203 z. -/
def route1428 : Chain :=
  ⟨⟨9809401618, 309237645312⟩, 35, [], 35⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9809401618 309237645312 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 266375 (mod 8388608): B = 9819649810 (mod 309237645312), clock 35, endpoint 996486104 + 31381059609 z. -/
def route1429 : Chain :=
  ⟨⟨9819649810, 309237645312⟩, 35, [], 35⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9819649810 309237645312 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 267160 (mod 8388608): B = 9848588050 (mod 309237645312), clock 35, endpoint 111046970 + 3486784401 z. -/
def route1430 : Chain :=
  ⟨⟨9848588050, 309237645312⟩, 35, [], 35⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9848588050 309237645312 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 267270 (mod 8388608): B = 9852643090 (mod 309237645312), clock 35, endpoint 37030898 + 1162261467 z. -/
def route1431 : Chain :=
  ⟨⟨9852643090, 309237645312⟩, 35, [], 35⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9852643090 309237645312 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 267319 (mod 8388608): B = 9854449426 (mod 309237645312), clock 35, endpoint 333339176 + 10460353203 z. -/
def route1432 : Chain :=
  ⟨⟨9854449426, 309237645312⟩, 35, [], 35⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9854449426 309237645312 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 267320 (mod 8388608): B = 9854486290 (mod 309237645312), clock 35, endpoint 1000021268 + 31381059609 z. -/
def route1433 : Chain :=
  ⟨⟨9854486290, 309237645312⟩, 35, [], 35⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9854486290 309237645312 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 267559 (mod 8388608): B = 9863296786 (mod 309237645312), clock 35, endpoint 1000915346 + 31381059609 z. -/
def route1434 : Chain :=
  ⟨⟨9863296786, 309237645312⟩, 35, [], 35⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9863296786 309237645312 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 267607 (mod 8388608): B = 9865066258 (mod 309237645312), clock 35, endpoint 3003284729 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨9865066258, 309237645312⟩, 35, [], 35⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9865066258 309237645312 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 267973 (mod 8388608): B = 9878558482 (mod 309237645312), clock 35, endpoint 1002464084 + 31381059609 z. -/
def route1436 : Chain :=
  ⟨⟨9878558482, 309237645312⟩, 35, [], 35⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9878558482 309237645312 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 268361 (mod 8388608): B = 9892861714 (mod 309237645312), clock 35, endpoint 9035240033 + 282429536481 z. -/
def route1437 : Chain :=
  ⟨⟨9892861714, 309237645312⟩, 35, [], 35⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9892861714 309237645312 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 268362 (mod 8388608): B = 9892898578 (mod 309237645312), clock 35, endpoint 37182197 + 1162261467 z. -/
def route1438 : Chain :=
  ⟨⟨9892898578, 309237645312⟩, 35, [], 35⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9892898578 309237645312 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 268438 (mod 8388608): B = 9895700242 (mod 309237645312), clock 35, endpoint 37192727 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨9895700242, 309237645312⟩, 35, [], 35⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9895700242 309237645312 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 268635 (mod 8388608): B = 9902962450 (mod 309237645312), clock 35, endpoint 1004940569 + 31381059609 z. -/
def route1440 : Chain :=
  ⟨⟨9902962450, 309237645312⟩, 35, [], 35⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9902962450 309237645312 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 268798 (mod 8388608): B = 9908971282 (mod 309237645312), clock 35, endpoint 3016651025 + 94143178827 z. -/
def route1441 : Chain :=
  ⟨⟨9908971282, 309237645312⟩, 35, [], 35⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9908971282 309237645312 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 269019 (mod 8388608): B = 9917118226 (mod 309237645312), clock 35, endpoint 335459027 + 10460353203 z. -/
def route1442 : Chain :=
  ⟨⟨9917118226, 309237645312⟩, 35, [], 35⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9917118226 309237645312 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 269591 (mod 8388608): B = 9938204434 (mod 309237645312), clock 35, endpoint 336172295 + 10460353203 z. -/
def route1443 : Chain :=
  ⟨⟨9938204434, 309237645312⟩, 35, [], 35⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9938204434 309237645312 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 269941 (mod 8388608): B = 9951106834 (mod 309237645312), clock 35, endpoint 112202912 + 3486784401 z. -/
def route1444 : Chain :=
  ⟨⟨9951106834, 309237645312⟩, 35, [], 35⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9951106834 309237645312 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 269975 (mod 8388608): B = 9952360210 (mod 309237645312), clock 35, endpoint 3029860181 + 94143178827 z. -/
def route1445 : Chain :=
  ⟨⟨9952360210, 309237645312⟩, 35, [], 35⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9952360210 309237645312 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 270194 (mod 8388608): B = 9960433426 (mod 309237645312), clock 35, endpoint 3032317964 + 94143178827 z. -/
def route1446 : Chain :=
  ⟨⟨9960433426, 309237645312⟩, 35, [], 35⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9960433426 309237645312 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 270522 (mod 8388608): B = 9972524818 (mod 309237645312), clock 35, endpoint 1011999674 + 31381059609 z. -/
def route1447 : Chain :=
  ⟨⟨9972524818, 309237645312⟩, 35, [], 35⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9972524818 309237645312 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 270527 (mod 8388608): B = 9972709138 (mod 309237645312), clock 35, endpoint 112446488 + 3486784401 z. -/
def route1448 : Chain :=
  ⟨⟨9972709138, 309237645312⟩, 35, [], 35⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9972709138 309237645312 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 270609 (mod 8388608): B = 9975731986 (mod 309237645312), clock 35, endpoint 112480571 + 3486784401 z. -/
def route1449 : Chain :=
  ⟨⟨9975731986, 309237645312⟩, 35, [], 35⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9975731986 309237645312 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 270734 (mod 8388608): B = 9980339986 (mod 309237645312), clock 35, endpoint 112532528 + 3486784401 z. -/
def route1450 : Chain :=
  ⟨⟨9980339986, 309237645312⟩, 35, [], 35⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9980339986 309237645312 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 270775 (mod 8388608): B = 9981851410 (mod 309237645312), clock 35, endpoint 337648709 + 10460353203 z. -/
def route1451 : Chain :=
  ⟨⟨9981851410, 309237645312⟩, 35, [], 35⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9981851410 309237645312 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 270813 (mod 8388608): B = 9983252242 (mod 309237645312), clock 35, endpoint 337696094 + 10460353203 z. -/
def route1452 : Chain :=
  ⟨⟨9983252242, 309237645312⟩, 35, [], 35⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9983252242 309237645312 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 270878 (mod 8388608): B = 9985648402 (mod 309237645312), clock 35, endpoint 337777148 + 10460353203 z. -/
def route1453 : Chain :=
  ⟨⟨9985648402, 309237645312⟩, 35, [], 35⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9985648402 309237645312 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 270886 (mod 8388608): B = 9985943314 (mod 309237645312), clock 35, endpoint 112595708 + 3486784401 z. -/
def route1454 : Chain :=
  ⟨⟨9985943314, 309237645312⟩, 35, [], 35⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9985943314 309237645312 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 270940 (mod 8388608): B = 9987933970 (mod 309237645312), clock 35, endpoint 112618154 + 3486784401 z. -/
def route1455 : Chain :=
  ⟨⟨9987933970, 309237645312⟩, 35, [], 35⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9987933970 309237645312 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 271177 (mod 8388608): B = 9996670738 (mod 309237645312), clock 35, endpoint 3043349921 + 94143178827 z. -/
def route1456 : Chain :=
  ⟨⟨9996670738, 309237645312⟩, 35, [], 35⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9996670738 309237645312 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 271703 (mod 8388608): B = 10016061202 (mod 309237645312), clock 35, endpoint 1016417693 + 31381059609 z. -/
def route1457 : Chain :=
  ⟨⟨10016061202, 309237645312⟩, 35, [], 35⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10016061202 309237645312 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 271778 (mod 8388608): B = 10018826002 (mod 309237645312), clock 35, endpoint 338899421 + 10460353203 z. -/
def route1458 : Chain :=
  ⟨⟨10018826002, 309237645312⟩, 35, [], 35⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10018826002 309237645312 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 271899 (mod 8388608): B = 10023286546 (mod 309237645312), clock 35, endpoint 339050306 + 10460353203 z. -/
def route1459 : Chain :=
  ⟨⟨10023286546, 309237645312⟩, 35, [], 35⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10023286546 309237645312 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 271937 (mod 8388608): B = 10024687378 (mod 309237645312), clock 35, endpoint 339097691 + 10460353203 z. -/
def route1460 : Chain :=
  ⟨⟨10024687378, 309237645312⟩, 35, [], 35⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10024687378 309237645312 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 272018 (mod 8388608): B = 10027673362 (mod 309237645312), clock 35, endpoint 1017596081 + 31381059609 z. -/
def route1461 : Chain :=
  ⟨⟨10027673362, 309237645312⟩, 35, [], 35⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10027673362 309237645312 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 272133 (mod 8388608): B = 10031912722 (mod 309237645312), clock 35, endpoint 3054078857 + 94143178827 z. -/
def route1462 : Chain :=
  ⟨⟨10031912722, 309237645312⟩, 35, [], 35⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10031912722 309237645312 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 272391 (mod 8388608): B = 10041423634 (mod 309237645312), clock 35, endpoint 9170922971 + 282429536481 z. -/
def route1463 : Chain :=
  ⟨⟨10041423634, 309237645312⟩, 35, [], 35⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10041423634 309237645312 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 272801 (mod 8388608): B = 10056537874 (mod 309237645312), clock 35, endpoint 3061575650 + 94143178827 z. -/
def route1464 : Chain :=
  ⟨⟨10056537874, 309237645312⟩, 35, [], 35⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10056537874 309237645312 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 272892 (mod 8388608): B = 10059892498 (mod 309237645312), clock 35, endpoint 37809839 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨10059892498, 309237645312⟩, 35, [], 35⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10059892498 309237645312 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 273196 (mod 8388608): B = 10071099154 (mod 309237645312), clock 35, endpoint 37851959 + 1162261467 z. -/
def route1466 : Chain :=
  ⟨⟨10071099154, 309237645312⟩, 35, [], 35⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10071099154 309237645312 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 273234 (mod 8388608): B = 10072499986 (mod 309237645312), clock 35, endpoint 1022145032 + 31381059609 z. -/
def route1467 : Chain :=
  ⟨⟨10072499986, 309237645312⟩, 35, [], 35⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10072499986 309237645312 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 273270 (mod 8388608): B = 10073827090 (mod 309237645312), clock 35, endpoint 12620738 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨10073827090, 309237645312⟩, 35, [], 35⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10073827090 309237645312 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 273272 (mod 8388608): B = 10073900818 (mod 309237645312), clock 35, endpoint 37862489 + 1162261467 z. -/
def route1469 : Chain :=
  ⟨⟨10073900818, 309237645312⟩, 35, [], 35⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10073900818 309237645312 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 273371 (mod 8388608): B = 10077550354 (mod 309237645312), clock 35, endpoint 340885847 + 10460353203 z. -/
def route1470 : Chain :=
  ⟨⟨10077550354, 309237645312⟩, 35, [], 35⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10077550354 309237645312 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 273500 (mod 8388608): B = 10082305810 (mod 309237645312), clock 35, endpoint 37894079 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨10082305810, 309237645312⟩, 35, [], 35⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10082305810 309237645312 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 273531 (mod 8388608): B = 10083448594 (mod 309237645312), clock 35, endpoint 113695121 + 3486784401 z. -/
def route1472 : Chain :=
  ⟨⟨10083448594, 309237645312⟩, 35, [], 35⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10083448594 309237645312 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 273721 (mod 8388608): B = 10090452754 (mod 309237645312), clock 35, endpoint 1023966857 + 31381059609 z. -/
def route1473 : Chain :=
  ⟨⟨10090452754, 309237645312⟩, 35, [], 35⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10090452754 309237645312 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 273766 (mod 8388608): B = 10092111634 (mod 309237645312), clock 35, endpoint 37930934 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨10092111634, 309237645312⟩, 35, [], 35⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10092111634 309237645312 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 273962 (mod 8388608): B = 10099336978 (mod 309237645312), clock 35, endpoint 12652697 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨10099336978, 309237645312⟩, 35, [], 35⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10099336978 309237645312 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 274069 (mod 8388608): B = 10103281426 (mod 309237645312), clock 35, endpoint 1025268698 + 31381059609 z. -/
def route1476 : Chain :=
  ⟨⟨10103281426, 309237645312⟩, 35, [], 35⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10103281426 309237645312 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 274281 (mod 8388608): B = 10111096594 (mod 309237645312), clock 35, endpoint 1026061769 + 31381059609 z. -/
def route1477 : Chain :=
  ⟨⟨10111096594, 309237645312⟩, 35, [], 35⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10111096594 309237645312 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 274289 (mod 8388608): B = 10111391506 (mod 309237645312), clock 35, endpoint 3078275087 + 94143178827 z. -/
def route1478 : Chain :=
  ⟨⟨10111391506, 309237645312⟩, 35, [], 35⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10111391506 309237645312 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 274385 (mod 8388608): B = 10114930450 (mod 309237645312), clock 35, endpoint 342150275 + 10460353203 z. -/
def route1479 : Chain :=
  ⟨⟨10114930450, 309237645312⟩, 35, [], 35⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10114930450 309237645312 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 274764 (mod 8388608): B = 10128901906 (mod 309237645312), clock 35, endpoint 38069210 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨10128901906, 309237645312⟩, 35, [], 35⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10128901906 309237645312 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 275394 (mod 8388608): B = 10152126226 (mod 309237645312), clock 35, endpoint 114469490 + 3486784401 z. -/
def route1481 : Chain :=
  ⟨⟨10152126226, 309237645312⟩, 35, [], 35⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10152126226 309237645312 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 275864 (mod 8388608): B = 10169452306 (mod 309237645312), clock 35, endpoint 343994546 + 10460353203 z. -/
def route1482 : Chain :=
  ⟨⟨10169452306, 309237645312⟩, 35, [], 35⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10169452306 309237645312 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 276002 (mod 8388608): B = 10174539538 (mod 309237645312), clock 35, endpoint 114722210 + 3486784401 z. -/
def route1483 : Chain :=
  ⟨⟨10174539538, 309237645312⟩, 35, [], 35⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10174539538 309237645312 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 276133 (mod 8388608): B = 10179368722 (mod 309237645312), clock 35, endpoint 1032989942 + 31381059609 z. -/
def route1484 : Chain :=
  ⟨⟨10179368722, 309237645312⟩, 35, [], 35⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10179368722 309237645312 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 276161 (mod 8388608): B = 10180400914 (mod 309237645312), clock 35, endpoint 344364896 + 10460353203 z. -/
def route1485 : Chain :=
  ⟨⟨10180400914, 309237645312⟩, 35, [], 35⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10180400914 309237645312 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 276201 (mod 8388608): B = 10181875474 (mod 309237645312), clock 35, endpoint 251078370428 + 7625597484987 z. -/
def route1486 : Chain :=
  ⟨⟨10181875474, 309237645312⟩, 35, [], 35⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10181875474 309237645312 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 276268 (mod 8388608): B = 10184345362 (mod 309237645312), clock 35, endpoint 114832775 + 3486784401 z. -/
def route1487 : Chain :=
  ⟨⟨10184345362, 309237645312⟩, 35, [], 35⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10184345362 309237645312 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 276470 (mod 8388608): B = 10191791890 (mod 309237645312), clock 35, endpoint 12768527 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨10191791890, 309237645312⟩, 35, [], 35⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10191791890 309237645312 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 276571 (mod 8388608): B = 10195515154 (mod 309237645312), clock 35, endpoint 1034628461 + 31381059609 z. -/
def route1489 : Chain :=
  ⟨⟨10195515154, 309237645312⟩, 35, [], 35⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10195515154 309237645312 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 276573 (mod 8388608): B = 10195588882 (mod 309237645312), clock 35, endpoint 1034635943 + 31381059609 z. -/
def route1490 : Chain :=
  ⟨⟨10195588882, 309237645312⟩, 35, [], 35⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10195588882 309237645312 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 276715 (mod 8388608): B = 10200823570 (mod 309237645312), clock 35, endpoint 345055718 + 10460353203 z. -/
def route1491 : Chain :=
  ⟨⟨10200823570, 309237645312⟩, 35, [], 35⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10200823570 309237645312 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 276820 (mod 8388608): B = 10204694290 (mod 309237645312), clock 35, endpoint 345186650 + 10460353203 z. -/
def route1492 : Chain :=
  ⟨⟨10204694290, 309237645312⟩, 35, [], 35⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10204694290 309237645312 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 277002 (mod 8388608): B = 10211403538 (mod 309237645312), clock 35, endpoint 1036240796 + 31381059609 z. -/
def route1493 : Chain :=
  ⟨⟨10211403538, 309237645312⟩, 35, [], 35⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10211403538 309237645312 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 277127 (mod 8388608): B = 10216011538 (mod 309237645312), clock 35, endpoint 9330375683 + 282429536481 z. -/
def route1494 : Chain :=
  ⟨⟨10216011538, 309237645312⟩, 35, [], 35⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10216011538 309237645312 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 277353 (mod 8388608): B = 10224342802 (mod 309237645312), clock 35, endpoint 3112661567 + 94143178827 z. -/
def route1495 : Chain :=
  ⟨⟨10224342802, 309237645312⟩, 35, [], 35⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10224342802 309237645312 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 277398 (mod 8388608): B = 10226001682 (mod 309237645312), clock 35, endpoint 1037722205 + 31381059609 z. -/
def route1496 : Chain :=
  ⟨⟨10226001682, 309237645312⟩, 35, [], 35⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10226001682 309237645312 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 277564 (mod 8388608): B = 10232121106 (mod 309237645312), clock 35, endpoint 346114397 + 10460353203 z. -/
def route1497 : Chain :=
  ⟨⟨10232121106, 309237645312⟩, 35, [], 35⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10232121106 309237645312 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 277871 (mod 8388608): B = 10243438354 (mod 309237645312), clock 35, endpoint 1039491650 + 31381059609 z. -/
def route1498 : Chain :=
  ⟨⟨10243438354, 309237645312⟩, 35, [], 35⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10243438354 309237645312 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 278091 (mod 8388608): B = 10251548434 (mod 309237645312), clock 35, endpoint 3120943952 + 94143178827 z. -/
def route1499 : Chain :=
  ⟨⟨10251548434, 309237645312⟩, 35, [], 35⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10251548434 309237645312 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 278486 (mod 8388608): B = 10266109714 (mod 309237645312), clock 35, endpoint 38584901 + 1162261467 z. -/
def route1500 : Chain :=
  ⟨⟨10266109714, 309237645312⟩, 35, [], 35⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10266109714 309237645312 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 278786 (mod 8388608): B = 10277168914 (mod 309237645312), clock 35, endpoint 347638196 + 10460353203 z. -/
def route1501 : Chain :=
  ⟨⟨10277168914, 309237645312⟩, 35, [], 35⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10277168914 309237645312 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 280673 (mod 8388608): B = 10346731282 (mod 309237645312), clock 35, endpoint 116663744 + 3486784401 z. -/
def route1502 : Chain :=
  ⟨⟨10346731282, 309237645312⟩, 35, [], 35⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10346731282 309237645312 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 280865 (mod 8388608): B = 10353809170 (mod 309237645312), clock 35, endpoint 38914517 + 1162261467 z. -/
def route1503 : Chain :=
  ⟨⟨10353809170, 309237645312⟩, 35, [], 35⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10353809170 309237645312 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 281055 (mod 8388608): B = 10360813330 (mod 309237645312), clock 35, endpoint 38940842 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨10360813330, 309237645312⟩, 35, [], 35⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10360813330 309237645312 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 281314 (mod 8388608): B = 10370361106 (mod 309237645312), clock 35, endpoint 116930180 + 3486784401 z. -/
def route1505 : Chain :=
  ⟨⟨10370361106, 309237645312⟩, 35, [], 35⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10370361106 309237645312 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 281352 (mod 8388608): B = 10371761938 (mod 309237645312), clock 35, endpoint 116945975 + 3486784401 z. -/
def route1506 : Chain :=
  ⟨⟨10371761938, 309237645312⟩, 35, [], 35⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10371761938 309237645312 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 281515 (mod 8388608): B = 10377770770 (mod 309237645312), clock 35, endpoint 117013727 + 3486784401 z. -/
def route1507 : Chain :=
  ⟨⟨10377770770, 309237645312⟩, 35, [], 35⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10377770770 309237645312 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 281558 (mod 8388608): B = 10379355922 (mod 309237645312), clock 35, endpoint 117031601 + 3486784401 z. -/
def route1508 : Chain :=
  ⟨⟨10379355922, 309237645312⟩, 35, [], 35⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10379355922 309237645312 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 281734 (mod 8388608): B = 10385843986 (mod 309237645312), clock 35, endpoint 39034919 + 1162261467 z. -/
def route1509 : Chain :=
  ⟨⟨10385843986, 309237645312⟩, 35, [], 35⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10385843986 309237645312 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 281916 (mod 8388608): B = 10392553234 (mod 309237645312), clock 35, endpoint 3163870937 + 94143178827 z. -/
def route1510 : Chain :=
  ⟨⟨10392553234, 309237645312⟩, 35, [], 35⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10392553234 309237645312 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 281997 (mod 8388608): B = 10395539218 (mod 309237645312), clock 35, endpoint 9494339933 + 282429536481 z. -/
def route1511 : Chain :=
  ⟨⟨10395539218, 309237645312⟩, 35, [], 35⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10395539218 309237645312 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 282042 (mod 8388608): B = 10397198098 (mod 309237645312), clock 35, endpoint 1055095004 + 31381059609 z. -/
def route1512 : Chain :=
  ⟨⟨10397198098, 309237645312⟩, 35, [], 35⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10397198098 309237645312 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 282789 (mod 8388608): B = 10424735506 (mod 309237645312), clock 35, endpoint 3173668391 + 94143178827 z. -/
def route1513 : Chain :=
  ⟨⟨10424735506, 309237645312⟩, 35, [], 35⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10424735506 309237645312 :=
  path (face J) hinv route1513 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6Depth23A
