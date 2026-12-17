import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10) depth 18: 1549 merged classes

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow10Depth17 and earlier batches); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 148, 178, 204, 837, 906, 975, 1215, 1323, 1538, 1658, 1986, 2303, 2452, 2685, 2740, 2815, 2839, 3023, 3182, 3394, 3629, 4005, 4664, 4709, 4948, 5743, 5895, 5932, 6155, 6429, 6522, 6983, 7140, 7359, 7440, 7815, 8288, 8420, 8605, 8925, 9055, 9074, 9120, 9176, 9399, 9426, 9628, 9661, 9668, 9904, 9916, 10149, 10292, 10584, 10679, 10776, 10896, 11399, 11432, 11583, 11773, 11851, 11895, 12092, 12111, 12128, 12223, 12504, 12826, 12906, 12942, 13277, 13492, 13893, 14152, 14154, 14263, 14604, 14637, 14644, 14954, 15030, 15068, 15132, 15254, 15394, 15634, 15770, 15884, 16069, 16362, 16466, 16642, 17125, 17132, 17223, 17380, 17442, 17639, 17712, 17744, 17802, 17878, 18221, 18557, 18850, 19580, 19687, 19894, 20290, 20536, 20703, 21514, 21519, 21535, 21778, 22175, 22179, 22502, 23054, 23216, 23348, 23400, 23834, 23845, 24002, 24010, 24029, 24779, 24844, 24852, 25208, 25262, 25396, 25575, 25607, 26038, 26076, 26362, 26414, 26498, 26699, 26766, 26831, 26866, 27056, 27130, 27470, 27565, 27831, 28000, 28043, 28219, 28331, 28376, 28588, 28687, 28694, 28810, 28814, 28906, 29035, 29080, 29174, 29191, 29565, 29639, 29770, 29813, 30322, 30800, 30997, 31071, 31076, 31298, 31394, 31447, 31570, 31659, 32258, 32370, 32477, 32541, 32628, 32976, 33149, 33296, 33491, 33709, 33999, 34032, 34287, 34508, 34520, 34619, 34955, 35261, 35516, 36052, 36140, 36144, 36653, 36758, 36980, 37053, 37215, 37367, 37422, 37530, 37646, 37648, 37781, 38100, 38245, 38264, 38283, 38461, 38540, 38628, 38685, 38762, 38930, 39008, 39348, 39484, 39503, 39574, 39589, 39958, 40005, 40012, 40123, 40440, 40611, 40797, 40955, 41084, 41250, 41496, 41739, 41908, 41935, 42079, 42286, 42588, 42592, 42795, 42928, 42990, 43095, 43211, 43511, 43927, 43930, 44239, 44398, 44567, 44748, 44907, 44988, 45621, 45786, 45930, 46092, 46149, 46318, 46531, 46892, 46941, 47135, 47623, 47866, 48014, 48216, 48400, 48418, 48430, 48882, 48939, 48946, 48982, 49215, 49380, 49436, 49498, 49957, 50333, 50597, 51030, 51093, 51391, 51470, 51581, 51936, 52839, 53051, 53398, 53463, 53518, 53866, 53936, 54184, 54374, 54431, 54516, 54682, 54911, 54940, 55051, 55183, 55368, 55431, 55725, 56101, 56170, 56178, 56354, 56391, 56844, 56848, 56912, 56986, 57020, 57150, 57207, 57520, 57797, 58080, 58371, 58658, 58855, 58879, 58891, 59326, 59607, 59632, 59676, 59887, 59890, 60701, 60988, 61018, 61024, 61050, 61424, 61583, 61895, 62134, 62152, 62172, 62190, 62234, 62410, 62616, 62635, 62832, 63056, 63346, 63717, 63960, 64308, 64376, 64468, 64471, 64735, 64898, 65168, 65810, 65965, 66845, 67210, 68165, 68334, 68341, 68618, 68629, 69119, 69204, 69359, 69527, 69698, 69774, 69861, 69992, 70520, 70917, 71106, 71282, 71312, 71636, 71804, 71902, 71943, 71996, 72078, 72349, 72570, 73437, 73586, 73807, 73949, 73962, 74170, 74309, 74316, 74328, 74574, 74704, 74763, 74815, 74844, 74968, 75018, 75435, 75464, 75952, 76450, 76823, 76877, 77066, 77398, 77506, 78117, 78230, 78314, 78381, 78493, 78581, 78783, 79060, 79146, 79287, 79292, 79554, 79813, 79886, 80096, 80189, 80472, 80802, 81247, 81391, 81526, 81634, 81742, 81813, 82030, 82134, 82168, 82522, 82717, 82787, 83250, 83357, 83557, 83621, 84047, 84076, 84261, 84287, 84298, 84455, 84526, 84530, 84566, 84599, 84622, 84789, 84796, 85072, 85391, 85397, 85460, 85621, 85771, 85957, 86034, 86388, 86718, 86724, 86751, 86786, 86934, 86943, 87018, 87054, 87127, 88088, 88090, 88711, 88735, 88878, 88932, 89012, 89030, 89066, 89244, 89355, 89387, 89506, 89770, 89940, 90084, 90181, 90336, 90586, 90821, 90933, 91028, 91216, 91467, 91518, 91554, 91694, 91708, 91818, 91837, 91982, 91990, 92046, 92258, 92378, 92536, 92669, 92712, 93000, 93066, 93202, 93309, 93490, 94188, 94232, 94306, 94407, 94478, 94741, 94922, 95288, 95292, 95554, 95674, 95691, 95986, 96143, 96199, 96319, 96340, 96396, 96720, 96958, 96970, 97003, 97410, 97548, 97774, 97808, 97900, 98042, 98320, 98390, 98492, 98604, 98680, 98687, 98699, 99458, 99828, 99855, 99948, 100133, 100167, 100287, 100650, 100725, 100885, 100890, 101018, 101092, 101210, 101248, 101316, 101451, 101581, 101703, 101791, 101934, 102147, 102205, 102488, 102587, 102752, 102864, 102870, 102952, 103138, 103173, 103423, 103442, 103639, 103663, 103829, 104184, 104560, 104635, 104843, 105133, 105637, 105866, 105956, 106184, 106539, 106615, 107088, 107243, 107728, 107787, 107892, 107928, 107992, 108085, 108142, 108349, 108354, 108556, 108632, 108639, 108780, 108782, 108826, 109143, 109160, 109230, 109255, 109259, 109270, 109326, 109335, 109530, 109768, 109992, 110239, 110328, 110486, 110637, 110708, 110949, 111046, 111092, 111127, 111295, 111422, 111534, 111636, 112100, 112338, 113213, 113420, 113534, 113802, 114042, 114124, 114260, 114286, 114311, 114386, 114552, 114738, 114763, 115140, 115192, 115304, 115532, 115895, 116208, 116290, 116907, 117040, 117188, 117452, 117566, 117623, 117680, 117703, 117844, 118026, 118186, 118269, 118415, 118591, 119112, 119148, 119564, 119659, 119775, 120116, 120349, 120410, 120514, 120674, 121507, 121590, 121594, 121674, 122164, 122186, 122525, 122604, 122863, 122901, 122922, 123051, 123058, 124095, 124162, 124183, 124504, 124532, 124540, 124652, 124674, 125096, 125256, 125268, 125410, 125490, 125508, 125565, 125771, 125952, 126045, 126576, 126612, 126859, 127178, 127190, 127525, 127544, 127691, 127813, 127978, 128022, 128082, 128200, 128555, 128774, 129045, 129052, 129504, 129666, 129678, 129989, 130008, 130013, 130143, 130460, 130466, 130595, 130652, 130772, 130774, 131007, 131031, 131275, 132380, 132456, 132631, 132720, 132751, 132778, 132782, 132874, 132965, 133029, 133324, 133706, 133947, 134078, 134135, 134591, 134699, 134830, 134965, 135008, 135266, 135320, 135362, 135630, 135695, 135869, 135943, 136194, 136302, 137099, 137191, 137477, 137584, 137607, 137620, 137791, 137903, 137930, 138102, 138198, 138471, 138514, 139090, 139354, 139468, 140253, 140412, 140418, 140475, 140908, 140959, 141151, 141806, 141823, 142055, 142167, 142446, 142499, 142640, 142734, 143149, 143212, 143316, 143414, 143556, 143702, 143973, 144594, 144720, 144746, 144782, 144917, 144941, 145084, 145172, 145483, 145551, 145582, 145708, 145850, 145949, 146298, 146896, 147107, 147234, 147272, 147855, 148196, 148252, 148423, 148532, 148909, 148918, 148956, 149067, 149199, 149364, 149515, 149917, 149936, 150058, 150416, 150445, 150527, 150676, 150724, 150826, 151020, 151122, 151896, 151915, 152184, 152381, 152535, 152546, 152548, 152831, 152876, 153164, 153172, 153268, 153314, 153413, 153416, 153423, 153719, 153951, 154039, 154119, 154360, 154382, 154384, 154396, 155189, 155346, 155364, 155421, 155599, 155623, 155660, 155700, 155756, 156246, 156250, 156751, 157336, 157381, 157400, 157443, 157885, 157997, 158026, 158068, 158077, 158140, 158148, 158188, 158318, 158638, 158981, 159066, 159336, 159547, 159869, 159927, 160012, 160122, 160164, 160240, 160316, 160485, 160514, 160863, 161372, 161620, 161848, 162162, 162357, 162634, 162828, 162885, 163116, 163124, 163180, 163278, 163351, 163499, 163543, 163822, 164447, 164624, 165122, 165251, 165604, 165612, 166102, 166106, 166194, 166391, 166445, 167047, 167333, 167453, 167499, 167520, 167978, 168020, 168092, 168186, 168344, 168908, 168967, 169103, 169288, 169312, 169402, 169455, 169524, 169821, 170311, 170320, 170466, 170618, 170644, 170767, 171151, 171310, 171421, 171562, 171819, 172154, 172309, 172597, 172623, 172837, 172900, 172925, 172996, 173068, 173230, 173280, 173566, 173742, 174004, 174050, 174079, 174288, 174378, 174550, 174557, 174816, 174917, 175118, 175204, 175307, 175878, 176054, 176267, 176343, 176543, 176752, 176866, 176986, 177202, 177223, 177535, 177573, 177784, 177930, 178203, 178403, 178731, 178767, 178885, 179276, 179407, 179560, 179738, 179773, 179792, 179916, 180050, 180069, 180330, 180364, 180404, 180418, 180460, 180506, 180551, 180820, 180845, 180950, 181373, 181493, 181620, 181752, 181771, 181782, 182066, 182180, 182256, 182368, 182429, 182448, 182492, 182511, 182668, 182770, 182818, 183226, 183255, 183352, 183438, 183541, 183694, 183786, 183836, 184007, 184240, 184252, 184351, 184383, 184714, 184856, 185007, 185420, 185479, 185482, 185710, 185834, 185930, 186202, 186219, 186274, 186728, 186839, 187202, 187256, 187970, 188054, 188202, 188210, 188322, 188372, 188418, 188938, 189701, 189725, 189855, 189893, 190159, 190187, 190396, 190484, 190690, 190816, 190843, 190909, 191214, 191338, 191426, 191572, 191704, 191819, 191824, 192018, 192724, 192741, 193695, 193750, 193826, 194192, 194204, 194844, 194959, 195229, 195283, 195792, 196452, 196670, 196680, 196795, 196826, 196867, 196942, 196968, 197165, 197189, 197208, 197237, 197296, 197319, 197439, 197746, 198324, 198500, 198928, 198935, 199156, 199288, 199615, 199935, 200084, 200348, 200638, 200671, 200812, 201159, 201242, 201277, 201302, 201428, 201906, 201908, 201944, 202010, 202044, 202127, 202141, 202155, 202186, 202255, 202693, 202783, 203256, 203476, 203916, 204144, 204287, 204394, 204440, 204502, 204674, 205216, 205386, 205558, 205614, 205654, 205725, 205744, 205864, 205964, 206218, 206743, 206764, 206800, 206882, 206890, 206894, 206986, 207141, 207436, 207547, 207669, 207723, 207874, 207912, 207964, 208142, 208207, 208245, 208559, 208587, 208623, 208706, 208754, 208925, 209252, 209332, 209378, 209474, 209567, 209605, 210063, 210325, 212093, 212202, 212247, 212285, 212314, 212367, 212412, 212431, 212940, 212957, 213189, 213580, 213749, 213868, 214072, 214096, 214108, 214264, 214283, 214358, 214426, 214690, 214767, 214787, 214836, 215039, 215164, 215271, 215280, 215854, 215916, 216075, 216087, 216306, 216363, 216389, 216406, 216716, 216842, 217031, 217112, 217428, 217594, 217621, 217876, 218052, 218556, 219053, 219215, 219330, 219370, 219598, 219600, 219663, 219988, 220043, 220163, 220277, 220575, 220599, 221051, 221332, 221536, 221560, 221579, 221608, 221661, 221671, 221738, 221810, 221858, 222142, 222199, 222308, 222364, 222651, 222802, 223063, 223380, 223487, 223551, 223638, 223659, 223866, 223965, 224060, 224159, 224226, 224306, 224362, 224501, 225085, 225173, 225175, 225516, 225518, 225648, 225707, 225965, 226271, 226512, 226767, 226794, 226850, 227064, 227150, 227380, 227804, 227868, 227990, 228039, 228063, 228508, 228658, 229131, 229282, 229293, 229452, 229471, 229550, 229695, 229772, 230096, 230204, 230358, 231022, 231474, 231512, 231514, 231623, 231807, 231959, 231997, 232040, 232616, 232749, 232918, 233194, 233296, 233370, 233735, 233976, 234187, 234255, 234412, 234428, 234538, 234696, 234956, 234980, 235068, 235581, 235682, 235758, 236464, 236490, 236656, 236783, 236900, 237026, 237051, 237102, 237236, 237328, 237412, 237560, 237579, 237902, 237951, 237959, 238120, 238443, 238610, 238635, 238788, 238978, 239130, 239567, 239892, 240103, 240446, 240503, 240760, 240967, 241343, 241714, 241778, 241871, 241992, 242103, 242388, 242437, 242444, 242591, 242927, 242967, 243424, 243687, 243719, 243914, 244106, 244186, 244314, 244364, 244380, 244490, 244648, 244876, 245213, 245290, 245526, 245684, 245931, 246032, 246061, 246252, 246402, 246442, 246551, 246594, 246893, 246949, 246978, 247066, 247111, 247188, 247242, 247420, 247450, 247677, 247778, 247854, 248336, 248357, 248549, 248663, 248669, 248872, 248930, 249205, 249418, 249456, 249519, 249544, 249730, 249884, 249901, 250031, 250055, 250277, 250336, 250455, 250650, 250667, 250826, 250878, 250900, 251435, 251527, 251711, 251863, 251906, 251925, 252042, 252084, 252239, 252250, 252862, 252916, 252919, 253314, 253371, 253664, 253802, 254154, 254356, 254530, 254572, 254682, 254828, 255196, 255318, 255485, 255517, 255626, 255819, 256015, 256178, 256290, 256368, 256446, 256642, 256844, 257031, 257120, 257483, 257855, 258074, 258114, 258309, 258799, 259188, 259450, 259952, 260989, 261173, 261194, 261330, 261618, 261642 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 34, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1549/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from
mali's largest paid row-10 class `n = 1 (mod 8)` (further
depth-18 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 148 (mod 262144): B = 87682834 (mod 154618822656), clock 34, endpoint 659108 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨87682834, 154618822656⟩, 34, [], 34⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87682834 154618822656 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 178 (mod 262144): B = 105377554 (mod 154618822656), clock 34, endpoint 792119 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨105377554, 154618822656⟩, 34, [], 34⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105377554 154618822656 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 204 (mod 262144): B = 120712978 (mod 154618822656), clock 34, endpoint 302465 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨120712978, 154618822656⟩, 34, [], 34⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120712978 154618822656 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 837 (mod 262144): B = 494071570 (mod 154618822656), clock 34, endpoint 11141732 + 3486784401 z. -/
def route3 : Chain :=
  ⟨⟨494071570, 154618822656⟩, 34, [], 34⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494071570 154618822656 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 906 (mod 262144): B = 534769426 (mod 154618822656), clock 34, endpoint 4019834 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨534769426, 154618822656⟩, 34, [], 34⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534769426 154618822656 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 975 (mod 262144): B = 575467282 (mod 154618822656), clock 34, endpoint 12977273 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨575467282, 154618822656⟩, 34, [], 34⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575467282 154618822656 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1215 (mod 262144): B = 717025042 (mod 154618822656), clock 34, endpoint 5389841 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨717025042, 154618822656⟩, 34, [], 34⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 717025042 154618822656 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1323 (mod 262144): B = 780726034 (mod 154618822656), clock 34, endpoint 5868677 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨780726034, 154618822656⟩, 34, [], 34⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780726034 154618822656 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1538 (mod 262144): B = 907538194 (mod 154618822656), clock 34, endpoint 20465750 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨907538194, 154618822656⟩, 34, [], 34⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907538194 154618822656 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1658 (mod 262144): B = 978317074 (mod 154618822656), clock 34, endpoint 22061873 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨978317074, 154618822656⟩, 34, [], 34⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978317074 154618822656 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1986 (mod 262144): B = 1171779346 (mod 154618822656), clock 34, endpoint 713464463 + 94143178827 z. -/
def route10 : Chain :=
  ⟨⟨1171779346, 154618822656⟩, 34, [], 34⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171779346 154618822656 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2303 (mod 262144): B = 1358753554 (mod 154618822656), clock 34, endpoint 10213679 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨1358753554, 154618822656⟩, 34, [], 34⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358753554 154618822656 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2452 (mod 262144): B = 1446637330 (mod 154618822656), clock 34, endpoint 10874297 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨1446637330, 154618822656⟩, 34, [], 34⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446637330 154618822656 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2685 (mod 262144): B = 1584066322 (mod 154618822656), clock 34, endpoint 11907344 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨1584066322, 154618822656⟩, 34, [], 34⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1584066322 154618822656 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2740 (mod 262144): B = 1616506642 (mod 154618822656), clock 34, endpoint 328082258 + 31381059609 z. -/
def route14 : Chain :=
  ⟨⟨1616506642, 154618822656⟩, 34, [], 34⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616506642 154618822656 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2815 (mod 262144): B = 1660743442 (mod 154618822656), clock 34, endpoint 37451162 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨1660743442, 154618822656⟩, 34, [], 34⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660743442 154618822656 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2839 (mod 262144): B = 1674899218 (mod 154618822656), clock 34, endpoint 4196711 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨1674899218, 154618822656⟩, 34, [], 34⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1674899218 154618822656 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3023 (mod 262144): B = 1783426834 (mod 154618822656), clock 34, endpoint 120653327 + 10460353203 z. -/
def route17 : Chain :=
  ⟨⟨1783426834, 154618822656⟩, 34, [], 34⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783426834 154618822656 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3182 (mod 262144): B = 1877208850 (mod 154618822656), clock 34, endpoint 4703627 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨1877208850, 154618822656⟩, 34, [], 34⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1877208850 154618822656 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3394 (mod 262144): B = 2002251538 (mod 154618822656), clock 34, endpoint 15050819 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨2002251538, 154618822656⟩, 34, [], 34⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2002251538 154618822656 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3629 (mod 262144): B = 2140860178 (mod 154618822656), clock 34, endpoint 5364245 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨2140860178, 154618822656⟩, 34, [], 34⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140860178 154618822656 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4005 (mod 262144): B = 2362634002 (mod 154618822656), clock 34, endpoint 5919932 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨2362634002, 154618822656⟩, 34, [], 34⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362634002 154618822656 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4664 (mod 262144): B = 2751328018 (mod 154618822656), clock 34, endpoint 20681588 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨2751328018, 154618822656⟩, 34, [], 34⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751328018 154618822656 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4709 (mod 262144): B = 2777870098 (mod 154618822656), clock 34, endpoint 6960368 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨2777870098, 154618822656⟩, 34, [], 34⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2777870098 154618822656 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4948 (mod 262144): B = 2918838034 (mod 154618822656), clock 34, endpoint 21940751 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨2918838034, 154618822656⟩, 34, [], 34⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2918838034 154618822656 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5743 (mod 262144): B = 3387748114 (mod 154618822656), clock 34, endpoint 2829503 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨3387748114, 154618822656⟩, 34, [], 34⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3387748114 154618822656 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5895 (mod 262144): B = 3477401362 (mod 154618822656), clock 34, endpoint 2904383 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨3477401362, 154618822656⟩, 34, [], 34⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477401362 154618822656 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5932 (mod 262144): B = 3499224850 (mod 154618822656), clock 34, endpoint 78910463 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨3499224850, 154618822656⟩, 34, [], 34⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3499224850 154618822656 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6155 (mod 262144): B = 3630755602 (mod 154618822656), clock 34, endpoint 9097400 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨3630755602, 154618822656⟩, 34, [], 34⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630755602 154618822656 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6429 (mod 262144): B = 3792367378 (mod 154618822656), clock 34, endpoint 28507025 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨3792367378, 154618822656⟩, 34, [], 34⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792367378 154618822656 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6522 (mod 262144): B = 3847221010 (mod 154618822656), clock 34, endpoint 260274203 + 10460353203 z. -/
def route30 : Chain :=
  ⟨⟨3847221010, 154618822656⟩, 34, [], 34⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3847221010 154618822656 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6983 (mod 262144): B = 4119129874 (mod 154618822656), clock 34, endpoint 10321094 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨4119129874, 154618822656⟩, 34, [], 34⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4119129874 154618822656 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7140 (mod 262144): B = 4211732242 (mod 154618822656), clock 34, endpoint 10553123 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨4211732242, 154618822656⟩, 34, [], 34⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4211732242 154618822656 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7359 (mod 262144): B = 4340903698 (mod 154618822656), clock 34, endpoint 97891031 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨4340903698, 154618822656⟩, 34, [], 34⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4340903698 154618822656 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7440 (mod 262144): B = 4388679442 (mod 154618822656), clock 34, endpoint 98968412 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨4388679442, 154618822656⟩, 34, [], 34⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4388679442 154618822656 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7815 (mod 262144): B = 4609863442 (mod 154618822656), clock 34, endpoint 11550701 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨4609863442, 154618822656⟩, 34, [], 34⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609863442 154618822656 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8288 (mod 262144): B = 4888850194 (mod 154618822656), clock 34, endpoint 4083248 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨4888850194, 154618822656⟩, 34, [], 34⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4888850194 154618822656 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8420 (mod 262144): B = 4966706962 (mod 154618822656), clock 34, endpoint 112003418 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨4966706962, 154618822656⟩, 34, [], 34⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966706962 154618822656 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8605 (mod 262144): B = 5075824402 (mod 154618822656), clock 34, endpoint 12718235 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨5075824402, 154618822656⟩, 34, [], 34⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075824402 154618822656 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8925 (mod 262144): B = 5264568082 (mod 154618822656), clock 34, endpoint 39573479 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨5264568082, 154618822656⟩, 34, [], 34⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5264568082 154618822656 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 9055 (mod 262144): B = 5341245202 (mod 154618822656), clock 34, endpoint 361348715 + 10460353203 z. -/
def route40 : Chain :=
  ⟨⟨5341245202, 154618822656⟩, 34, [], 34⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341245202 154618822656 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9074 (mod 262144): B = 5352451858 (mod 154618822656), clock 34, endpoint 40234097 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨5352451858, 154618822656⟩, 34, [], 34⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5352451858 154618822656 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9120 (mod 262144): B = 5379583762 (mod 154618822656), clock 34, endpoint 4493117 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨5379583762, 154618822656⟩, 34, [], 34⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5379583762 154618822656 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9176 (mod 262144): B = 5412613906 (mod 154618822656), clock 34, endpoint 13562111 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨5412613906, 154618822656⟩, 34, [], 34⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5412613906 154618822656 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9399 (mod 262144): B = 5544144658 (mod 154618822656), clock 34, endpoint 13891682 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨5544144658, 154618822656⟩, 34, [], 34⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5544144658 154618822656 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9426 (mod 262144): B = 5560069906 (mod 154618822656), clock 34, endpoint 41794751 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨5560069906, 154618822656⟩, 34, [], 34⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5560069906 154618822656 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9628 (mod 262144): B = 5679214354 (mod 154618822656), clock 34, endpoint 14230118 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨5679214354, 154618822656⟩, 34, [], 34⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5679214354 154618822656 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 9661 (mod 262144): B = 5698678546 (mod 154618822656), clock 34, endpoint 14278889 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨5698678546, 154618822656⟩, 34, [], 34⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5698678546 154618822656 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 9668 (mod 262144): B = 5702807314 (mod 154618822656), clock 34, endpoint 128603099 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨5702807314, 154618822656⟩, 34, [], 34⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702807314 154618822656 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 9904 (mod 262144): B = 5842005778 (mod 154618822656), clock 34, endpoint 131742146 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨5842005778, 154618822656⟩, 34, [], 34⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5842005778 154618822656 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 9916 (mod 262144): B = 5849083666 (mod 154618822656), clock 34, endpoint 43967252 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨5849083666, 154618822656⟩, 34, [], 34⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849083666 154618822656 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 10149 (mod 262144): B = 5986512658 (mod 154618822656), clock 34, endpoint 45000299 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨5986512658, 154618822656⟩, 34, [], 34⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5986512658 154618822656 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 10292 (mod 262144): B = 6070857490 (mod 154618822656), clock 34, endpoint 410708819 + 10460353203 z. -/
def route52 : Chain :=
  ⟨⟨6070857490, 154618822656⟩, 34, [], 34⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070857490 154618822656 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 10584 (mod 262144): B = 6243086098 (mod 154618822656), clock 34, endpoint 15642983 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨6243086098, 154618822656⟩, 34, [], 34⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6243086098 154618822656 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 10679 (mod 262144): B = 6299119378 (mod 154618822656), clock 34, endpoint 15783383 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨6299119378, 154618822656⟩, 34, [], 34⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6299119378 154618822656 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 10776 (mod 262144): B = 6356332306 (mod 154618822656), clock 34, endpoint 5308913 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨6356332306, 154618822656⟩, 34, [], 34⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6356332306 154618822656 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 10896 (mod 262144): B = 6427111186 (mod 154618822656), clock 34, endpoint 48312254 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨6427111186, 154618822656⟩, 34, [], 34⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427111186 154618822656 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 11399 (mod 262144): B = 6723792658 (mod 154618822656), clock 34, endpoint 5615822 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨6723792658, 154618822656⟩, 34, [], 34⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6723792658 154618822656 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 11432 (mod 262144): B = 6743256850 (mod 154618822656), clock 34, endpoint 50688704 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨6743256850, 154618822656⟩, 34, [], 34⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6743256850 154618822656 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 11583 (mod 262144): B = 6832320274 (mod 154618822656), clock 34, endpoint 17119397 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨6832320274, 154618822656⟩, 34, [], 34⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6832320274 154618822656 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 11773 (mod 262144): B = 6944386834 (mod 154618822656), clock 34, endpoint 17400197 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨6944386834, 154618822656⟩, 34, [], 34⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6944386834 154618822656 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 11851 (mod 262144): B = 6990393106 (mod 154618822656), clock 34, endpoint 5838491 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨6990393106, 154618822656⟩, 34, [], 34⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6990393106 154618822656 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 11895 (mod 262144): B = 7016345362 (mod 154618822656), clock 34, endpoint 52741496 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨7016345362, 154618822656⟩, 34, [], 34⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7016345362 154618822656 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 12092 (mod 262144): B = 7132540690 (mod 154618822656), clock 34, endpoint 17871644 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨7132540690, 154618822656⟩, 34, [], 34⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7132540690 154618822656 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 12111 (mod 262144): B = 7143747346 (mod 154618822656), clock 34, endpoint 17899724 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨7143747346, 154618822656⟩, 34, [], 34⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7143747346 154618822656 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 12128 (mod 262144): B = 7153774354 (mod 154618822656), clock 34, endpoint 53774543 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨7153774354, 154618822656⟩, 34, [], 34⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7153774354 154618822656 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 12223 (mod 262144): B = 7209807634 (mod 154618822656), clock 34, endpoint 54195743 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨7209807634, 154618822656⟩, 34, [], 34⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7209807634 154618822656 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 12504 (mod 262144): B = 7375548178 (mod 154618822656), clock 34, endpoint 498974438 + 10460353203 z. -/
def route67 : Chain :=
  ⟨⟨7375548178, 154618822656⟩, 34, [], 34⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7375548178 154618822656 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 12826 (mod 262144): B = 7565471506 (mod 154618822656), clock 34, endpoint 511823225 + 10460353203 z. -/
def route68 : Chain :=
  ⟨⟨7565471506, 154618822656⟩, 34, [], 34⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7565471506 154618822656 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 12906 (mod 262144): B = 7612657426 (mod 154618822656), clock 34, endpoint 171671825 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨7612657426, 154618822656⟩, 34, [], 34⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7612657426 154618822656 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 12942 (mod 262144): B = 7633891090 (mod 154618822656), clock 34, endpoint 172150661 + 3486784401 z. -/
def route70 : Chain :=
  ⟨⟨7633891090, 154618822656⟩, 34, [], 34⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7633891090 154618822656 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 13277 (mod 262144): B = 7831482130 (mod 154618822656), clock 34, endpoint 176606507 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨7831482130, 154618822656⟩, 34, [], 34⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7831482130 154618822656 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 13492 (mod 262144): B = 7958294290 (mod 154618822656), clock 34, endpoint 538398677 + 10460353203 z. -/
def route72 : Chain :=
  ⟨⟨7958294290, 154618822656⟩, 34, [], 34⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7958294290 154618822656 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 13893 (mod 262144): B = 8194813714 (mod 154618822656), clock 34, endpoint 61599980 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨8194813714, 154618822656⟩, 34, [], 34⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8194813714 154618822656 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 14152 (mod 262144): B = 8347578130 (mod 154618822656), clock 34, endpoint 20916101 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨8347578130, 154618822656⟩, 34, [], 34⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8347578130 154618822656 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 14154 (mod 262144): B = 8348757778 (mod 154618822656), clock 34, endpoint 188271506 + 3486784401 z. -/
def route75 : Chain :=
  ⟨⟨8348757778, 154618822656⟩, 34, [], 34⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8348757778 154618822656 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 14263 (mod 262144): B = 8413048594 (mod 154618822656), clock 34, endpoint 7026716 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨8413048594, 154618822656⟩, 34, [], 34⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8413048594 154618822656 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 14604 (mod 262144): B = 8614178578 (mod 154618822656), clock 34, endpoint 21584108 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨8614178578, 154618822656⟩, 34, [], 34⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8614178578 154618822656 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 14637 (mod 262144): B = 8633642770 (mod 154618822656), clock 34, endpoint 21632879 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨8633642770, 154618822656⟩, 34, [], 34⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8633642770 154618822656 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 14644 (mod 262144): B = 8637771538 (mod 154618822656), clock 34, endpoint 194789009 + 3486784401 z. -/
def route79 : Chain :=
  ⟨⟨8637771538, 154618822656⟩, 34, [], 34⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8637771538 154618822656 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 14954 (mod 262144): B = 8820616978 (mod 154618822656), clock 34, endpoint 596736983 + 10460353203 z. -/
def route80 : Chain :=
  ⟨⟨8820616978, 154618822656⟩, 34, [], 34⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8820616978 154618822656 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 15030 (mod 262144): B = 8865443602 (mod 154618822656), clock 34, endpoint 66641069 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨8865443602, 154618822656⟩, 34, [], 34⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8865443602 154618822656 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 15068 (mod 262144): B = 8887856914 (mod 154618822656), clock 34, endpoint 66809549 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨8887856914, 154618822656⟩, 34, [], 34⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8887856914 154618822656 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 15132 (mod 262144): B = 8925605650 (mod 154618822656), clock 34, endpoint 22364435 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨8925605650, 154618822656⟩, 34, [], 34⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8925605650 154618822656 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 15254 (mod 262144): B = 8997564178 (mod 154618822656), clock 34, endpoint 202902635 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨8997564178, 154618822656⟩, 34, [], 34⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8997564178 154618822656 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 15394 (mod 262144): B = 9080139538 (mod 154618822656), clock 34, endpoint 204764780 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨9080139538, 154618822656⟩, 34, [], 34⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9080139538 154618822656 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 15634 (mod 262144): B = 9221697298 (mod 154618822656), clock 34, endpoint 69319010 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨9221697298, 154618822656⟩, 34, [], 34⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9221697298 154618822656 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 15770 (mod 262144): B = 9301913362 (mod 154618822656), clock 34, endpoint 629297894 + 10460353203 z. -/
def route87 : Chain :=
  ⟨⟨9301913362, 154618822656⟩, 34, [], 34⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9301913362 154618822656 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 15884 (mod 262144): B = 9369153298 (mod 154618822656), clock 34, endpoint 211282283 + 3486784401 z. -/
def route88 : Chain :=
  ⟨⟨9369153298, 154618822656⟩, 34, [], 34⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9369153298 154618822656 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 16069 (mod 262144): B = 9478270738 (mod 154618822656), clock 34, endpoint 23749220 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨9478270738, 154618822656⟩, 34, [], 34⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9478270738 154618822656 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 16362 (mod 262144): B = 9651089170 (mod 154618822656), clock 34, endpoint 72546725 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨9651089170, 154618822656⟩, 34, [], 34⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9651089170 154618822656 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 16466 (mod 262144): B = 9712430866 (mod 154618822656), clock 34, endpoint 219023480 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨9712430866, 154618822656⟩, 34, [], 34⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9712430866 154618822656 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 16642 (mod 262144): B = 9816239890 (mod 154618822656), clock 34, endpoint 221364461 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨9816239890, 154618822656⟩, 34, [], 34⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9816239890 154618822656 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 17125 (mod 262144): B = 10101124882 (mod 154618822656), clock 34, endpoint 25309874 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨10101124882, 154618822656⟩, 34, [], 34⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10101124882 154618822656 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 17132 (mod 262144): B = 10105253650 (mod 154618822656), clock 34, endpoint 227881964 + 3486784401 z. -/
def route94 : Chain :=
  ⟨⟨10105253650, 154618822656⟩, 34, [], 34⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10105253650 154618822656 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 17223 (mod 262144): B = 10158927634 (mod 154618822656), clock 34, endpoint 76364120 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨10158927634, 154618822656⟩, 34, [], 34⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10158927634 154618822656 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 17380 (mod 262144): B = 10251530002 (mod 154618822656), clock 34, endpoint 77060207 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨10251530002, 154618822656⟩, 34, [], 34⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10251530002 154618822656 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 17442 (mod 262144): B = 10288099090 (mod 154618822656), clock 34, endpoint 696015848 + 10460353203 z. -/
def route97 : Chain :=
  ⟨⟨10288099090, 154618822656⟩, 34, [], 34⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10288099090 154618822656 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 17639 (mod 262144): B = 10404294418 (mod 154618822656), clock 34, endpoint 26069510 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨10404294418, 154618822656⟩, 34, [], 34⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10404294418 154618822656 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 17712 (mod 262144): B = 10447351570 (mod 154618822656), clock 34, endpoint 8725799 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨10447351570, 154618822656⟩, 34, [], 34⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10447351570 154618822656 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 17744 (mod 262144): B = 10466225938 (mod 154618822656), clock 34, endpoint 236022194 + 3486784401 z. -/
def route100 : Chain :=
  ⟨⟨10466225938, 154618822656⟩, 34, [], 34⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10466225938 154618822656 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 17802 (mod 262144): B = 10500435730 (mod 154618822656), clock 34, endpoint 710380955 + 10460353203 z. -/
def route101 : Chain :=
  ⟨⟨10500435730, 154618822656⟩, 34, [], 34⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10500435730 154618822656 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 17878 (mod 262144): B = 10545262354 (mod 154618822656), clock 34, endpoint 79268177 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨10545262354, 154618822656⟩, 34, [], 34⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10545262354 154618822656 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 18221 (mod 262144): B = 10747571986 (mod 154618822656), clock 34, endpoint 8976548 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨10747571986, 154618822656⟩, 34, [], 34⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10747571986 154618822656 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 18557 (mod 262144): B = 10945752850 (mod 154618822656), clock 34, endpoint 27426215 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨10945752850, 154618822656⟩, 34, [], 34⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10945752850 154618822656 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 18850 (mod 262144): B = 11118571282 (mod 154618822656), clock 34, endpoint 83577710 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨11118571282, 154618822656⟩, 34, [], 34⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11118571282 154618822656 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 19580 (mod 262144): B = 11549142802 (mod 154618822656), clock 34, endpoint 28938098 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨11549142802, 154618822656⟩, 34, [], 34⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11549142802 154618822656 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 19687 (mod 262144): B = 11612253970 (mod 154618822656), clock 34, endpoint 87288698 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨11612253970, 154618822656⟩, 34, [], 34⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11612253970 154618822656 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 19894 (mod 262144): B = 11734347538 (mod 154618822656), clock 34, endpoint 29402156 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨11734347538, 154618822656⟩, 34, [], 34⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11734347538 154618822656 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 20290 (mod 262144): B = 11967917842 (mod 154618822656), clock 34, endpoint 809659820 + 10460353203 z. -/
def route109 : Chain :=
  ⟨⟨11967917842, 154618822656⟩, 34, [], 34⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11967917842 154618822656 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 20536 (mod 262144): B = 12113014546 (mod 154618822656), clock 34, endpoint 30350963 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨12113014546, 154618822656⟩, 34, [], 34⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12113014546 154618822656 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 20703 (mod 262144): B = 12211515154 (mod 154618822656), clock 34, endpoint 2478419390 + 31381059609 z. -/
def route111 : Chain :=
  ⟨⟨12211515154, 154618822656⟩, 34, [], 34⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12211515154 154618822656 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 21514 (mod 262144): B = 12689862418 (mod 154618822656), clock 34, endpoint 95389022 + 1162261467 z. -/
def route112 : Chain :=
  ⟨⟨12689862418, 154618822656⟩, 34, [], 34⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12689862418 154618822656 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 21519 (mod 262144): B = 12692811538 (mod 154618822656), clock 34, endpoint 286233569 + 3486784401 z. -/
def route113 : Chain :=
  ⟨⟨12692811538, 154618822656⟩, 34, [], 34⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12692811538 154618822656 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 21535 (mod 262144): B = 12702248722 (mod 154618822656), clock 34, endpoint 31827377 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨12702248722, 154618822656⟩, 34, [], 34⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12702248722 154618822656 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 21778 (mod 262144): B = 12845575954 (mod 154618822656), clock 34, endpoint 289678538 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨12845575954, 154618822656⟩, 34, [], 34⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12845575954 154618822656 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 22175 (mod 262144): B = 13079736082 (mod 154618822656), clock 34, endpoint 98319683 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨13079736082, 154618822656⟩, 34, [], 34⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13079736082 154618822656 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 22179 (mod 262144): B = 13082095378 (mod 154618822656), clock 34, endpoint 10926380 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨13082095378, 154618822656⟩, 34, [], 34⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13082095378 154618822656 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 22502 (mod 262144): B = 13272608530 (mod 154618822656), clock 34, endpoint 99769493 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨13272608530, 154618822656⟩, 34, [], 34⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13272608530 154618822656 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 23054 (mod 262144): B = 13598191378 (mod 154618822656), clock 34, endpoint 306650645 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨13598191378, 154618822656⟩, 34, [], 34⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13598191378 154618822656 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 23216 (mod 262144): B = 13693742866 (mod 154618822656), clock 34, endpoint 11437238 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨13693742866, 154618822656⟩, 34, [], 34⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13693742866 154618822656 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 23348 (mod 262144): B = 13771599634 (mod 154618822656), clock 34, endpoint 310561148 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨13771599634, 154618822656⟩, 34, [], 34⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13771599634 154618822656 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 23400 (mod 262144): B = 13802270482 (mod 154618822656), clock 34, endpoint 34583645 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨13802270482, 154618822656⟩, 34, [], 34⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13802270482 154618822656 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 23834 (mod 262144): B = 14058254098 (mod 154618822656), clock 34, endpoint 105675149 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨14058254098, 154618822656⟩, 34, [], 34⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14058254098 154618822656 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 23845 (mod 262144): B = 14064742162 (mod 154618822656), clock 34, endpoint 105723920 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨14064742162, 154618822656⟩, 34, [], 34⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14064742162 154618822656 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 24002 (mod 262144): B = 14157344530 (mod 154618822656), clock 34, endpoint 106420007 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨14157344530, 154618822656⟩, 34, [], 34⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14157344530 154618822656 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 24010 (mod 262144): B = 14162063122 (mod 154618822656), clock 34, endpoint 106455476 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨14162063122, 154618822656⟩, 34, [], 34⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14162063122 154618822656 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 24029 (mod 262144): B = 14173269778 (mod 154618822656), clock 34, endpoint 106539716 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨14173269778, 154618822656⟩, 34, [], 34⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14173269778 154618822656 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 24779 (mod 262144): B = 14615637778 (mod 154618822656), clock 34, endpoint 36621659 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨14615637778, 154618822656⟩, 34, [], 34⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14615637778 154618822656 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 24844 (mod 262144): B = 14653976338 (mod 154618822656), clock 34, endpoint 110153162 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨14653976338, 154618822656⟩, 34, [], 34⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14653976338 154618822656 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 24852 (mod 262144): B = 14658694930 (mod 154618822656), clock 34, endpoint 110188631 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨14658694930, 154618822656⟩, 34, [], 34⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14658694930 154618822656 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 25208 (mod 262144): B = 14868672274 (mod 154618822656), clock 34, endpoint 335301059 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨14868672274, 154618822656⟩, 34, [], 34⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14868672274 154618822656 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 25262 (mod 262144): B = 14900522770 (mod 154618822656), clock 34, endpoint 336019313 + 3486784401 z. -/
def route132 : Chain :=
  ⟨⟨14900522770, 154618822656⟩, 34, [], 34⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14900522770 154618822656 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 25396 (mod 262144): B = 14979559186 (mod 154618822656), clock 34, endpoint 1013404952 + 10460353203 z. -/
def route133 : Chain :=
  ⟨⟨14979559186, 154618822656⟩, 34, [], 34⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14979559186 154618822656 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 25575 (mod 262144): B = 15085137682 (mod 154618822656), clock 34, endpoint 12599354 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨15085137682, 154618822656⟩, 34, [], 34⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15085137682 154618822656 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 25607 (mod 262144): B = 15104012050 (mod 154618822656), clock 34, endpoint 37845353 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨15104012050, 154618822656⟩, 34, [], 34⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15104012050 154618822656 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 26038 (mod 262144): B = 15358226194 (mod 154618822656), clock 34, endpoint 115446971 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨15358226194, 154618822656⟩, 34, [], 34⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15358226194 154618822656 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 26076 (mod 262144): B = 15380639506 (mod 154618822656), clock 34, endpoint 115615451 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨15380639506, 154618822656⟩, 34, [], 34⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15380639506 154618822656 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 26362 (mod 262144): B = 15549329170 (mod 154618822656), clock 34, endpoint 350650442 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨15549329170, 154618822656⟩, 34, [], 34⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15549329170 154618822656 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 26414 (mod 262144): B = 15580000018 (mod 154618822656), clock 34, endpoint 1054026290 + 10460353203 z. -/
def route139 : Chain :=
  ⟨⟨15580000018, 154618822656⟩, 34, [], 34⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15580000018 154618822656 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 26498 (mod 262144): B = 15629545234 (mod 154618822656), clock 34, endpoint 117486461 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨15629545234, 154618822656⟩, 34, [], 34⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15629545234 154618822656 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 26699 (mod 262144): B = 15748099858 (mod 154618822656), clock 34, endpoint 118377632 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨15748099858, 154618822656⟩, 34, [], 34⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15748099858 154618822656 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 26766 (mod 262144): B = 15787618066 (mod 154618822656), clock 34, endpoint 118674686 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨15787618066, 154618822656⟩, 34, [], 34⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15787618066 154618822656 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 26831 (mod 262144): B = 15825956626 (mod 154618822656), clock 34, endpoint 118962875 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨15825956626, 154618822656⟩, 34, [], 34⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15825956626 154618822656 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 26866 (mod 262144): B = 15846600466 (mod 154618822656), clock 34, endpoint 9648562313 + 94143178827 z. -/
def route144 : Chain :=
  ⟨⟨15846600466, 154618822656⟩, 34, [], 34⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15846600466 154618822656 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 27056 (mod 262144): B = 15958667026 (mod 154618822656), clock 34, endpoint 119960453 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨15958667026, 154618822656⟩, 34, [], 34⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15958667026 154618822656 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 27130 (mod 262144): B = 16002314002 (mod 154618822656), clock 34, endpoint 360865631 + 3486784401 z. -/
def route146 : Chain :=
  ⟨⟨16002314002, 154618822656⟩, 34, [], 34⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16002314002 154618822656 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 27470 (mod 262144): B = 16202854162 (mod 154618822656), clock 34, endpoint 121795994 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨16202854162, 154618822656⟩, 34, [], 34⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16202854162 154618822656 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 27565 (mod 262144): B = 16258887442 (mod 154618822656), clock 34, endpoint 122217194 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨16258887442, 154618822656⟩, 34, [], 34⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16258887442 154618822656 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 27831 (mod 262144): B = 16415780626 (mod 154618822656), clock 34, endpoint 123396554 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨16415780626, 154618822656⟩, 34, [], 34⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16415780626 154618822656 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 28000 (mod 262144): B = 16515460882 (mod 154618822656), clock 34, endpoint 41381948 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨16515460882, 154618822656⟩, 34, [], 34⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16515460882 154618822656 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 28043 (mod 262144): B = 16540823314 (mod 154618822656), clock 34, endpoint 41445497 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨16540823314, 154618822656⟩, 34, [], 34⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16540823314 154618822656 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 28219 (mod 262144): B = 16644632338 (mod 154618822656), clock 34, endpoint 41705606 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨16644632338, 154618822656⟩, 34, [], 34⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16644632338 154618822656 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 28331 (mod 262144): B = 16710692626 (mod 154618822656), clock 34, endpoint 125613389 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨16710692626, 154618822656⟩, 34, [], 34⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16710692626 154618822656 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 28376 (mod 262144): B = 16737234706 (mod 154618822656), clock 34, endpoint 41937635 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨16737234706, 154618822656⟩, 34, [], 34⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16737234706 154618822656 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 28588 (mod 262144): B = 16862277394 (mod 154618822656), clock 34, endpoint 126752843 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨16862277394, 154618822656⟩, 34, [], 34⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16862277394 154618822656 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 28687 (mod 262144): B = 16920669970 (mod 154618822656), clock 34, endpoint 381575330 + 3486784401 z. -/
def route156 : Chain :=
  ⟨⟨16920669970, 154618822656⟩, 34, [], 34⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16920669970 154618822656 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 28694 (mod 262144): B = 16924798738 (mod 154618822656), clock 34, endpoint 1145005310 + 10460353203 z. -/
def route157 : Chain :=
  ⟨⟨16924798738, 154618822656⟩, 34, [], 34⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16924798738 154618822656 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 28810 (mod 262144): B = 16993218322 (mod 154618822656), clock 34, endpoint 127737119 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨16993218322, 154618822656⟩, 34, [], 34⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16993218322 154618822656 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 28814 (mod 262144): B = 16995577618 (mod 154618822656), clock 34, endpoint 383264561 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨16995577618, 154618822656⟩, 34, [], 34⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16995577618 154618822656 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 28906 (mod 262144): B = 17049841426 (mod 154618822656), clock 34, endpoint 384488255 + 3486784401 z. -/
def route160 : Chain :=
  ⟨⟨17049841426, 154618822656⟩, 34, [], 34⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17049841426 154618822656 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 29035 (mod 262144): B = 17125928722 (mod 154618822656), clock 34, endpoint 128734697 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨17125928722, 154618822656⟩, 34, [], 34⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17125928722 154618822656 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 29080 (mod 262144): B = 17152470802 (mod 154618822656), clock 34, endpoint 42978071 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨17152470802, 154618822656⟩, 34, [], 34⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17152470802 154618822656 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 29174 (mod 262144): B = 17207914258 (mod 154618822656), clock 34, endpoint 388052930 + 3486784401 z. -/
def route163 : Chain :=
  ⟨⟨17207914258, 154618822656⟩, 34, [], 34⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17207914258 154618822656 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 29191 (mod 262144): B = 17217941266 (mod 154618822656), clock 34, endpoint 14380706 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨17217941266, 154618822656⟩, 34, [], 34⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17217941266 154618822656 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 29565 (mod 262144): B = 17438535442 (mod 154618822656), clock 34, endpoint 43694849 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨17438535442, 154618822656⟩, 34, [], 34⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17438535442 154618822656 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 29639 (mod 262144): B = 17482182418 (mod 154618822656), clock 34, endpoint 131412638 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨17482182418, 154618822656⟩, 34, [], 34⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17482182418 154618822656 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 29770 (mod 262144): B = 17559449362 (mod 154618822656), clock 34, endpoint 1187941025 + 10460353203 z. -/
def route167 : Chain :=
  ⟨⟨17559449362, 154618822656⟩, 34, [], 34⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17559449362 154618822656 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 29813 (mod 262144): B = 17584811794 (mod 154618822656), clock 34, endpoint 396552287 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨17584811794, 154618822656⟩, 34, [], 34⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17584811794 154618822656 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 30322 (mod 262144): B = 17885032210 (mod 154618822656), clock 34, endpoint 403322510 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨17885032210, 154618822656⟩, 34, [], 34⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17885032210 154618822656 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 30800 (mod 262144): B = 18166968082 (mod 154618822656), clock 34, endpoint 136560134 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨18166968082, 154618822656⟩, 34, [], 34⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18166968082 154618822656 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 30997 (mod 262144): B = 18283163410 (mod 154618822656), clock 34, endpoint 45811190 + 387420489 z. -/
def route171 : Chain :=
  ⟨⟨18283163410, 154618822656⟩, 34, [], 34⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18283163410 154618822656 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 31071 (mod 262144): B = 18326810386 (mod 154618822656), clock 34, endpoint 137761661 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨18326810386, 154618822656⟩, 34, [], 34⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18326810386 154618822656 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 31076 (mod 262144): B = 18329759506 (mod 154618822656), clock 34, endpoint 137783828 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨18329759506, 154618822656⟩, 34, [], 34⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18329759506 154618822656 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 31298 (mod 262144): B = 18460700434 (mod 154618822656), clock 34, endpoint 138768104 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨18460700434, 154618822656⟩, 34, [], 34⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18460700434 154618822656 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 31394 (mod 262144): B = 18517323538 (mod 154618822656), clock 34, endpoint 417581210 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨18517323538, 154618822656⟩, 34, [], 34⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18517323538 154618822656 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 31447 (mod 262144): B = 18548584210 (mod 154618822656), clock 34, endpoint 1254858500 + 10460353203 z. -/
def route176 : Chain :=
  ⟨⟨18548584210, 154618822656⟩, 34, [], 34⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18548584210 154618822656 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 31570 (mod 262144): B = 18621132562 (mod 154618822656), clock 34, endpoint 419922191 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨18621132562, 154618822656⟩, 34, [], 34⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18621132562 154618822656 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 31659 (mod 262144): B = 18673626898 (mod 154618822656), clock 34, endpoint 140368661 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨18673626898, 154618822656⟩, 34, [], 34⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18673626898 154618822656 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 32258 (mod 262144): B = 19026931474 (mod 154618822656), clock 34, endpoint 1287219890 + 10460353203 z. -/
def route179 : Chain :=
  ⟨⟨19026931474, 154618822656⟩, 34, [], 34⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19026931474 154618822656 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 32370 (mod 262144): B = 19092991762 (mod 154618822656), clock 34, endpoint 1291689038 + 10460353203 z. -/
def route180 : Chain :=
  ⟨⟨19092991762, 154618822656⟩, 34, [], 34⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19092991762 154618822656 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 32477 (mod 262144): B = 19156102930 (mod 154618822656), clock 34, endpoint 431986223 + 3486784401 z. -/
def route181 : Chain :=
  ⟨⟨19156102930, 154618822656⟩, 34, [], 34⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19156102930 154618822656 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 32541 (mod 262144): B = 19193851666 (mod 154618822656), clock 34, endpoint 144279164 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨19193851666, 154618822656⟩, 34, [], 34⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19193851666 154618822656 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 32628 (mod 262144): B = 19245166354 (mod 154618822656), clock 34, endpoint 1301984030 + 10460353203 z. -/
def route183 : Chain :=
  ⟨⟨19245166354, 154618822656⟩, 34, [], 34⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19245166354 154618822656 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 32976 (mod 262144): B = 19450425106 (mod 154618822656), clock 34, endpoint 48735938 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨19450425106, 154618822656⟩, 34, [], 34⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19450425106 154618822656 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 33149 (mod 262144): B = 19552464658 (mod 154618822656), clock 34, endpoint 16330538 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨19552464658, 154618822656⟩, 34, [], 34⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19552464658 154618822656 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 33296 (mod 262144): B = 19639168786 (mod 154618822656), clock 34, endpoint 147626588 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨19639168786, 154618822656⟩, 34, [], 34⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19639168786 154618822656 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 33491 (mod 262144): B = 19754184466 (mod 154618822656), clock 34, endpoint 16499018 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨19754184466, 154618822656⟩, 34, [], 34⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19754184466 154618822656 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 33709 (mod 262144): B = 19882766098 (mod 154618822656), clock 34, endpoint 448373090 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨19882766098, 154618822656⟩, 34, [], 34⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19882766098 154618822656 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 33999 (mod 262144): B = 20053815058 (mod 154618822656), clock 34, endpoint 50247821 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨20053815058, 154618822656⟩, 34, [], 34⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20053815058 154618822656 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 34032 (mod 262144): B = 20073279250 (mod 154618822656), clock 34, endpoint 50296592 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨20073279250, 154618822656⟩, 34, [], 34⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20073279250 154618822656 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 34287 (mod 262144): B = 20223684370 (mod 154618822656), clock 34, endpoint 152020361 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨20223684370, 154618822656⟩, 34, [], 34⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20223684370 154618822656 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 34508 (mod 262144): B = 20354035474 (mod 154618822656), clock 34, endpoint 51000068 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨20354035474, 154618822656⟩, 34, [], 34⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20354035474 154618822656 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 34520 (mod 262144): B = 20361113362 (mod 154618822656), clock 34, endpoint 153053408 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨20361113362, 154618822656⟩, 34, [], 34⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20361113362 154618822656 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 34619 (mod 262144): B = 20419505938 (mod 154618822656), clock 34, endpoint 17054705 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨20419505938, 154618822656⟩, 34, [], 34⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20419505938 154618822656 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 34955 (mod 262144): B = 20617686802 (mod 154618822656), clock 34, endpoint 51660686 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨20617686802, 154618822656⟩, 34, [], 34⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20617686802 154618822656 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 35261 (mod 262144): B = 20798172946 (mod 154618822656), clock 34, endpoint 17370974 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨20798172946, 154618822656⟩, 34, [], 34⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20798172946 154618822656 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 35516 (mod 262144): B = 20948578066 (mod 154618822656), clock 34, endpoint 157469348 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨20948578066, 154618822656⟩, 34, [], 34⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20948578066 154618822656 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 36052 (mod 262144): B = 21264723730 (mod 154618822656), clock 34, endpoint 159845798 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨21264723730, 154618822656⟩, 34, [], 34⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21264723730 154618822656 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 36140 (mod 262144): B = 21316628242 (mod 154618822656), clock 34, endpoint 480707885 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨21316628242, 154618822656⟩, 34, [], 34⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21316628242 154618822656 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 36144 (mod 262144): B = 21318987538 (mod 154618822656), clock 34, endpoint 53417900 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨21318987538, 154618822656⟩, 34, [], 34⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21318987538 154618822656 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 36653 (mod 262144): B = 21619207954 (mod 154618822656), clock 34, endpoint 54170147 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨21619207954, 154618822656⟩, 34, [], 34⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21619207954 154618822656 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 36758 (mod 262144): B = 21681139474 (mod 154618822656), clock 34, endpoint 488927918 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨21681139474, 154618822656⟩, 34, [], 34⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21681139474 154618822656 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 36980 (mod 262144): B = 21812080402 (mod 154618822656), clock 34, endpoint 491880746 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨21812080402, 154618822656⟩, 34, [], 34⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21812080402 154618822656 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 37053 (mod 262144): B = 21855137554 (mod 154618822656), clock 34, endpoint 54761303 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨21855137554, 154618822656⟩, 34, [], 34⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21855137554 154618822656 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 37215 (mod 262144): B = 21950689042 (mod 154618822656), clock 34, endpoint 495006491 + 3486784401 z. -/
def route205 : Chain :=
  ⟨⟨21950689042, 154618822656⟩, 34, [], 34⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21950689042 154618822656 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 37367 (mod 262144): B = 22040342290 (mod 154618822656), clock 34, endpoint 55225361 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨22040342290, 154618822656⟩, 34, [], 34⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22040342290 154618822656 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 37422 (mod 262144): B = 22072782610 (mod 154618822656), clock 34, endpoint 165919934 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨22072782610, 154618822656⟩, 34, [], 34⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22072782610 154618822656 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 37530 (mod 262144): B = 22136483602 (mod 154618822656), clock 34, endpoint 1497588932 + 10460353203 z. -/
def route208 : Chain :=
  ⟨⟨22136483602, 154618822656⟩, 34, [], 34⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22136483602 154618822656 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 37646 (mod 262144): B = 22204903186 (mod 154618822656), clock 34, endpoint 500739230 + 3486784401 z. -/
def route209 : Chain :=
  ⟨⟨22204903186, 154618822656⟩, 34, [], 34⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22204903186 154618822656 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 37648 (mod 262144): B = 22206082834 (mod 154618822656), clock 34, endpoint 500765834 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨22206082834, 154618822656⟩, 34, [], 34⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22206082834 154618822656 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 37781 (mod 262144): B = 22284529426 (mod 154618822656), clock 34, endpoint 502534874 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨22284529426, 154618822656⟩, 34, [], 34⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22284529426 154618822656 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 38100 (mod 262144): B = 22472683282 (mod 154618822656), clock 34, endpoint 506777897 + 3486784401 z. -/
def route212 : Chain :=
  ⟨⟨22472683282, 154618822656⟩, 34, [], 34⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22472683282 154618822656 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 38245 (mod 262144): B = 22558207762 (mod 154618822656), clock 34, endpoint 169568849 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨22558207762, 154618822656⟩, 34, [], 34⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22558207762 154618822656 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 38264 (mod 262144): B = 22569414418 (mod 154618822656), clock 34, endpoint 169653089 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨22569414418, 154618822656⟩, 34, [], 34⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22569414418 154618822656 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 38283 (mod 262144): B = 22580621074 (mod 154618822656), clock 34, endpoint 169737329 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨22580621074, 154618822656⟩, 34, [], 34⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22580621074 154618822656 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 38461 (mod 262144): B = 22685609746 (mod 154618822656), clock 34, endpoint 56842175 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨22685609746, 154618822656⟩, 34, [], 34⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22685609746 154618822656 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 38540 (mod 262144): B = 22732205842 (mod 154618822656), clock 34, endpoint 170876783 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨22732205842, 154618822656⟩, 34, [], 34⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22732205842 154618822656 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 38628 (mod 262144): B = 22784110354 (mod 154618822656), clock 34, endpoint 513800840 + 3486784401 z. -/
def route218 : Chain :=
  ⟨⟨22784110354, 154618822656⟩, 34, [], 34⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22784110354 154618822656 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 38685 (mod 262144): B = 22817730322 (mod 154618822656), clock 34, endpoint 514559000 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨22817730322, 154618822656⟩, 34, [], 34⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22817730322 154618822656 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 38762 (mod 262144): B = 22863146770 (mod 154618822656), clock 34, endpoint 171861059 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨22863146770, 154618822656⟩, 34, [], 34⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22863146770 154618822656 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 38930 (mod 262144): B = 22962237202 (mod 154618822656), clock 34, endpoint 172605917 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨22962237202, 154618822656⟩, 34, [], 34⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22962237202 154618822656 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 39008 (mod 262144): B = 23008243474 (mod 154618822656), clock 34, endpoint 57650582 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨23008243474, 154618822656⟩, 34, [], 34⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23008243474 154618822656 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 39348 (mod 262144): B = 23208783634 (mod 154618822656), clock 34, endpoint 523377578 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨23208783634, 154618822656⟩, 34, [], 34⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23208783634 154618822656 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 39484 (mod 262144): B = 23288999698 (mod 154618822656), clock 34, endpoint 58354058 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨23288999698, 154618822656⟩, 34, [], 34⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23288999698 154618822656 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 39503 (mod 262144): B = 23300206354 (mod 154618822656), clock 34, endpoint 58382138 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨23300206354, 154618822656⟩, 34, [], 34⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23300206354 154618822656 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 39574 (mod 262144): B = 23342083858 (mod 154618822656), clock 34, endpoint 1579150829 + 10460353203 z. -/
def route226 : Chain :=
  ⟨⟨23342083858, 154618822656⟩, 34, [], 34⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23342083858 154618822656 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 39589 (mod 262144): B = 23350931218 (mod 154618822656), clock 34, endpoint 4739248136 + 31381059609 z. -/
def route227 : Chain :=
  ⟨⟨23350931218, 154618822656⟩, 34, [], 34⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23350931218 154618822656 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 39958 (mod 262144): B = 23568576274 (mod 154618822656), clock 34, endpoint 531491204 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨23568576274, 154618822656⟩, 34, [], 34⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23568576274 154618822656 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 40005 (mod 262144): B = 23596298002 (mod 154618822656), clock 34, endpoint 177372119 + 1162261467 z. -/
def route229 : Chain :=
  ⟨⟨23596298002, 154618822656⟩, 34, [], 34⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23596298002 154618822656 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 40012 (mod 262144): B = 23600426770 (mod 154618822656), clock 34, endpoint 59134385 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨23600426770, 154618822656⟩, 34, [], 34⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23600426770 154618822656 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 40123 (mod 262144): B = 23665897234 (mod 154618822656), clock 34, endpoint 19766144 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨23665897234, 154618822656⟩, 34, [], 34⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23665897234 154618822656 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 40440 (mod 262144): B = 23852871442 (mod 154618822656), clock 34, endpoint 59766923 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨23852871442, 154618822656⟩, 34, [], 34⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23852871442 154618822656 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 40611 (mod 262144): B = 23953731346 (mod 154618822656), clock 34, endpoint 60019643 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨23953731346, 154618822656⟩, 34, [], 34⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23953731346 154618822656 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 40797 (mod 262144): B = 24063438610 (mod 154618822656), clock 34, endpoint 60294530 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨24063438610, 154618822656⟩, 34, [], 34⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24063438610 154618822656 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 40955 (mod 262144): B = 24156630802 (mod 154618822656), clock 34, endpoint 20176013 + 129140163 z. -/
def route235 : Chain :=
  ⟨⟨24156630802, 154618822656⟩, 34, [], 34⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24156630802 154618822656 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 41084 (mod 262144): B = 24232718098 (mod 154618822656), clock 34, endpoint 20239562 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨24232718098, 154618822656⟩, 34, [], 34⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24232718098 154618822656 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 41250 (mod 262144): B = 24330628882 (mod 154618822656), clock 34, endpoint 182892044 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨24330628882, 154618822656⟩, 34, [], 34⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24330628882 154618822656 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 41496 (mod 262144): B = 24475725586 (mod 154618822656), clock 34, endpoint 61327577 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨24475725586, 154618822656⟩, 34, [], 34⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24475725586 154618822656 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 41739 (mod 262144): B = 24619052818 (mod 154618822656), clock 34, endpoint 555180338 + 3486784401 z. -/
def route239 : Chain :=
  ⟨⟨24619052818, 154618822656⟩, 34, [], 34⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24619052818 154618822656 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 41908 (mod 262144): B = 24718733074 (mod 154618822656), clock 34, endpoint 185809403 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨24718733074, 154618822656⟩, 34, [], 34⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24718733074 154618822656 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 41935 (mod 262144): B = 24734658322 (mod 154618822656), clock 34, endpoint 185929112 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨24734658322, 154618822656⟩, 34, [], 34⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24734658322 154618822656 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 42079 (mod 262144): B = 24819592978 (mod 154618822656), clock 34, endpoint 186567563 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨24819592978, 154618822656⟩, 34, [], 34⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24819592978 154618822656 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 42286 (mod 262144): B = 24941686546 (mod 154618822656), clock 34, endpoint 62495111 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨24941686546, 154618822656⟩, 34, [], 34⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24941686546 154618822656 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 42588 (mod 262144): B = 25119813394 (mod 154618822656), clock 34, endpoint 188824304 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨25119813394, 154618822656⟩, 34, [], 34⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25119813394 154618822656 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 42592 (mod 262144): B = 25122172690 (mod 154618822656), clock 34, endpoint 20982449 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨25122172690, 154618822656⟩, 34, [], 34⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25122172690 154618822656 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 42795 (mod 262144): B = 25241906962 (mod 154618822656), clock 34, endpoint 63247358 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨25241906962, 154618822656⟩, 34, [], 34⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25241906962 154618822656 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 42928 (mod 262144): B = 25320353554 (mod 154618822656), clock 34, endpoint 63443918 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨25320353554, 154618822656⟩, 34, [], 34⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25320353554 154618822656 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 42990 (mod 262144): B = 25356922642 (mod 154618822656), clock 34, endpoint 63535547 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨25356922642, 154618822656⟩, 34, [], 34⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25356922642 154618822656 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 43095 (mod 262144): B = 25418854162 (mod 154618822656), clock 34, endpoint 5158948745 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨25418854162, 154618822656⟩, 34, [], 34⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25418854162 154618822656 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 43211 (mod 262144): B = 25487273746 (mod 154618822656), clock 34, endpoint 191586485 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨25487273746, 154618822656⟩, 34, [], 34⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25487273746 154618822656 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 43511 (mod 262144): B = 25664220946 (mod 154618822656), clock 34, endpoint 192916586 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨25664220946, 154618822656⟩, 34, [], 34⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25664220946 154618822656 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 43927 (mod 262144): B = 25909587730 (mod 154618822656), clock 34, endpoint 64920332 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨25909587730, 154618822656⟩, 34, [], 34⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25909587730 154618822656 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 43930 (mod 262144): B = 25911357202 (mod 154618822656), clock 34, endpoint 15776717834 + 94143178827 z. -/
def route253 : Chain :=
  ⟨⟨25911357202, 154618822656⟩, 34, [], 34⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25911357202 154618822656 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 44239 (mod 262144): B = 26093612818 (mod 154618822656), clock 34, endpoint 196144301 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨26093612818, 154618822656⟩, 34, [], 34⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26093612818 154618822656 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 44398 (mod 262144): B = 26187394834 (mod 154618822656), clock 34, endpoint 65616419 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨26187394834, 154618822656⟩, 34, [], 34⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26187394834 154618822656 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 44567 (mod 262144): B = 26287075090 (mod 154618822656), clock 34, endpoint 197598548 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨26287075090, 154618822656⟩, 34, [], 34⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26287075090 154618822656 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 44748 (mod 262144): B = 26393833234 (mod 154618822656), clock 34, endpoint 198401042 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨26393833234, 154618822656⟩, 34, [], 34⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26393833234 154618822656 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 44907 (mod 262144): B = 26487615250 (mod 154618822656), clock 34, endpoint 66368666 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨26487615250, 154618822656⟩, 34, [], 34⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26487615250 154618822656 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 44988 (mod 262144): B = 26535390994 (mod 154618822656), clock 34, endpoint 66488375 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨26535390994, 154618822656⟩, 34, [], 34⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26535390994 154618822656 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 45621 (mod 262144): B = 26908749586 (mod 154618822656), clock 34, endpoint 606814922 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨26908749586, 154618822656⟩, 34, [], 34⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26908749586 154618822656 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 45786 (mod 262144): B = 27006070546 (mod 154618822656), clock 34, endpoint 1827028766 + 10460353203 z. -/
def route261 : Chain :=
  ⟨⟨27006070546, 154618822656⟩, 34, [], 34⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27006070546 154618822656 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 45930 (mod 262144): B = 27091005202 (mod 154618822656), clock 34, endpoint 67880549 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨27091005202, 154618822656⟩, 34, [], 34⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27091005202 154618822656 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 46092 (mod 262144): B = 27186556690 (mod 154618822656), clock 34, endpoint 613079705 + 3486784401 z. -/
def route263 : Chain :=
  ⟨⟨27186556690, 154618822656⟩, 34, [], 34⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27186556690 154618822656 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 46149 (mod 262144): B = 27220176658 (mod 154618822656), clock 34, endpoint 613837865 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨27220176658, 154618822656⟩, 34, [], 34⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27220176658 154618822656 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 46318 (mod 262144): B = 27319856914 (mod 154618822656), clock 34, endpoint 1848257210 + 10460353203 z. -/
def route265 : Chain :=
  ⟨⟨27319856914, 154618822656⟩, 34, [], 34⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27319856914 154618822656 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 46531 (mod 262144): B = 27445489426 (mod 154618822656), clock 34, endpoint 22922921 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨27445489426, 154618822656⟩, 34, [], 34⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27445489426 154618822656 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 46892 (mod 262144): B = 27658415890 (mod 154618822656), clock 34, endpoint 207906842 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨27658415890, 154618822656⟩, 34, [], 34⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27658415890 154618822656 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 46941 (mod 262144): B = 27687317266 (mod 154618822656), clock 34, endpoint 208124093 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨27687317266, 154618822656⟩, 34, [], 34⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27687317266 154618822656 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 47135 (mod 262144): B = 27801743122 (mod 154618822656), clock 34, endpoint 23220470 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨27801743122, 154618822656⟩, 34, [], 34⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27801743122 154618822656 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 47623 (mod 262144): B = 28089577234 (mod 154618822656), clock 34, endpoint 70382621 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨28089577234, 154618822656⟩, 34, [], 34⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28089577234 154618822656 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 47866 (mod 262144): B = 28232904466 (mod 154618822656), clock 34, endpoint 636675725 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨28232904466, 154618822656⟩, 34, [], 34⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28232904466 154618822656 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 48014 (mod 262144): B = 28320198418 (mod 154618822656), clock 34, endpoint 5747798495 + 31381059609 z. -/
def route272 : Chain :=
  ⟨⟨28320198418, 154618822656⟩, 34, [], 34⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28320198418 154618822656 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 48216 (mod 262144): B = 28439342866 (mod 154618822656), clock 34, endpoint 213777029 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨28439342866, 154618822656⟩, 34, [], 34⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28439342866 154618822656 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 48400 (mod 262144): B = 28547870482 (mod 154618822656), clock 34, endpoint 214592825 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨28547870482, 154618822656⟩, 34, [], 34⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28547870482 154618822656 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 48418 (mod 262144): B = 28558487314 (mod 154618822656), clock 34, endpoint 71557544 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨28558487314, 154618822656⟩, 34, [], 34⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28558487314 154618822656 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 48430 (mod 262144): B = 28565565202 (mod 154618822656), clock 34, endpoint 214725836 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨28565565202, 154618822656⟩, 34, [], 34⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28565565202 154618822656 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 48882 (mod 262144): B = 28832165650 (mod 154618822656), clock 34, endpoint 216729857 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨28832165650, 154618822656⟩, 34, [], 34⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28832165650 154618822656 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 48939 (mod 262144): B = 28865785618 (mod 154618822656), clock 34, endpoint 216982577 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨28865785618, 154618822656⟩, 34, [], 34⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28865785618 154618822656 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 48946 (mod 262144): B = 28869914386 (mod 154618822656), clock 34, endpoint 72337871 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨28869914386, 154618822656⟩, 34, [], 34⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28869914386 154618822656 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 48982 (mod 262144): B = 28891148050 (mod 154618822656), clock 34, endpoint 217173224 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨28891148050, 154618822656⟩, 34, [], 34⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28891148050 154618822656 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 49215 (mod 262144): B = 29028577042 (mod 154618822656), clock 34, endpoint 218206271 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨29028577042, 154618822656⟩, 34, [], 34⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29028577042 154618822656 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 49380 (mod 262144): B = 29125898002 (mod 154618822656), clock 34, endpoint 218937827 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨29125898002, 154618822656⟩, 34, [], 34⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29125898002 154618822656 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 49436 (mod 262144): B = 29158928146 (mod 154618822656), clock 34, endpoint 73062038 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨29158928146, 154618822656⟩, 34, [], 34⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29158928146 154618822656 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 49498 (mod 262144): B = 29195497234 (mod 154618822656), clock 34, endpoint 1975149002 + 10460353203 z. -/
def route284 : Chain :=
  ⟨⟨29195497234, 154618822656⟩, 34, [], 34⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29195497234 154618822656 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 49957 (mod 262144): B = 29466226450 (mod 154618822656), clock 34, endpoint 221496059 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨29466226450, 154618822656⟩, 34, [], 34⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29466226450 154618822656 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 50333 (mod 262144): B = 29688000274 (mod 154618822656), clock 34, endpoint 2008468082 + 10460353203 z. -/
def route286 : Chain :=
  ⟨⟨29688000274, 154618822656⟩, 34, [], 34⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29688000274 154618822656 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 50597 (mod 262144): B = 29843713810 (mod 154618822656), clock 34, endpoint 673000832 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨29843713810, 154618822656⟩, 34, [], 34⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29843713810 154618822656 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 51030 (mod 262144): B = 30099107602 (mod 154618822656), clock 34, endpoint 678760175 + 3486784401 z. -/
def route288 : Chain :=
  ⟨⟨30099107602, 154618822656⟩, 34, [], 34⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30099107602 154618822656 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 51093 (mod 262144): B = 30136266514 (mod 154618822656), clock 34, endpoint 25170302 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨30136266514, 154618822656⟩, 34, [], 34⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30136266514 154618822656 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 51391 (mod 262144): B = 30312034066 (mod 154618822656), clock 34, endpoint 75951317 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨30312034066, 154618822656⟩, 34, [], 34⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30312034066 154618822656 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 51470 (mod 262144): B = 30358630162 (mod 154618822656), clock 34, endpoint 228204209 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨30358630162, 154618822656⟩, 34, [], 34⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30358630162 154618822656 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 51581 (mod 262144): B = 30424100626 (mod 154618822656), clock 34, endpoint 76232117 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨30424100626, 154618822656⟩, 34, [], 34⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30424100626 154618822656 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 51936 (mod 262144): B = 30633488146 (mod 154618822656), clock 34, endpoint 230270303 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨30633488146, 154618822656⟩, 34, [], 34⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30633488146 154618822656 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 52839 (mod 262144): B = 31166099218 (mod 154618822656), clock 34, endpoint 8676812 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨31166099218, 154618822656⟩, 34, [], 34⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31166099218 154618822656 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 53051 (mod 262144): B = 31291141906 (mod 154618822656), clock 34, endpoint 78404618 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨31291141906, 154618822656⟩, 34, [], 34⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31291141906 154618822656 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 53398 (mod 262144): B = 31495810834 (mod 154618822656), clock 34, endpoint 2130771017 + 10460353203 z. -/
def route296 : Chain :=
  ⟨⟨31495810834, 154618822656⟩, 34, [], 34⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31495810834 154618822656 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 53463 (mod 262144): B = 31534149394 (mod 154618822656), clock 34, endpoint 237040526 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨31534149394, 154618822656⟩, 34, [], 34⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31534149394 154618822656 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 53518 (mod 262144): B = 31566589714 (mod 154618822656), clock 34, endpoint 711853130 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨31566589714, 154618822656⟩, 34, [], 34⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31566589714 154618822656 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 53866 (mod 262144): B = 31771848466 (mod 154618822656), clock 34, endpoint 238827296 + 1162261467 z. -/
def route299 : Chain :=
  ⟨⟨31771848466, 154618822656⟩, 34, [], 34⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31771848466 154618822656 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 53936 (mod 262144): B = 31813136146 (mod 154618822656), clock 34, endpoint 79712552 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨31813136146, 154618822656⟩, 34, [], 34⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31813136146 154618822656 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 54184 (mod 262144): B = 31959412498 (mod 154618822656), clock 34, endpoint 720711614 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨31959412498, 154618822656⟩, 34, [], 34⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31959412498 154618822656 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 54374 (mod 262144): B = 32071479058 (mod 154618822656), clock 34, endpoint 80359868 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨32071479058, 154618822656⟩, 34, [], 34⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32071479058 154618822656 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 54431 (mod 262144): B = 32105099026 (mod 154618822656), clock 34, endpoint 80444108 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨32105099026, 154618822656⟩, 34, [], 34⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32105099026 154618822656 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 54516 (mod 262144): B = 32155234066 (mod 154618822656), clock 34, endpoint 725127554 + 3486784401 z. -/
def route304 : Chain :=
  ⟨⟨32155234066, 154618822656⟩, 34, [], 34⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32155234066 154618822656 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 54682 (mod 262144): B = 32253144850 (mod 154618822656), clock 34, endpoint 6546019718 + 31381059609 z. -/
def route305 : Chain :=
  ⟨⟨32253144850, 154618822656⟩, 34, [], 34⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32253144850 154618822656 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 54911 (mod 262144): B = 32388214546 (mod 154618822656), clock 34, endpoint 243460487 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨32388214546, 154618822656⟩, 34, [], 34⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32388214546 154618822656 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 54940 (mod 262144): B = 32405319442 (mod 154618822656), clock 34, endpoint 81196355 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨32405319442, 154618822656⟩, 34, [], 34⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32405319442 154618822656 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 55051 (mod 262144): B = 32470789906 (mod 154618822656), clock 34, endpoint 27120134 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨32470789906, 154618822656⟩, 34, [], 34⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32470789906 154618822656 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 55183 (mod 262144): B = 32548646674 (mod 154618822656), clock 34, endpoint 733999340 + 3486784401 z. -/
def route309 : Chain :=
  ⟨⟨32548646674, 154618822656⟩, 34, [], 34⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32548646674 154618822656 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 55368 (mod 262144): B = 32657764114 (mod 154618822656), clock 34, endpoint 81828893 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨32657764114, 154618822656⟩, 34, [], 34⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32657764114 154618822656 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 55431 (mod 262144): B = 32694923026 (mod 154618822656), clock 34, endpoint 27307334 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨32694923026, 154618822656⟩, 34, [], 34⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32694923026 154618822656 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 55725 (mod 262144): B = 32868331282 (mod 154618822656), clock 34, endpoint 82356500 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨32868331282, 154618822656⟩, 34, [], 34⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32868331282 154618822656 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 56101 (mod 262144): B = 33090105106 (mod 154618822656), clock 34, endpoint 746209685 + 3486784401 z. -/
def route313 : Chain :=
  ⟨⟨33090105106, 154618822656⟩, 34, [], 34⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33090105106 154618822656 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 56170 (mod 262144): B = 33130802962 (mod 154618822656), clock 34, endpoint 249042485 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨33130802962, 154618822656⟩, 34, [], 34⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33130802962 154618822656 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 56178 (mod 262144): B = 33135521554 (mod 154618822656), clock 34, endpoint 249077954 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨33135521554, 154618822656⟩, 34, [], 34⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33135521554 154618822656 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 56354 (mod 262144): B = 33239330578 (mod 154618822656), clock 34, endpoint 249858281 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨33239330578, 154618822656⟩, 34, [], 34⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33239330578 154618822656 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 56391 (mod 262144): B = 33261154066 (mod 154618822656), clock 34, endpoint 83340776 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨33261154066, 154618822656⟩, 34, [], 34⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33261154066 154618822656 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 56844 (mod 262144): B = 33528344338 (mod 154618822656), clock 34, endpoint 252030782 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨33528344338, 154618822656⟩, 34, [], 34⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33528344338 154618822656 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 56848 (mod 262144): B = 33530703634 (mod 154618822656), clock 34, endpoint 756145550 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨33530703634, 154618822656⟩, 34, [], 34⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33530703634 154618822656 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 56912 (mod 262144): B = 33568452370 (mod 154618822656), clock 34, endpoint 252332273 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨33568452370, 154618822656⟩, 34, [], 34⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33568452370 154618822656 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 56986 (mod 262144): B = 33612099346 (mod 154618822656), clock 34, endpoint 757981091 + 3486784401 z. -/
def route321 : Chain :=
  ⟨⟨33612099346, 154618822656⟩, 34, [], 34⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33612099346 154618822656 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 57020 (mod 262144): B = 33632153362 (mod 154618822656), clock 34, endpoint 252811109 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨33632153362, 154618822656⟩, 34, [], 34⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33632153362 154618822656 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 57150 (mod 262144): B = 33708830482 (mod 154618822656), clock 34, endpoint 253387487 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨33708830482, 154618822656⟩, 34, [], 34⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33708830482 154618822656 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 57207 (mod 262144): B = 33742450450 (mod 154618822656), clock 34, endpoint 253640207 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨33742450450, 154618822656⟩, 34, [], 34⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33742450450 154618822656 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 57520 (mod 262144): B = 33927065362 (mod 154618822656), clock 34, endpoint 28336439 + 129140163 z. -/
def route325 : Chain :=
  ⟨⟨33927065362, 154618822656⟩, 34, [], 34⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33927065362 154618822656 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 57797 (mod 262144): B = 34090446610 (mod 154618822656), clock 34, endpoint 2306304677 + 10460353203 z. -/
def route326 : Chain :=
  ⟨⟨34090446610, 154618822656⟩, 34, [], 34⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34090446610 154618822656 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 58080 (mod 262144): B = 34257366802 (mod 154618822656), clock 34, endpoint 772532417 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨34257366802, 154618822656⟩, 34, [], 34⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34257366802 154618822656 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 58371 (mod 262144): B = 34429005586 (mod 154618822656), clock 34, endpoint 28755668 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨34429005586, 154618822656⟩, 34, [], 34⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34429005586 154618822656 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 58658 (mod 262144): B = 34598285074 (mod 154618822656), clock 34, endpoint 260073470 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨34598285074, 154618822656⟩, 34, [], 34⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34598285074 154618822656 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 58855 (mod 262144): B = 34714480402 (mod 154618822656), clock 34, endpoint 86982302 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨34714480402, 154618822656⟩, 34, [], 34⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34714480402 154618822656 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 58879 (mod 262144): B = 34728636178 (mod 154618822656), clock 34, endpoint 87017771 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨34728636178, 154618822656⟩, 34, [], 34⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34728636178 154618822656 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 58891 (mod 262144): B = 34735714066 (mod 154618822656), clock 34, endpoint 261106517 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨34735714066, 154618822656⟩, 34, [], 34⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34735714066 154618822656 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 59326 (mod 262144): B = 34992287506 (mod 154618822656), clock 34, endpoint 87678389 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨34992287506, 154618822656⟩, 34, [], 34⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34992287506 154618822656 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 59607 (mod 262144): B = 35158028050 (mod 154618822656), clock 34, endpoint 792843086 + 3486784401 z. -/
def route334 : Chain :=
  ⟨⟨35158028050, 154618822656⟩, 34, [], 34⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35158028050 154618822656 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 59632 (mod 262144): B = 35172773650 (mod 154618822656), clock 34, endpoint 29376875 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨35172773650, 154618822656⟩, 34, [], 34⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35172773650 154618822656 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 59676 (mod 262144): B = 35198725906 (mod 154618822656), clock 34, endpoint 264586952 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨35198725906, 154618822656⟩, 34, [], 34⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35198725906 154618822656 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 59887 (mod 262144): B = 35323178770 (mod 154618822656), clock 34, endpoint 265522457 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨35323178770, 154618822656⟩, 34, [], 34⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35323178770 154618822656 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 59890 (mod 262144): B = 35324948242 (mod 154618822656), clock 34, endpoint 265535759 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨35324948242, 154618822656⟩, 34, [], 34⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35324948242 154618822656 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 60701 (mod 262144): B = 35803295506 (mod 154618822656), clock 34, endpoint 89710490 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨35803295506, 154618822656⟩, 34, [], 34⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35803295506 154618822656 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 60988 (mod 262144): B = 35972574994 (mod 154618822656), clock 34, endpoint 30044882 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨35972574994, 154618822656⟩, 34, [], 34⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35972574994 154618822656 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 61018 (mod 262144): B = 35990269714 (mod 154618822656), clock 34, endpoint 811610831 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨35990269714, 154618822656⟩, 34, [], 34⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35990269714 154618822656 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 61024 (mod 262144): B = 35993808658 (mod 154618822656), clock 34, endpoint 90187850 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨35993808658, 154618822656⟩, 34, [], 34⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35993808658 154618822656 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 61050 (mod 262144): B = 36009144082 (mod 154618822656), clock 34, endpoint 2436109391 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨36009144082, 154618822656⟩, 34, [], 34⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36009144082 154618822656 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 61424 (mod 262144): B = 36229738258 (mod 154618822656), clock 34, endpoint 90779006 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨36229738258, 154618822656⟩, 34, [], 34⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36229738258 154618822656 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 61583 (mod 262144): B = 36323520274 (mod 154618822656), clock 34, endpoint 819125912 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨36323520274, 154618822656⟩, 34, [], 34⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36323520274 154618822656 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 61895 (mod 262144): B = 36507545362 (mod 154618822656), clock 34, endpoint 91475093 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨36507545362, 154618822656⟩, 34, [], 34⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36507545362 154618822656 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 62134 (mod 262144): B = 36648513298 (mod 154618822656), clock 34, endpoint 275484926 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨36648513298, 154618822656⟩, 34, [], 34⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36648513298 154618822656 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 62152 (mod 262144): B = 36659130130 (mod 154618822656), clock 34, endpoint 826694201 + 3486784401 z. -/
def route348 : Chain :=
  ⟨⟨36659130130, 154618822656⟩, 34, [], 34⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36659130130 154618822656 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 62172 (mod 262144): B = 36670926610 (mod 154618822656), clock 34, endpoint 275653406 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨36670926610, 154618822656⟩, 34, [], 34⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36670926610 154618822656 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 62190 (mod 262144): B = 36681543442 (mod 154618822656), clock 34, endpoint 91911071 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨36681543442, 154618822656⟩, 34, [], 34⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36681543442 154618822656 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 62234 (mod 262144): B = 36707495698 (mod 154618822656), clock 34, endpoint 2483354639 + 10460353203 z. -/
def route351 : Chain :=
  ⟨⟨36707495698, 154618822656⟩, 34, [], 34⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36707495698 154618822656 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 62410 (mod 262144): B = 36811304722 (mod 154618822656), clock 34, endpoint 2490377582 + 10460353203 z. -/
def route352 : Chain :=
  ⟨⟨36811304722, 154618822656⟩, 34, [], 34⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36811304722 154618822656 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 62616 (mod 262144): B = 36932808466 (mod 154618822656), clock 34, endpoint 277621958 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨36932808466, 154618822656⟩, 34, [], 34⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36932808466 154618822656 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 62635 (mod 262144): B = 36944015122 (mod 154618822656), clock 34, endpoint 277706198 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨36944015122, 154618822656⟩, 34, [], 34⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36944015122 154618822656 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 62832 (mod 262144): B = 37060210450 (mod 154618822656), clock 34, endpoint 92859878 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨37060210450, 154618822656⟩, 34, [], 34⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37060210450 154618822656 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 63056 (mod 262144): B = 37192331026 (mod 154618822656), clock 34, endpoint 838718327 + 3486784401 z. -/
def route356 : Chain :=
  ⟨⟨37192331026, 154618822656⟩, 34, [], 34⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37192331026 154618822656 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 63346 (mod 262144): B = 37363379986 (mod 154618822656), clock 34, endpoint 93619514 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨37363379986, 154618822656⟩, 34, [], 34⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37363379986 154618822656 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 63717 (mod 262144): B = 37582204690 (mod 154618822656), clock 34, endpoint 94167812 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨37582204690, 154618822656⟩, 34, [], 34⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37582204690 154618822656 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 63960 (mod 262144): B = 37725531922 (mod 154618822656), clock 34, endpoint 7656682079 + 31381059609 z. -/
def route359 : Chain :=
  ⟨⟨37725531922, 154618822656⟩, 34, [], 34⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37725531922 154618822656 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 64308 (mod 262144): B = 37930790674 (mod 154618822656), clock 34, endpoint 285123737 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨37930790674, 154618822656⟩, 34, [], 34⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37930790674 154618822656 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 64376 (mod 262144): B = 37970898706 (mod 154618822656), clock 34, endpoint 285425228 + 1162261467 z. -/
def route361 : Chain :=
  ⟨⟨37970898706, 154618822656⟩, 34, [], 34⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37970898706 154618822656 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 64468 (mod 262144): B = 38025162514 (mod 154618822656), clock 34, endpoint 857499374 + 3486784401 z. -/
def route362 : Chain :=
  ⟨⟨38025162514, 154618822656⟩, 34, [], 34⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38025162514 154618822656 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 64471 (mod 262144): B = 38026931986 (mod 154618822656), clock 34, endpoint 285846428 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨38026931986, 154618822656⟩, 34, [], 34⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38026931986 154618822656 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 64735 (mod 262144): B = 38182645522 (mod 154618822656), clock 34, endpoint 95672306 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨38182645522, 154618822656⟩, 34, [], 34⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38182645522 154618822656 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 64898 (mod 262144): B = 38278786834 (mod 154618822656), clock 34, endpoint 2589656447 + 10460353203 z. -/
def route365 : Chain :=
  ⟨⟨38278786834, 154618822656⟩, 34, [], 34⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38278786834 154618822656 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 65168 (mod 262144): B = 38438039314 (mod 154618822656), clock 34, endpoint 96312233 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨38438039314, 154618822656⟩, 34, [], 34⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38438039314 154618822656 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 65810 (mod 262144): B = 38816706322 (mod 154618822656), clock 34, endpoint 97261040 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨38816706322, 154618822656⟩, 34, [], 34⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38816706322 154618822656 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 65965 (mod 262144): B = 38908129042 (mod 154618822656), clock 34, endpoint 292470338 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨38908129042, 154618822656⟩, 34, [], 34⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38908129042 154618822656 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 66845 (mod 262144): B = 39427174162 (mod 154618822656), clock 34, endpoint 296371973 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨39427174162, 154618822656⟩, 34, [], 34⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39427174162 154618822656 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 67210 (mod 262144): B = 39642459922 (mod 154618822656), clock 34, endpoint 2681912369 + 10460353203 z. -/
def route370 : Chain :=
  ⟨⟨39642459922, 154618822656⟩, 34, [], 34⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39642459922 154618822656 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 68165 (mod 262144): B = 40205741842 (mod 154618822656), clock 34, endpoint 100741475 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨40205741842, 154618822656⟩, 34, [], 34⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40205741842 154618822656 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 68334 (mod 262144): B = 40305422098 (mod 154618822656), clock 34, endpoint 302973716 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨40305422098, 154618822656⟩, 34, [], 34⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40305422098 154618822656 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 68341 (mod 262144): B = 40309550866 (mod 154618822656), clock 34, endpoint 101001584 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨40309550866, 154618822656⟩, 34, [], 34⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40309550866 154618822656 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 68618 (mod 262144): B = 40472932114 (mod 154618822656), clock 34, endpoint 304232879 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨40472932114, 154618822656⟩, 34, [], 34⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40472932114 154618822656 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 68629 (mod 262144): B = 40479420178 (mod 154618822656), clock 34, endpoint 304281650 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨40479420178, 154618822656⟩, 34, [], 34⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40479420178 154618822656 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 69119 (mod 262144): B = 40768433938 (mod 154618822656), clock 34, endpoint 306454151 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨40768433938, 154618822656⟩, 34, [], 34⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40768433938 154618822656 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 69204 (mod 262144): B = 40818568978 (mod 154618822656), clock 34, endpoint 920493038 + 3486784401 z. -/
def route377 : Chain :=
  ⟨⟨40818568978, 154618822656⟩, 34, [], 34⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40818568978 154618822656 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 69359 (mod 262144): B = 40909991698 (mod 154618822656), clock 34, endpoint 102506078 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨40909991698, 154618822656⟩, 34, [], 34⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40909991698 154618822656 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 69527 (mod 262144): B = 41009082130 (mod 154618822656), clock 34, endpoint 34251455 + 129140163 z. -/
def route379 : Chain :=
  ⟨⟨41009082130, 154618822656⟩, 34, [], 34⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41009082130 154618822656 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 69698 (mod 262144): B = 41109942034 (mod 154618822656), clock 34, endpoint 2781191234 + 10460353203 z. -/
def route380 : Chain :=
  ⟨⟨41109942034, 154618822656⟩, 34, [], 34⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41109942034 154618822656 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 69774 (mod 262144): B = 41154768658 (mod 154618822656), clock 34, endpoint 309358208 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨41154768658, 154618822656⟩, 34, [], 34⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41154768658 154618822656 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 69861 (mod 262144): B = 41206083346 (mod 154618822656), clock 34, endpoint 309743939 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨41206083346, 154618822656⟩, 34, [], 34⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41206083346 154618822656 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 69992 (mod 262144): B = 41283350290 (mod 154618822656), clock 34, endpoint 930974249 + 3486784401 z. -/
def route383 : Chain :=
  ⟨⟨41283350290, 154618822656⟩, 34, [], 34⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41283350290 154618822656 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 70520 (mod 262144): B = 41594777362 (mod 154618822656), clock 34, endpoint 937997192 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨41594777362, 154618822656⟩, 34, [], 34⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41594777362 154618822656 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 70917 (mod 262144): B = 41828937490 (mod 154618822656), clock 34, endpoint 314425901 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨41828937490, 154618822656⟩, 34, [], 34⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41828937490 154618822656 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 71106 (mod 262144): B = 41940414226 (mod 154618822656), clock 34, endpoint 315263864 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨41940414226, 154618822656⟩, 34, [], 34⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41940414226 154618822656 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 71282 (mod 262144): B = 42044223250 (mod 154618822656), clock 34, endpoint 316044191 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨42044223250, 154618822656⟩, 34, [], 34⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42044223250 154618822656 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 71312 (mod 262144): B = 42061917970 (mod 154618822656), clock 34, endpoint 316177202 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨42061917970, 154618822656⟩, 34, [], 34⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42061917970 154618822656 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 71636 (mod 262144): B = 42253020946 (mod 154618822656), clock 34, endpoint 952841135 + 3486784401 z. -/
def route389 : Chain :=
  ⟨⟨42253020946, 154618822656⟩, 34, [], 34⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42253020946 154618822656 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 71804 (mod 262144): B = 42352111378 (mod 154618822656), clock 34, endpoint 106119524 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨42352111378, 154618822656⟩, 34, [], 34⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42352111378 154618822656 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 71902 (mod 262144): B = 42409914130 (mod 154618822656), clock 34, endpoint 318793070 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨42409914130, 154618822656⟩, 34, [], 34⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42409914130 154618822656 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 71943 (mod 262144): B = 42434096914 (mod 154618822656), clock 34, endpoint 35441651 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨42434096914, 154618822656⟩, 34, [], 34⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42434096914 154618822656 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 71996 (mod 262144): B = 42465357586 (mod 154618822656), clock 34, endpoint 35467760 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨42465357586, 154618822656⟩, 34, [], 34⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42465357586 154618822656 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 72078 (mod 262144): B = 42513723154 (mod 154618822656), clock 34, endpoint 319573397 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨42513723154, 154618822656⟩, 34, [], 34⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42513723154 154618822656 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 72349 (mod 262144): B = 42673565458 (mod 154618822656), clock 34, endpoint 320774924 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨42673565458, 154618822656⟩, 34, [], 34⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42673565458 154618822656 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 72570 (mod 262144): B = 42803916562 (mod 154618822656), clock 34, endpoint 965264294 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨42803916562, 154618822656⟩, 34, [], 34⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42803916562 154618822656 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 73437 (mod 262144): B = 43315293970 (mod 154618822656), clock 34, endpoint 325598762 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨43315293970, 154618822656⟩, 34, [], 34⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43315293970 154618822656 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 73586 (mod 262144): B = 43403177746 (mod 154618822656), clock 34, endpoint 326259380 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨43403177746, 154618822656⟩, 34, [], 34⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43403177746 154618822656 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 73807 (mod 262144): B = 43533528850 (mod 154618822656), clock 34, endpoint 109079741 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨43533528850, 154618822656⟩, 34, [], 34⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43533528850 154618822656 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 73949 (mod 262144): B = 43617283858 (mod 154618822656), clock 34, endpoint 983606411 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨43617283858, 154618822656⟩, 34, [], 34⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43617283858 154618822656 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 73962 (mod 262144): B = 43624951570 (mod 154618822656), clock 34, endpoint 2951337971 + 10460353203 z. -/
def route401 : Chain :=
  ⟨⟨43624951570, 154618822656⟩, 34, [], 34⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43624951570 154618822656 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 74170 (mod 262144): B = 43747634962 (mod 154618822656), clock 34, endpoint 986545937 + 3486784401 z. -/
def route402 : Chain :=
  ⟨⟨43747634962, 154618822656⟩, 34, [], 34⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43747634962 154618822656 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 74309 (mod 262144): B = 43829620498 (mod 154618822656), clock 34, endpoint 329464928 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨43829620498, 154618822656⟩, 34, [], 34⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43829620498 154618822656 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 74316 (mod 262144): B = 43833749266 (mod 154618822656), clock 34, endpoint 109831988 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨43833749266, 154618822656⟩, 34, [], 34⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43833749266 154618822656 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 74328 (mod 262144): B = 43840827154 (mod 154618822656), clock 34, endpoint 329549168 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨43840827154, 154618822656⟩, 34, [], 34⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43840827154 154618822656 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 74574 (mod 262144): B = 43985923858 (mod 154618822656), clock 34, endpoint 330639851 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨43985923858, 154618822656⟩, 34, [], 34⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43985923858 154618822656 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 74704 (mod 262144): B = 44062600978 (mod 154618822656), clock 34, endpoint 2980946063 + 10460353203 z. -/
def route407 : Chain :=
  ⟨⟨44062600978, 154618822656⟩, 34, [], 34⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44062600978 154618822656 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 74763 (mod 262144): B = 44097400594 (mod 154618822656), clock 34, endpoint 110492606 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨44097400594, 154618822656⟩, 34, [], 34⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44097400594 154618822656 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 74815 (mod 262144): B = 44128071442 (mod 154618822656), clock 34, endpoint 331708367 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨44128071442, 154618822656⟩, 34, [], 34⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44128071442 154618822656 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 74844 (mod 262144): B = 44145176338 (mod 154618822656), clock 34, endpoint 110612315 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨44145176338, 154618822656⟩, 34, [], 34⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44145176338 154618822656 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 74968 (mod 262144): B = 44218314514 (mod 154618822656), clock 34, endpoint 997160159 + 3486784401 z. -/
def route411 : Chain :=
  ⟨⟨44218314514, 154618822656⟩, 34, [], 34⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44218314514 154618822656 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 75018 (mod 262144): B = 44247805714 (mod 154618822656), clock 34, endpoint 332608403 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨44247805714, 154618822656⟩, 34, [], 34⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44247805714 154618822656 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 75435 (mod 262144): B = 44493762322 (mod 154618822656), clock 34, endpoint 334457246 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨44493762322, 154618822656⟩, 34, [], 34⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44493762322 154618822656 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 75464 (mod 262144): B = 44510867218 (mod 154618822656), clock 34, endpoint 37176203 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨44510867218, 154618822656⟩, 34, [], 34⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44510867218 154618822656 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 75952 (mod 262144): B = 44798701330 (mod 154618822656), clock 34, endpoint 112249820 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨44798701330, 154618822656⟩, 34, [], 34⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44798701330 154618822656 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 76450 (mod 262144): B = 45092433682 (mod 154618822656), clock 34, endpoint 3050616836 + 10460353203 z. -/
def route416 : Chain :=
  ⟨⟨45092433682, 154618822656⟩, 34, [], 34⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45092433682 154618822656 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 76823 (mod 262144): B = 45312438034 (mod 154618822656), clock 34, endpoint 113537063 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨45312438034, 154618822656⟩, 34, [], 34⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45312438034 154618822656 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 76877 (mod 262144): B = 45344288530 (mod 154618822656), clock 34, endpoint 37872290 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨45344288530, 154618822656⟩, 34, [], 34⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45344288530 154618822656 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 77066 (mod 262144): B = 45455765266 (mod 154618822656), clock 34, endpoint 1025065712 + 3486784401 z. -/
def route419 : Chain :=
  ⟨⟨45455765266, 154618822656⟩, 34, [], 34⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45455765266 154618822656 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 77398 (mod 262144): B = 45651586834 (mod 154618822656), clock 34, endpoint 1029481652 + 3486784401 z. -/
def route420 : Chain :=
  ⟨⟨45651586834, 154618822656⟩, 34, [], 34⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45651586834 154618822656 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 77506 (mod 262144): B = 45715287826 (mod 154618822656), clock 34, endpoint 343639388 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨45715287826, 154618822656⟩, 34, [], 34⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45715287826 154618822656 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 78117 (mod 262144): B = 46075670290 (mod 154618822656), clock 34, endpoint 115449455 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨46075670290, 154618822656⟩, 34, [], 34⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46075670290 154618822656 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 78230 (mod 262144): B = 46142320402 (mod 154618822656), clock 34, endpoint 9364932956 + 31381059609 z. -/
def route423 : Chain :=
  ⟨⟨46142320402, 154618822656⟩, 34, [], 34⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46142320402 154618822656 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 78314 (mod 262144): B = 46191865618 (mod 154618822656), clock 34, endpoint 1041665393 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨46191865618, 154618822656⟩, 34, [], 34⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46191865618 154618822656 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 78381 (mod 262144): B = 46231383826 (mod 154618822656), clock 34, endpoint 347518856 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨46231383826, 154618822656⟩, 34, [], 34⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46231383826 154618822656 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 78493 (mod 262144): B = 46297444114 (mod 154618822656), clock 34, endpoint 1044046280 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨46297444114, 154618822656⟩, 34, [], 34⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46297444114 154618822656 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 78581 (mod 262144): B = 46349348626 (mod 154618822656), clock 34, endpoint 348405590 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨46349348626, 154618822656⟩, 34, [], 34⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46349348626 154618822656 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 78783 (mod 262144): B = 46468493074 (mod 154618822656), clock 34, endpoint 116433731 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨46468493074, 154618822656⟩, 34, [], 34⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46468493074 154618822656 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 79060 (mod 262144): B = 46631874322 (mod 154618822656), clock 34, endpoint 350529320 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨46631874322, 154618822656⟩, 34, [], 34⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46631874322 154618822656 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 79146 (mod 262144): B = 46682599186 (mod 154618822656), clock 34, endpoint 1052731847 + 3486784401 z. -/
def route430 : Chain :=
  ⟨⟨46682599186, 154618822656⟩, 34, [], 34⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46682599186 154618822656 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 79287 (mod 262144): B = 46765764370 (mod 154618822656), clock 34, endpoint 117178589 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨46765764370, 154618822656⟩, 34, [], 34⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46765764370 154618822656 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 79292 (mod 262144): B = 46768713490 (mod 154618822656), clock 34, endpoint 117185978 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨46768713490, 154618822656⟩, 34, [], 34⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46768713490 154618822656 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 79554 (mod 262144): B = 46923247378 (mod 154618822656), clock 34, endpoint 1058158667 + 3486784401 z. -/
def route433 : Chain :=
  ⟨⟨46923247378, 154618822656⟩, 34, [], 34⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46923247378 154618822656 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 79813 (mod 262144): B = 47076011794 (mod 154618822656), clock 34, endpoint 353867879 + 1162261467 z. -/
def route434 : Chain :=
  ⟨⟨47076011794, 154618822656⟩, 34, [], 34⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47076011794 154618822656 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 79886 (mod 262144): B = 47119068946 (mod 154618822656), clock 34, endpoint 1062574607 + 3486784401 z. -/
def route435 : Chain :=
  ⟨⟨47119068946, 154618822656⟩, 34, [], 34⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47119068946 154618822656 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 80096 (mod 262144): B = 47242931986 (mod 154618822656), clock 34, endpoint 118374203 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨47242931986, 154618822656⟩, 34, [], 34⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47242931986 154618822656 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 80189 (mod 262144): B = 47297785618 (mod 154618822656), clock 34, endpoint 3199814462 + 10460353203 z. -/
def route437 : Chain :=
  ⟨⟨47297785618, 154618822656⟩, 34, [], 34⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47297785618 154618822656 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 80472 (mod 262144): B = 47464705810 (mod 154618822656), clock 34, endpoint 1070369012 + 3486784401 z. -/
def route438 : Chain :=
  ⟨⟨47464705810, 154618822656⟩, 34, [], 34⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47464705810 154618822656 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 80802 (mod 262144): B = 47659347730 (mod 154618822656), clock 34, endpoint 1074758348 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨47659347730, 154618822656⟩, 34, [], 34⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47659347730 154618822656 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 81247 (mod 262144): B = 47921819410 (mod 154618822656), clock 34, endpoint 120075257 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨47921819410, 154618822656⟩, 34, [], 34⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47921819410 154618822656 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 81391 (mod 262144): B = 48006754066 (mod 154618822656), clock 34, endpoint 360864218 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨48006754066, 154618822656⟩, 34, [], 34⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48006754066 154618822656 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 81526 (mod 262144): B = 48086380306 (mod 154618822656), clock 34, endpoint 1084388291 + 3486784401 z. -/
def route442 : Chain :=
  ⟨⟨48086380306, 154618822656⟩, 34, [], 34⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48086380306 154618822656 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 81634 (mod 262144): B = 48150081298 (mod 154618822656), clock 34, endpoint 1085824802 + 3486784401 z. -/
def route443 : Chain :=
  ⟨⟨48150081298, 154618822656⟩, 34, [], 34⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48150081298 154618822656 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 81742 (mod 262144): B = 48213782290 (mod 154618822656), clock 34, endpoint 120806813 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨48213782290, 154618822656⟩, 34, [], 34⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48213782290 154618822656 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 81813 (mod 262144): B = 48255659794 (mod 154618822656), clock 34, endpoint 120911744 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨48255659794, 154618822656⟩, 34, [], 34⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48255659794 154618822656 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 82030 (mod 262144): B = 48383651602 (mod 154618822656), clock 34, endpoint 363697337 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨48383651602, 154618822656⟩, 34, [], 34⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48383651602 154618822656 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 82134 (mod 262144): B = 48444993298 (mod 154618822656), clock 34, endpoint 1092475316 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨48444993298, 154618822656⟩, 34, [], 34⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48444993298 154618822656 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 82168 (mod 262144): B = 48465047314 (mod 154618822656), clock 34, endpoint 3278782658 + 10460353203 z. -/
def route448 : Chain :=
  ⟨⟨48465047314, 154618822656⟩, 34, [], 34⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48465047314 154618822656 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 82522 (mod 262144): B = 48673845010 (mod 154618822656), clock 34, endpoint 1097636114 + 3486784401 z. -/
def route449 : Chain :=
  ⟨⟨48673845010, 154618822656⟩, 34, [], 34⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48673845010 154618822656 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 82717 (mod 262144): B = 48788860690 (mod 154618822656), clock 34, endpoint 122247758 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨48788860690, 154618822656⟩, 34, [], 34⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48788860690 154618822656 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 82787 (mod 262144): B = 48830148370 (mod 154618822656), clock 34, endpoint 122351210 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨48830148370, 154618822656⟩, 34, [], 34⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48830148370 154618822656 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 83250 (mod 262144): B = 49103236882 (mod 154618822656), clock 34, endpoint 123035474 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨49103236882, 154618822656⟩, 34, [], 34⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49103236882 154618822656 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 83357 (mod 262144): B = 49166348050 (mod 154618822656), clock 34, endpoint 369580826 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨49166348050, 154618822656⟩, 34, [], 34⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49166348050 154618822656 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 83557 (mod 262144): B = 49284312850 (mod 154618822656), clock 34, endpoint 370467560 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨49284312850, 154618822656⟩, 34, [], 34⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49284312850 154618822656 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 83621 (mod 262144): B = 49322061586 (mod 154618822656), clock 34, endpoint 123583772 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨49322061586, 154618822656⟩, 34, [], 34⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49322061586 154618822656 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 84047 (mod 262144): B = 49573326610 (mod 154618822656), clock 34, endpoint 372640061 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨49573326610, 154618822656⟩, 34, [], 34⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49573326610 154618822656 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 84076 (mod 262144): B = 49590431506 (mod 154618822656), clock 34, endpoint 1118305910 + 3486784401 z. -/
def route457 : Chain :=
  ⟨⟨49590431506, 154618822656⟩, 34, [], 34⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49590431506 154618822656 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 84261 (mod 262144): B = 49699548946 (mod 154618822656), clock 34, endpoint 373588868 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨49699548946, 154618822656⟩, 34, [], 34⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49699548946 154618822656 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 84287 (mod 262144): B = 49714884370 (mod 154618822656), clock 34, endpoint 124568048 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨49714884370, 154618822656⟩, 34, [], 34⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49714884370 154618822656 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 84298 (mod 262144): B = 49721372434 (mod 154618822656), clock 34, endpoint 1121258738 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨49721372434, 154618822656⟩, 34, [], 34⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49721372434 154618822656 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 84455 (mod 262144): B = 49813974802 (mod 154618822656), clock 34, endpoint 41605445 + 129140163 z. -/
def route461 : Chain :=
  ⟨⟨49813974802, 154618822656⟩, 34, [], 34⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49813974802 154618822656 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 84526 (mod 262144): B = 49855852306 (mod 154618822656), clock 34, endpoint 374763791 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨49855852306, 154618822656⟩, 34, [], 34⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49855852306 154618822656 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 84530 (mod 262144): B = 49858211602 (mod 154618822656), clock 34, endpoint 1124344577 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨49858211602, 154618822656⟩, 34, [], 34⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49858211602 154618822656 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 84566 (mod 262144): B = 49879445266 (mod 154618822656), clock 34, endpoint 1124823413 + 3486784401 z. -/
def route464 : Chain :=
  ⟨⟨49879445266, 154618822656⟩, 34, [], 34⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49879445266 154618822656 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 84599 (mod 262144): B = 49898909458 (mod 154618822656), clock 34, endpoint 30382083389 + 94143178827 z. -/
def route465 : Chain :=
  ⟨⟨49898909458, 154618822656⟩, 34, [], 34⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49898909458 154618822656 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 84622 (mod 262144): B = 49912475410 (mod 154618822656), clock 34, endpoint 1125568271 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨49912475410, 154618822656⟩, 34, [], 34⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49912475410 154618822656 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 84789 (mod 262144): B = 50010976018 (mod 154618822656), clock 34, endpoint 375929849 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨50010976018, 154618822656⟩, 34, [], 34⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50010976018 154618822656 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 84796 (mod 262144): B = 50015104786 (mod 154618822656), clock 34, endpoint 125320295 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨50015104786, 154618822656⟩, 34, [], 34⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50015104786 154618822656 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 85072 (mod 262144): B = 50177896210 (mod 154618822656), clock 34, endpoint 125728193 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨50177896210, 154618822656⟩, 34, [], 34⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50177896210 154618822656 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 85391 (mod 262144): B = 50366050066 (mod 154618822656), clock 34, endpoint 1135796762 + 3486784401 z. -/
def route470 : Chain :=
  ⟨⟨50366050066, 154618822656⟩, 34, [], 34⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50366050066 154618822656 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 85397 (mod 262144): B = 50369589010 (mod 154618822656), clock 34, endpoint 42069503 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨50369589010, 154618822656⟩, 34, [], 34⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50369589010 154618822656 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 85460 (mod 262144): B = 50406747922 (mod 154618822656), clock 34, endpoint 378904844 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨50406747922, 154618822656⟩, 34, [], 34⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50406747922 154618822656 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 85621 (mod 262144): B = 50501709586 (mod 154618822656), clock 34, endpoint 1138855997 + 3486784401 z. -/
def route473 : Chain :=
  ⟨⟨50501709586, 154618822656⟩, 34, [], 34⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50501709586 154618822656 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 85771 (mod 262144): B = 50590183186 (mod 154618822656), clock 34, endpoint 126761240 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨50590183186, 154618822656⟩, 34, [], 34⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50590183186 154618822656 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 85957 (mod 262144): B = 50699890450 (mod 154618822656), clock 34, endpoint 1143325145 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨50699890450, 154618822656⟩, 34, [], 34⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50699890450 154618822656 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 86034 (mod 262144): B = 50745306898 (mod 154618822656), clock 34, endpoint 381449774 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨50745306898, 154618822656⟩, 34, [], 34⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50745306898 154618822656 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 86388 (mod 262144): B = 50954104594 (mod 154618822656), clock 34, endpoint 1149057884 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨50954104594, 154618822656⟩, 34, [], 34⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50954104594 154618822656 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 86718 (mod 262144): B = 51148746514 (mod 154618822656), clock 34, endpoint 128160803 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨51148746514, 154618822656⟩, 34, [], 34⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51148746514 154618822656 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 86724 (mod 262144): B = 51152285458 (mod 154618822656), clock 34, endpoint 1153527029 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨51152285458, 154618822656⟩, 34, [], 34⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51152285458 154618822656 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 86751 (mod 262144): B = 51168210706 (mod 154618822656), clock 34, endpoint 128209574 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨51168210706, 154618822656⟩, 34, [], 34⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51168210706 154618822656 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 86786 (mod 262144): B = 51188854546 (mod 154618822656), clock 34, endpoint 1154351693 + 3486784401 z. -/
def route481 : Chain :=
  ⟨⟨51188854546, 154618822656⟩, 34, [], 34⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51188854546 154618822656 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 86934 (mod 262144): B = 51276148498 (mod 154618822656), clock 34, endpoint 1156320245 + 3486784401 z. -/
def route482 : Chain :=
  ⟨⟨51276148498, 154618822656⟩, 34, [], 34⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51276148498 154618822656 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 86943 (mod 262144): B = 51281456914 (mod 154618822656), clock 34, endpoint 42831110 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨51281456914, 154618822656⟩, 34, [], 34⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51281456914 154618822656 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 87018 (mod 262144): B = 51325693714 (mod 154618822656), clock 34, endpoint 1157437532 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨51325693714, 154618822656⟩, 34, [], 34⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51325693714 154618822656 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 87054 (mod 262144): B = 51346927378 (mod 154618822656), clock 34, endpoint 1157916368 + 3486784401 z. -/
def route485 : Chain :=
  ⟨⟨51346927378, 154618822656⟩, 34, [], 34⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51346927378 154618822656 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 87127 (mod 262144): B = 51389984530 (mod 154618822656), clock 34, endpoint 128765261 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨51389984530, 154618822656⟩, 34, [], 34⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51389984530 154618822656 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 88088 (mod 262144): B = 51956805394 (mod 154618822656), clock 34, endpoint 130185515 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨51956805394, 154618822656⟩, 34, [], 34⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51956805394 154618822656 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 88090 (mod 262144): B = 51957985042 (mod 154618822656), clock 34, endpoint 1171696232 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨51957985042, 154618822656⟩, 34, [], 34⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51957985042 154618822656 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 88711 (mod 262144): B = 52324265746 (mod 154618822656), clock 34, endpoint 131106242 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨52324265746, 154618822656⟩, 34, [], 34⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52324265746 154618822656 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 88735 (mod 262144): B = 52338421522 (mod 154618822656), clock 34, endpoint 131141711 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨52338421522, 154618822656⟩, 34, [], 34⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52338421522 154618822656 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 88878 (mod 262144): B = 52422766354 (mod 154618822656), clock 34, endpoint 1182177443 + 3486784401 z. -/
def route491 : Chain :=
  ⟨⟨52422766354, 154618822656⟩, 34, [], 34⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52422766354 154618822656 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 88932 (mod 262144): B = 52454616850 (mod 154618822656), clock 34, endpoint 1182895697 + 3486784401 z. -/
def route492 : Chain :=
  ⟨⟨52454616850, 154618822656⟩, 34, [], 34⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52454616850 154618822656 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 89012 (mod 262144): B = 52501802770 (mod 154618822656), clock 34, endpoint 394653260 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨52501802770, 154618822656⟩, 34, [], 34⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52501802770 154618822656 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 89030 (mod 262144): B = 52512419602 (mod 154618822656), clock 34, endpoint 131577689 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨52512419602, 154618822656⟩, 34, [], 34⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52512419602 154618822656 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 89066 (mod 262144): B = 52533653266 (mod 154618822656), clock 34, endpoint 3554034104 + 10460353203 z. -/
def route495 : Chain :=
  ⟨⟨52533653266, 154618822656⟩, 34, [], 34⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52533653266 154618822656 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 89244 (mod 262144): B = 52638641938 (mod 154618822656), clock 34, endpoint 131893958 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨52638641938, 154618822656⟩, 34, [], 34⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52638641938 154618822656 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 89355 (mod 262144): B = 52704112402 (mod 154618822656), clock 34, endpoint 44019335 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨52704112402, 154618822656⟩, 34, [], 34⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52704112402 154618822656 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 89387 (mod 262144): B = 52722986770 (mod 154618822656), clock 34, endpoint 1188947666 + 3486784401 z. -/
def route498 : Chain :=
  ⟨⟨52722986770, 154618822656⟩, 34, [], 34⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52722986770 154618822656 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 89506 (mod 262144): B = 52793175826 (mod 154618822656), clock 34, endpoint 1190530487 + 3486784401 z. -/
def route499 : Chain :=
  ⟨⟨52793175826, 154618822656⟩, 34, [], 34⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52793175826 154618822656 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 89770 (mod 262144): B = 52948889362 (mod 154618822656), clock 34, endpoint 398013986 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨52948889362, 154618822656⟩, 34, [], 34⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52948889362 154618822656 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 89940 (mod 262144): B = 53049159442 (mod 154618822656), clock 34, endpoint 1196303132 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨53049159442, 154618822656⟩, 34, [], 34⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53049159442 154618822656 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 90084 (mod 262144): B = 53134094098 (mod 154618822656), clock 34, endpoint 3594655442 + 10460353203 z. -/
def route502 : Chain :=
  ⟨⟨53134094098, 154618822656⟩, 34, [], 34⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53134094098 154618822656 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 90181 (mod 262144): B = 53191307026 (mod 154618822656), clock 34, endpoint 133278743 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨53191307026, 154618822656⟩, 34, [], 34⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53191307026 154618822656 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 90336 (mod 262144): B = 53282729746 (mod 154618822656), clock 34, endpoint 400523447 + 1162261467 z. -/
def route504 : Chain :=
  ⟨⟨53282729746, 154618822656⟩, 34, [], 34⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53282729746 154618822656 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 90586 (mod 262144): B = 53430185746 (mod 154618822656), clock 34, endpoint 3614686784 + 10460353203 z. -/
def route505 : Chain :=
  ⟨⟨53430185746, 154618822656⟩, 34, [], 34⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53430185746 154618822656 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 90821 (mod 262144): B = 53568794386 (mod 154618822656), clock 34, endpoint 402673781 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨53568794386, 154618822656⟩, 34, [], 34⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53568794386 154618822656 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 90933 (mod 262144): B = 53634854674 (mod 154618822656), clock 34, endpoint 1209511055 + 3486784401 z. -/
def route507 : Chain :=
  ⟨⟨53634854674, 154618822656⟩, 34, [], 34⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53634854674 154618822656 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 91028 (mod 262144): B = 53690887954 (mod 154618822656), clock 34, endpoint 134530517 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨53690887954, 154618822656⟩, 34, [], 34⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53690887954 154618822656 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 91216 (mod 262144): B = 53801774866 (mod 154618822656), clock 34, endpoint 404425082 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨53801774866, 154618822656⟩, 34, [], 34⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53801774866 154618822656 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 91467 (mod 262144): B = 53949820690 (mod 154618822656), clock 34, endpoint 45059771 + 129140163 z. -/
def route510 : Chain :=
  ⟨⟨53949820690, 154618822656⟩, 34, [], 34⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53949820690 154618822656 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 91518 (mod 262144): B = 53979901714 (mod 154618822656), clock 34, endpoint 135254684 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨53979901714, 154618822656⟩, 34, [], 34⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53979901714 154618822656 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 91554 (mod 262144): B = 54001135378 (mod 154618822656), clock 34, endpoint 3653312969 + 10460353203 z. -/
def route512 : Chain :=
  ⟨⟨54001135378, 154618822656⟩, 34, [], 34⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54001135378 154618822656 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 91694 (mod 262144): B = 54083710738 (mod 154618822656), clock 34, endpoint 135514793 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨54083710738, 154618822656⟩, 34, [], 34⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54083710738 154618822656 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 91708 (mod 262144): B = 54091968274 (mod 154618822656), clock 34, endpoint 135535484 + 387420489 z. -/
def route514 : Chain :=
  ⟨⟨54091968274, 154618822656⟩, 34, [], 34⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54091968274 154618822656 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 91818 (mod 262144): B = 54156848914 (mod 154618822656), clock 34, endpoint 1221282461 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨54156848914, 154618822656⟩, 34, [], 34⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54156848914 154618822656 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 91837 (mod 262144): B = 54168055570 (mod 154618822656), clock 34, endpoint 10993816631 + 31381059609 z. -/
def route516 : Chain :=
  ⟨⟨54168055570, 154618822656⟩, 34, [], 34⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54168055570 154618822656 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 91982 (mod 262144): B = 54253580050 (mod 154618822656), clock 34, endpoint 407821277 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨54253580050, 154618822656⟩, 34, [], 34⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54253580050 154618822656 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 91990 (mod 262144): B = 54258298642 (mod 154618822656), clock 34, endpoint 407856746 + 1162261467 z. -/
def route518 : Chain :=
  ⟨⟨54258298642, 154618822656⟩, 34, [], 34⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54258298642 154618822656 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 92046 (mod 262144): B = 54291328786 (mod 154618822656), clock 34, endpoint 136035011 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨54291328786, 154618822656⟩, 34, [], 34⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54291328786 154618822656 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 92258 (mod 262144): B = 54416371474 (mod 154618822656), clock 34, endpoint 409044971 + 1162261467 z. -/
def route520 : Chain :=
  ⟨⟨54416371474, 154618822656⟩, 34, [], 34⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54416371474 154618822656 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 92378 (mod 262144): B = 54487150354 (mod 154618822656), clock 34, endpoint 11058579314 + 31381059609 z. -/
def route521 : Chain :=
  ⟨⟨54487150354, 154618822656⟩, 34, [], 34⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54487150354 154618822656 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 92536 (mod 262144): B = 54580342546 (mod 154618822656), clock 34, endpoint 136759178 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨54580342546, 154618822656⟩, 34, [], 34⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54580342546 154618822656 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 92669 (mod 262144): B = 54658789138 (mod 154618822656), clock 34, endpoint 136955738 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨54658789138, 154618822656⟩, 34, [], 34⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54658789138 154618822656 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 92712 (mod 262144): B = 54684151570 (mod 154618822656), clock 34, endpoint 137019287 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨54684151570, 154618822656⟩, 34, [], 34⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54684151570 154618822656 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 93000 (mod 262144): B = 54854020882 (mod 154618822656), clock 34, endpoint 412334759 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨54854020882, 154618822656⟩, 34, [], 34⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54854020882 154618822656 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 93066 (mod 262144): B = 54892949266 (mod 154618822656), clock 34, endpoint 1237882142 + 3486784401 z. -/
def route526 : Chain :=
  ⟨⟨54892949266, 154618822656⟩, 34, [], 34⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54892949266 154618822656 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 93202 (mod 262144): B = 54973165330 (mod 154618822656), clock 34, endpoint 137743454 + 387420489 z. -/
def route527 : Chain :=
  ⟨⟨54973165330, 154618822656⟩, 34, [], 34⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54973165330 154618822656 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 93309 (mod 262144): B = 55036276498 (mod 154618822656), clock 34, endpoint 413704766 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨55036276498, 154618822656⟩, 34, [], 34⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55036276498 154618822656 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 93490 (mod 262144): B = 55143034642 (mod 154618822656), clock 34, endpoint 414507260 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨55143034642, 154618822656⟩, 34, [], 34⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55143034642 154618822656 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 94188 (mod 262144): B = 55554731794 (mod 154618822656), clock 34, endpoint 1252805894 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨55554731794, 154618822656⟩, 34, [], 34⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55554731794 154618822656 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 94232 (mod 262144): B = 55580684050 (mod 154618822656), clock 34, endpoint 417797048 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨55580684050, 154618822656⟩, 34, [], 34⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55580684050 154618822656 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 94306 (mod 262144): B = 55624331026 (mod 154618822656), clock 34, endpoint 1254375416 + 3486784401 z. -/
def route532 : Chain :=
  ⟨⟨55624331026, 154618822656⟩, 34, [], 34⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55624331026 154618822656 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 94407 (mod 262144): B = 55683903250 (mod 154618822656), clock 34, endpoint 46508105 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨55683903250, 154618822656⟩, 34, [], 34⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55683903250 154618822656 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 94478 (mod 262144): B = 55725780754 (mod 154618822656), clock 34, endpoint 418887731 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨55725780754, 154618822656⟩, 34, [], 34⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55725780754 154618822656 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 94741 (mod 262144): B = 55880904466 (mod 154618822656), clock 34, endpoint 420053789 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨55880904466, 154618822656⟩, 34, [], 34⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55880904466 154618822656 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 94922 (mod 262144): B = 55987662610 (mod 154618822656), clock 34, endpoint 420856283 + 1162261467 z. -/
def route536 : Chain :=
  ⟨⟨55987662610, 154618822656⟩, 34, [], 34⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55987662610 154618822656 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 95288 (mod 262144): B = 56203538194 (mod 154618822656), clock 34, endpoint 422479010 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨56203538194, 154618822656⟩, 34, [], 34⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56203538194 154618822656 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 95292 (mod 262144): B = 56205897490 (mod 154618822656), clock 34, endpoint 46944083 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨56205897490, 154618822656⟩, 34, [], 34⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56205897490 154618822656 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 95554 (mod 262144): B = 56360431378 (mod 154618822656), clock 34, endpoint 1270975097 + 3486784401 z. -/
def route539 : Chain :=
  ⟨⟨56360431378, 154618822656⟩, 34, [], 34⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56360431378 154618822656 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 95674 (mod 262144): B = 56431210258 (mod 154618822656), clock 34, endpoint 1272571220 + 3486784401 z. -/
def route540 : Chain :=
  ⟨⟨56431210258, 154618822656⟩, 34, [], 34⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56431210258 154618822656 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 95691 (mod 262144): B = 56441237266 (mod 154618822656), clock 34, endpoint 47140643 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨56441237266, 154618822656⟩, 34, [], 34⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56441237266 154618822656 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 95986 (mod 262144): B = 56615235346 (mod 154618822656), clock 34, endpoint 425573714 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨56615235346, 154618822656⟩, 34, [], 34⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56615235346 154618822656 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 96143 (mod 262144): B = 56707837714 (mod 154618822656), clock 34, endpoint 426269801 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨56707837714, 154618822656⟩, 34, [], 34⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56707837714 154618822656 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 96199 (mod 262144): B = 56740867858 (mod 154618822656), clock 34, endpoint 142172696 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨56740867858, 154618822656⟩, 34, [], 34⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56740867858 154618822656 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 96319 (mod 262144): B = 56811646738 (mod 154618822656), clock 34, endpoint 427050128 + 1162261467 z. -/
def route545 : Chain :=
  ⟨⟨56811646738, 154618822656⟩, 34, [], 34⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56811646738 154618822656 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 96340 (mod 262144): B = 56824033042 (mod 154618822656), clock 34, endpoint 1281429704 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨56824033042, 154618822656⟩, 34, [], 34⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56824033042 154618822656 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 96396 (mod 262144): B = 56857063186 (mod 154618822656), clock 34, endpoint 1282174562 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨56857063186, 154618822656⟩, 34, [], 34⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56857063186 154618822656 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 96720 (mod 262144): B = 57048166162 (mod 154618822656), clock 34, endpoint 428828033 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨57048166162, 154618822656⟩, 34, [], 34⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57048166162 154618822656 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 96958 (mod 262144): B = 57188544274 (mod 154618822656), clock 34, endpoint 429883247 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨57188544274, 154618822656⟩, 34, [], 34⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57188544274 154618822656 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 96970 (mod 262144): B = 57195622162 (mod 154618822656), clock 34, endpoint 1289809352 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨57195622162, 154618822656⟩, 34, [], 34⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57195622162 154618822656 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 97003 (mod 262144): B = 57215086354 (mod 154618822656), clock 34, endpoint 143360921 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨57215086354, 154618822656⟩, 34, [], 34⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57215086354 154618822656 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 97410 (mod 262144): B = 57455144722 (mod 154618822656), clock 34, endpoint 431887268 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨57455144722, 154618822656⟩, 34, [], 34⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57455144722 154618822656 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 97548 (mod 262144): B = 57536540434 (mod 154618822656), clock 34, endpoint 3892492037 + 10460353203 z. -/
def route553 : Chain :=
  ⟨⟨57536540434, 154618822656⟩, 34, [], 34⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57536540434 154618822656 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 97774 (mod 262144): B = 57669840658 (mod 154618822656), clock 34, endpoint 11704530395 + 31381059609 z. -/
def route554 : Chain :=
  ⟨⟨57669840658, 154618822656⟩, 34, [], 34⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57669840658 154618822656 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 97808 (mod 262144): B = 57689894674 (mod 154618822656), clock 34, endpoint 433651871 + 1162261467 z. -/
def route555 : Chain :=
  ⟨⟨57689894674, 154618822656⟩, 34, [], 34⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57689894674 154618822656 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 97900 (mod 262144): B = 57744158482 (mod 154618822656), clock 34, endpoint 434059769 + 1162261467 z. -/
def route556 : Chain :=
  ⟨⟨57744158482, 154618822656⟩, 34, [], 34⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57744158482 154618822656 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 98042 (mod 262144): B = 57827913490 (mod 154618822656), clock 34, endpoint 1304068052 + 3486784401 z. -/
def route557 : Chain :=
  ⟨⟨57827913490, 154618822656⟩, 34, [], 34⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57827913490 154618822656 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 98320 (mod 262144): B = 57991884562 (mod 154618822656), clock 34, endpoint 1307765738 + 3486784401 z. -/
def route558 : Chain :=
  ⟨⟨57991884562, 154618822656⟩, 34, [], 34⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57991884562 154618822656 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 98390 (mod 262144): B = 58033172242 (mod 154618822656), clock 34, endpoint 436232270 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨58033172242, 154618822656⟩, 34, [], 34⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58033172242 154618822656 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 98492 (mod 262144): B = 58093334290 (mod 154618822656), clock 34, endpoint 145561502 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨58093334290, 154618822656⟩, 34, [], 34⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58093334290 154618822656 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 98604 (mod 262144): B = 58159394578 (mod 154618822656), clock 34, endpoint 437181077 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨58159394578, 154618822656⟩, 34, [], 34⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58159394578 154618822656 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 98680 (mod 262144): B = 58204221202 (mod 154618822656), clock 34, endpoint 437518037 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨58204221202, 154618822656⟩, 34, [], 34⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58204221202 154618822656 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 98687 (mod 262144): B = 58208349970 (mod 154618822656), clock 34, endpoint 145849691 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨58208349970, 154618822656⟩, 34, [], 34⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58208349970 154618822656 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 98699 (mod 262144): B = 58215427858 (mod 154618822656), clock 34, endpoint 437602277 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨58215427858, 154618822656⟩, 34, [], 34⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58215427858 154618822656 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 99458 (mod 262144): B = 58663104274 (mod 154618822656), clock 34, endpoint 1322902307 + 3486784401 z. -/
def route565 : Chain :=
  ⟨⟨58663104274, 154618822656⟩, 34, [], 34⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58663104274 154618822656 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 99828 (mod 262144): B = 58881339154 (mod 154618822656), clock 34, endpoint 3983471057 + 10460353203 z. -/
def route566 : Chain :=
  ⟨⟨58881339154, 154618822656⟩, 34, [], 34⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58881339154 154618822656 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 99855 (mod 262144): B = 58897264402 (mod 154618822656), clock 34, endpoint 1328182814 + 3486784401 z. -/
def route567 : Chain :=
  ⟨⟨58897264402, 154618822656⟩, 34, [], 34⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58897264402 154618822656 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 99948 (mod 262144): B = 58952118034 (mod 154618822656), clock 34, endpoint 1329419810 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨58952118034, 154618822656⟩, 34, [], 34⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58952118034 154618822656 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 100133 (mod 262144): B = 59061235474 (mod 154618822656), clock 34, endpoint 147986723 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨59061235474, 154618822656⟩, 34, [], 34⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59061235474 154618822656 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 100167 (mod 262144): B = 59081289490 (mod 154618822656), clock 34, endpoint 444110912 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨59081289490, 154618822656⟩, 34, [], 34⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59081289490 154618822656 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 100287 (mod 262144): B = 59152068370 (mod 154618822656), clock 34, endpoint 49404773 + 129140163 z. -/
def route571 : Chain :=
  ⟨⟨59152068370, 154618822656⟩, 34, [], 34⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59152068370 154618822656 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 100650 (mod 262144): B = 59366174482 (mod 154618822656), clock 34, endpoint 1338757130 + 3486784401 z. -/
def route572 : Chain :=
  ⟨⟨59366174482, 154618822656⟩, 34, [], 34⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59366174482 154618822656 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 100725 (mod 262144): B = 59410411282 (mod 154618822656), clock 34, endpoint 1339754708 + 3486784401 z. -/
def route573 : Chain :=
  ⟨⟨59410411282, 154618822656⟩, 34, [], 34⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59410411282 154618822656 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 100885 (mod 262144): B = 59504783122 (mod 154618822656), clock 34, endpoint 1341882875 + 3486784401 z. -/
def route574 : Chain :=
  ⟨⟨59504783122, 154618822656⟩, 34, [], 34⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59504783122 154618822656 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 100890 (mod 262144): B = 59507732242 (mod 154618822656), clock 34, endpoint 12077544386 + 31381059609 z. -/
def route575 : Chain :=
  ⟨⟨59507732242, 154618822656⟩, 34, [], 34⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59507732242 154618822656 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 101018 (mod 262144): B = 59583229714 (mod 154618822656), clock 34, endpoint 4030955723 + 10460353203 z. -/
def route576 : Chain :=
  ⟨⟨59583229714, 154618822656⟩, 34, [], 34⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59583229714 154618822656 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 101092 (mod 262144): B = 59626876690 (mod 154618822656), clock 34, endpoint 448212062 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨59626876690, 154618822656⟩, 34, [], 34⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59626876690 154618822656 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 101210 (mod 262144): B = 59696475922 (mod 154618822656), clock 34, endpoint 4038617114 + 10460353203 z. -/
def route578 : Chain :=
  ⟨⟨59696475922, 154618822656⟩, 34, [], 34⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59696475922 154618822656 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 101248 (mod 262144): B = 59718889234 (mod 154618822656), clock 34, endpoint 49878191 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨59718889234, 154618822656⟩, 34, [], 34⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59718889234 154618822656 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 101316 (mod 262144): B = 59758997266 (mod 154618822656), clock 34, endpoint 1347615614 + 3486784401 z. -/
def route580 : Chain :=
  ⟨⟨59758997266, 154618822656⟩, 34, [], 34⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59758997266 154618822656 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 101451 (mod 262144): B = 59838623506 (mod 154618822656), clock 34, endpoint 1349411258 + 3486784401 z. -/
def route581 : Chain :=
  ⟨⟨59838623506, 154618822656⟩, 34, [], 34⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59838623506 154618822656 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 101581 (mod 262144): B = 59915300626 (mod 154618822656), clock 34, endpoint 16680746 + 43046721 z. -/
def route582 : Chain :=
  ⟨⟨59915300626, 154618822656⟩, 34, [], 34⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59915300626 154618822656 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 101703 (mod 262144): B = 59987259154 (mod 154618822656), clock 34, endpoint 150307013 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨59987259154, 154618822656⟩, 34, [], 34⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59987259154 154618822656 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 101791 (mod 262144): B = 60039163666 (mod 154618822656), clock 34, endpoint 451311203 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨60039163666, 154618822656⟩, 34, [], 34⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60039163666 154618822656 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 101934 (mod 262144): B = 60123508498 (mod 154618822656), clock 34, endpoint 451945217 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨60123508498, 154618822656⟩, 34, [], 34⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60123508498 154618822656 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 102147 (mod 262144): B = 60249141010 (mod 154618822656), clock 34, endpoint 16773689 + 43046721 z. -/
def route586 : Chain :=
  ⟨⟨60249141010, 154618822656⟩, 34, [], 34⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60249141010 154618822656 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 102205 (mod 262144): B = 60283350802 (mod 154618822656), clock 34, endpoint 453146744 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨60283350802, 154618822656⟩, 34, [], 34⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60283350802 154618822656 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 102488 (mod 262144): B = 60450270994 (mod 154618822656), clock 34, endpoint 151467158 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨60450270994, 154618822656⟩, 34, [], 34⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60450270994 154618822656 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 102587 (mod 262144): B = 60508663570 (mod 154618822656), clock 34, endpoint 151613471 + 387420489 z. -/
def route589 : Chain :=
  ⟨⟨60508663570, 154618822656⟩, 34, [], 34⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60508663570 154618822656 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 102752 (mod 262144): B = 60605984530 (mod 154618822656), clock 34, endpoint 455571965 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨60605984530, 154618822656⟩, 34, [], 34⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60605984530 154618822656 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 102864 (mod 262144): B = 60672044818 (mod 154618822656), clock 34, endpoint 1368205607 + 3486784401 z. -/
def route591 : Chain :=
  ⟨⟨60672044818, 154618822656⟩, 34, [], 34⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60672044818 154618822656 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 102870 (mod 262144): B = 60675583762 (mod 154618822656), clock 34, endpoint 1368285410 + 3486784401 z. -/
def route592 : Chain :=
  ⟨⟨60675583762, 154618822656⟩, 34, [], 34⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60675583762 154618822656 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 102952 (mod 262144): B = 60723949330 (mod 154618822656), clock 34, endpoint 456458699 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨60723949330, 154618822656⟩, 34, [], 34⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60723949330 154618822656 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 103138 (mod 262144): B = 60833656594 (mod 154618822656), clock 34, endpoint 1371850085 + 3486784401 z. -/
def route594 : Chain :=
  ⟨⟨60833656594, 154618822656⟩, 34, [], 34⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60833656594 154618822656 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 103173 (mod 262144): B = 60854300434 (mod 154618822656), clock 34, endpoint 152479514 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨60854300434, 154618822656⟩, 34, [], 34⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60854300434 154618822656 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 103423 (mod 262144): B = 61001756434 (mod 154618822656), clock 34, endpoint 458546960 + 1162261467 z. -/
def route596 : Chain :=
  ⟨⟨61001756434, 154618822656⟩, 34, [], 34⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61001756434 154618822656 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 103442 (mod 262144): B = 61012963090 (mod 154618822656), clock 34, endpoint 458631200 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨61012963090, 154618822656⟩, 34, [], 34⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61012963090 154618822656 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 103639 (mod 262144): B = 61129158418 (mod 154618822656), clock 34, endpoint 153168212 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨61129158418, 154618822656⟩, 34, [], 34⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61129158418 154618822656 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 103663 (mod 262144): B = 61143314194 (mod 154618822656), clock 34, endpoint 153203681 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨61143314194, 154618822656⟩, 34, [], 34⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61143314194 154618822656 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 103829 (mod 262144): B = 61241224978 (mod 154618822656), clock 34, endpoint 153449012 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨61241224978, 154618822656⟩, 34, [], 34⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61241224978 154618822656 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 104184 (mod 262144): B = 61450612498 (mod 154618822656), clock 34, endpoint 461920988 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨61450612498, 154618822656⟩, 34, [], 34⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61450612498 154618822656 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 104560 (mod 262144): B = 61672386322 (mod 154618822656), clock 34, endpoint 4172292443 + 10460353203 z. -/
def route602 : Chain :=
  ⟨⟨61672386322, 154618822656⟩, 34, [], 34⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61672386322 154618822656 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 104635 (mod 262144): B = 61716623122 (mod 154618822656), clock 34, endpoint 17182244 + 43046721 z. -/
def route603 : Chain :=
  ⟨⟨61716623122, 154618822656⟩, 34, [], 34⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61716623122 154618822656 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 104843 (mod 262144): B = 61839306514 (mod 154618822656), clock 34, endpoint 1394528339 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨61839306514, 154618822656⟩, 34, [], 34⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61839306514 154618822656 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 105133 (mod 262144): B = 62010355474 (mod 154618822656), clock 34, endpoint 155376182 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨62010355474, 154618822656⟩, 34, [], 34⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62010355474 154618822656 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 105637 (mod 262144): B = 62307626770 (mod 154618822656), clock 34, endpoint 156121040 + 387420489 z. -/
def route606 : Chain :=
  ⟨⟨62307626770, 154618822656⟩, 34, [], 34⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62307626770 154618822656 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 105866 (mod 262144): B = 62442696466 (mod 154618822656), clock 34, endpoint 12673217576 + 31381059609 z. -/
def route607 : Chain :=
  ⟨⟨62442696466, 154618822656⟩, 34, [], 34⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62442696466 154618822656 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 105956 (mod 262144): B = 62495780626 (mod 154618822656), clock 34, endpoint 156592487 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨62495780626, 154618822656⟩, 34, [], 34⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62495780626 154618822656 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 106184 (mod 262144): B = 62630260498 (mod 154618822656), clock 34, endpoint 156929447 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨62630260498, 154618822656⟩, 34, [], 34⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62630260498 154618822656 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 106539 (mod 262144): B = 62839648018 (mod 154618822656), clock 34, endpoint 4251260639 + 10460353203 z. -/
def route610 : Chain :=
  ⟨⟨62839648018, 154618822656⟩, 34, [], 34⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62839648018 154618822656 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 106615 (mod 262144): B = 62884474642 (mod 154618822656), clock 34, endpoint 472699253 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨62884474642, 154618822656⟩, 34, [], 34⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62884474642 154618822656 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 107088 (mod 262144): B = 63163461394 (mod 154618822656), clock 34, endpoint 158265461 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨63163461394, 154618822656⟩, 34, [], 34⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63163461394 154618822656 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 107243 (mod 262144): B = 63254884114 (mod 154618822656), clock 34, endpoint 475483601 + 1162261467 z. -/
def route613 : Chain :=
  ⟨⟨63254884114, 154618822656⟩, 34, [], 34⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63254884114 154618822656 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 107728 (mod 262144): B = 63540948754 (mod 154618822656), clock 34, endpoint 477633935 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨63540948754, 154618822656⟩, 34, [], 34⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63540948754 154618822656 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 107787 (mod 262144): B = 63575748370 (mod 154618822656), clock 34, endpoint 159298508 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨63575748370, 154618822656⟩, 34, [], 34⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63575748370 154618822656 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 107892 (mod 262144): B = 63637679890 (mod 154618822656), clock 34, endpoint 1435083167 + 3486784401 z. -/
def route616 : Chain :=
  ⟨⟨63637679890, 154618822656⟩, 34, [], 34⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63637679890 154618822656 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 107928 (mod 262144): B = 63658913554 (mod 154618822656), clock 34, endpoint 478520669 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨63658913554, 154618822656⟩, 34, [], 34⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63658913554 154618822656 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 107992 (mod 262144): B = 63696662290 (mod 154618822656), clock 34, endpoint 159601475 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨63696662290, 154618822656⟩, 34, [], 34⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63696662290 154618822656 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 108085 (mod 262144): B = 63751515922 (mod 154618822656), clock 34, endpoint 479216756 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨63751515922, 154618822656⟩, 34, [], 34⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63751515922 154618822656 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 108142 (mod 262144): B = 63785135890 (mod 154618822656), clock 34, endpoint 479469476 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨63785135890, 154618822656⟩, 34, [], 34⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63785135890 154618822656 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 108349 (mod 262144): B = 63907229458 (mod 154618822656), clock 34, endpoint 1441161740 + 3486784401 z. -/
def route621 : Chain :=
  ⟨⟨63907229458, 154618822656⟩, 34, [], 34⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63907229458 154618822656 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 108354 (mod 262144): B = 63910178578 (mod 154618822656), clock 34, endpoint 12971054171 + 31381059609 z. -/
def route622 : Chain :=
  ⟨⟨63910178578, 154618822656⟩, 34, [], 34⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63910178578 154618822656 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 108556 (mod 262144): B = 64029323026 (mod 154618822656), clock 34, endpoint 481305017 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨64029323026, 154618822656⟩, 34, [], 34⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64029323026 154618822656 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 108632 (mod 262144): B = 64074149650 (mod 154618822656), clock 34, endpoint 481641977 + 1162261467 z. -/
def route624 : Chain :=
  ⟨⟨64074149650, 154618822656⟩, 34, [], 34⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64074149650 154618822656 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 108639 (mod 262144): B = 64078278418 (mod 154618822656), clock 34, endpoint 160557671 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨64078278418, 154618822656⟩, 34, [], 34⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64078278418 154618822656 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 108780 (mod 262144): B = 64161443602 (mod 154618822656), clock 34, endpoint 1446894479 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨64161443602, 154618822656⟩, 34, [], 34⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64161443602 154618822656 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 108782 (mod 262144): B = 64162623250 (mod 154618822656), clock 34, endpoint 1446921083 + 3486784401 z. -/
def route627 : Chain :=
  ⟨⟨64162623250, 154618822656⟩, 34, [], 34⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64162623250 154618822656 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 108826 (mod 262144): B = 64188575506 (mod 154618822656), clock 34, endpoint 1447506326 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨64188575506, 154618822656⟩, 34, [], 34⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64188575506 154618822656 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 109143 (mod 262144): B = 64375549714 (mod 154618822656), clock 34, endpoint 161302529 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨64375549714, 154618822656⟩, 34, [], 34⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64375549714 154618822656 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 109160 (mod 262144): B = 64385576722 (mod 154618822656), clock 34, endpoint 483982958 + 1162261467 z. -/
def route630 : Chain :=
  ⟨⟨64385576722, 154618822656⟩, 34, [], 34⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64385576722 154618822656 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 109230 (mod 262144): B = 64426864402 (mod 154618822656), clock 34, endpoint 484293314 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨64426864402, 154618822656⟩, 34, [], 34⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64426864402 154618822656 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 109255 (mod 262144): B = 64441610002 (mod 154618822656), clock 34, endpoint 484404158 + 1162261467 z. -/
def route632 : Chain :=
  ⟨⟨64441610002, 154618822656⟩, 34, [], 34⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64441610002 154618822656 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 109259 (mod 262144): B = 64443969298 (mod 154618822656), clock 34, endpoint 53824655 + 129140163 z. -/
def route633 : Chain :=
  ⟨⟨64443969298, 154618822656⟩, 34, [], 34⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64443969298 154618822656 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 109270 (mod 262144): B = 64450457362 (mod 154618822656), clock 34, endpoint 1453411982 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨64450457362, 154618822656⟩, 34, [], 34⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64450457362 154618822656 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 109326 (mod 262144): B = 64483487506 (mod 154618822656), clock 34, endpoint 1454156840 + 3486784401 z. -/
def route635 : Chain :=
  ⟨⟨64483487506, 154618822656⟩, 34, [], 34⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64483487506 154618822656 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 109335 (mod 262144): B = 64488795922 (mod 154618822656), clock 34, endpoint 53862095 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨64488795922, 154618822656⟩, 34, [], 34⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64488795922 154618822656 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 109530 (mod 262144): B = 64603811602 (mod 154618822656), clock 34, endpoint 4370610746 + 10460353203 z. -/
def route637 : Chain :=
  ⟨⟨64603811602, 154618822656⟩, 34, [], 34⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64603811602 154618822656 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 109768 (mod 262144): B = 64744189714 (mod 154618822656), clock 34, endpoint 54075404 + 129140163 z. -/
def route638 : Chain :=
  ⟨⟨64744189714, 154618822656⟩, 34, [], 34⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64744189714 154618822656 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 109992 (mod 262144): B = 64876310290 (mod 154618822656), clock 34, endpoint 1463015324 + 3486784401 z. -/
def route639 : Chain :=
  ⟨⟨64876310290, 154618822656⟩, 34, [], 34⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64876310290 154618822656 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 110239 (mod 262144): B = 65021996818 (mod 154618822656), clock 34, endpoint 54307433 + 129140163 z. -/
def route640 : Chain :=
  ⟨⟨65021996818, 154618822656⟩, 34, [], 34⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65021996818 154618822656 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 110328 (mod 262144): B = 65074491154 (mod 154618822656), clock 34, endpoint 1467484472 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨65074491154, 154618822656⟩, 34, [], 34⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65074491154 154618822656 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 110486 (mod 262144): B = 65167683346 (mod 154618822656), clock 34, endpoint 4408758092 + 10460353203 z. -/
def route642 : Chain :=
  ⟨⟨65167683346, 154618822656⟩, 34, [], 34⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65167683346 154618822656 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 110637 (mod 262144): B = 65256746770 (mod 154618822656), clock 34, endpoint 163510499 + 387420489 z. -/
def route643 : Chain :=
  ⟨⟨65256746770, 154618822656⟩, 34, [], 34⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65256746770 154618822656 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 110708 (mod 262144): B = 65298624274 (mod 154618822656), clock 34, endpoint 4417616576 + 10460353203 z. -/
def route644 : Chain :=
  ⟨⟨65298624274, 154618822656⟩, 34, [], 34⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65298624274 154618822656 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 110949 (mod 262144): B = 65440771858 (mod 154618822656), clock 34, endpoint 39845098982 + 94143178827 z. -/
def route645 : Chain :=
  ⟨⟨65440771858, 154618822656⟩, 34, [], 34⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65440771858 154618822656 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 111046 (mod 262144): B = 65497984786 (mod 154618822656), clock 34, endpoint 164114957 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨65497984786, 154618822656⟩, 34, [], 34⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65497984786 154618822656 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 111092 (mod 262144): B = 65525116690 (mod 154618822656), clock 34, endpoint 1477646453 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨65525116690, 154618822656⟩, 34, [], 34⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65525116690 154618822656 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 111127 (mod 262144): B = 65545760530 (mod 154618822656), clock 34, endpoint 164234666 + 387420489 z. -/
def route648 : Chain :=
  ⟨⟨65545760530, 154618822656⟩, 34, [], 34⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65545760530 154618822656 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 111295 (mod 262144): B = 65644850962 (mod 154618822656), clock 34, endpoint 54827651 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨65644850962, 154618822656⟩, 34, [], 34⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65644850962 154618822656 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 111422 (mod 262144): B = 65719758610 (mod 154618822656), clock 34, endpoint 164670644 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨65719758610, 154618822656⟩, 34, [], 34⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65719758610 154618822656 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 111534 (mod 262144): B = 65785818898 (mod 154618822656), clock 34, endpoint 494508503 + 1162261467 z. -/
def route651 : Chain :=
  ⟨⟨65785818898, 154618822656⟩, 34, [], 34⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65785818898 154618822656 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 111636 (mod 262144): B = 65845980946 (mod 154618822656), clock 34, endpoint 164986913 + 387420489 z. -/
def route652 : Chain :=
  ⟨⟨65845980946, 154618822656⟩, 34, [], 34⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65845980946 154618822656 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 112100 (mod 262144): B = 66119659282 (mod 154618822656), clock 34, endpoint 497017964 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨66119659282, 154618822656⟩, 34, [], 34⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66119659282 154618822656 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 112338 (mod 262144): B = 66260037394 (mod 154618822656), clock 34, endpoint 498073178 + 1162261467 z. -/
def route654 : Chain :=
  ⟨⟨66260037394, 154618822656⟩, 34, [], 34⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66260037394 154618822656 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 113213 (mod 262144): B = 66776133394 (mod 154618822656), clock 34, endpoint 501952646 + 1162261467 z. -/
def route655 : Chain :=
  ⟨⟨66776133394, 154618822656⟩, 34, [], 34⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66776133394 154618822656 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 113420 (mod 262144): B = 66898226962 (mod 154618822656), clock 34, endpoint 167623472 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨66898226962, 154618822656⟩, 34, [], 34⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66898226962 154618822656 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 113534 (mod 262144): B = 66965466898 (mod 154618822656), clock 34, endpoint 167791952 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨66965466898, 154618822656⟩, 34, [], 34⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66965466898 154618822656 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 113802 (mod 262144): B = 67123539730 (mod 154618822656), clock 34, endpoint 1513692236 + 3486784401 z. -/
def route658 : Chain :=
  ⟨⟨67123539730, 154618822656⟩, 34, [], 34⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67123539730 154618822656 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 114042 (mod 262144): B = 67265097490 (mod 154618822656), clock 34, endpoint 13651960340 + 31381059609 z. -/
def route659 : Chain :=
  ⟨⟨67265097490, 154618822656⟩, 34, [], 34⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67265097490 154618822656 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 114124 (mod 262144): B = 67313463058 (mod 154618822656), clock 34, endpoint 168663908 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨67313463058, 154618822656⟩, 34, [], 34⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67313463058 154618822656 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 114260 (mod 262144): B = 67393679122 (mod 154618822656), clock 34, endpoint 4559352320 + 10460353203 z. -/
def route661 : Chain :=
  ⟨⟨67393679122, 154618822656⟩, 34, [], 34⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67393679122 154618822656 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 114286 (mod 262144): B = 67409014546 (mod 154618822656), clock 34, endpoint 1520129936 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨67409014546, 154618822656⟩, 34, [], 34⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67409014546 154618822656 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 114311 (mod 262144): B = 67423760146 (mod 154618822656), clock 34, endpoint 56313425 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨67423760146, 154618822656⟩, 34, [], 34⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67423760146 154618822656 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 114386 (mod 262144): B = 67467996946 (mod 154618822656), clock 34, endpoint 1521460037 + 3486784401 z. -/
def route664 : Chain :=
  ⟨⟨67467996946, 154618822656⟩, 34, [], 34⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67467996946 154618822656 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 114552 (mod 262144): B = 67565907730 (mod 154618822656), clock 34, endpoint 169296446 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨67565907730, 154618822656⟩, 34, [], 34⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67565907730 154618822656 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 114738 (mod 262144): B = 67675614994 (mod 154618822656), clock 34, endpoint 1526141999 + 3486784401 z. -/
def route666 : Chain :=
  ⟨⟨67675614994, 154618822656⟩, 34, [], 34⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67675614994 154618822656 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 114763 (mod 262144): B = 67690360594 (mod 154618822656), clock 34, endpoint 56536094 + 129140163 z. -/
def route667 : Chain :=
  ⟨⟨67690360594, 154618822656⟩, 34, [], 34⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67690360594 154618822656 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 115140 (mod 262144): B = 67912724242 (mod 154618822656), clock 34, endpoint 510496337 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨67912724242, 154618822656⟩, 34, [], 34⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67912724242 154618822656 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 115192 (mod 262144): B = 67943395090 (mod 154618822656), clock 34, endpoint 510726890 + 1162261467 z. -/
def route669 : Chain :=
  ⟨⟨67943395090, 154618822656⟩, 34, [], 34⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67943395090 154618822656 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 115304 (mod 262144): B = 68009455378 (mod 154618822656), clock 34, endpoint 1533670382 + 3486784401 z. -/
def route670 : Chain :=
  ⟨⟨68009455378, 154618822656⟩, 34, [], 34⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68009455378 154618822656 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 115532 (mod 262144): B = 68143935250 (mod 154618822656), clock 34, endpoint 170744780 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨68143935250, 154618822656⟩, 34, [], 34⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68143935250 154618822656 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 115895 (mod 262144): B = 68358041362 (mod 154618822656), clock 34, endpoint 57093752 + 129140163 z. -/
def route672 : Chain :=
  ⟨⟨68358041362, 154618822656⟩, 34, [], 34⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68358041362 154618822656 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 116208 (mod 262144): B = 68542656274 (mod 154618822656), clock 34, endpoint 13911250574 + 31381059609 z. -/
def route673 : Chain :=
  ⟨⟨68542656274, 154618822656⟩, 34, [], 34⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68542656274 154618822656 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 116290 (mod 262144): B = 68591021842 (mod 154618822656), clock 34, endpoint 1546785191 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨68591021842, 154618822656⟩, 34, [], 34⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68591021842 154618822656 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 116907 (mod 262144): B = 68954943250 (mod 154618822656), clock 34, endpoint 172776881 + 387420489 z. -/
def route675 : Chain :=
  ⟨⟨68954943250, 154618822656⟩, 34, [], 34⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68954943250 154618822656 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 117040 (mod 262144): B = 69033389842 (mod 154618822656), clock 34, endpoint 172973441 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨69033389842, 154618822656⟩, 34, [], 34⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69033389842 154618822656 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 117188 (mod 262144): B = 69120683794 (mod 154618822656), clock 34, endpoint 1558729514 + 3486784401 z. -/
def route677 : Chain :=
  ⟨⟨69120683794, 154618822656⟩, 34, [], 34⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69120683794 154618822656 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 117452 (mod 262144): B = 69276397330 (mod 154618822656), clock 34, endpoint 4686722957 + 10460353203 z. -/
def route678 : Chain :=
  ⟨⟨69276397330, 154618822656⟩, 34, [], 34⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69276397330 154618822656 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 117566 (mod 262144): B = 69343637266 (mod 154618822656), clock 34, endpoint 521252435 + 1162261467 z. -/
def route679 : Chain :=
  ⟨⟨69343637266, 154618822656⟩, 34, [], 34⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69343637266 154618822656 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 117623 (mod 262144): B = 69377257234 (mod 154618822656), clock 34, endpoint 521505155 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨69377257234, 154618822656⟩, 34, [], 34⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69377257234 154618822656 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 117680 (mod 262144): B = 69410877202 (mod 154618822656), clock 34, endpoint 521757875 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨69410877202, 154618822656⟩, 34, [], 34⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69410877202 154618822656 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 117703 (mod 262144): B = 69424443154 (mod 154618822656), clock 34, endpoint 57984428 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨69424443154, 154618822656⟩, 34, [], 34⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69424443154 154618822656 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 117844 (mod 262144): B = 69507608338 (mod 154618822656), clock 34, endpoint 1567454987 + 3486784401 z. -/
def route683 : Chain :=
  ⟨⟨69507608338, 154618822656⟩, 34, [], 34⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69507608338 154618822656 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 118026 (mod 262144): B = 69614956306 (mod 154618822656), clock 34, endpoint 523291925 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨69614956306, 154618822656⟩, 34, [], 34⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69614956306 154618822656 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 118186 (mod 262144): B = 69709328146 (mod 154618822656), clock 34, endpoint 1572003938 + 3486784401 z. -/
def route685 : Chain :=
  ⟨⟨69709328146, 154618822656⟩, 34, [], 34⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69709328146 154618822656 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 118269 (mod 262144): B = 69758283538 (mod 154618822656), clock 34, endpoint 58263257 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨69758283538, 154618822656⟩, 34, [], 34⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69758283538 154618822656 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 118415 (mod 262144): B = 69844397842 (mod 154618822656), clock 34, endpoint 175005542 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨69844397842, 154618822656⟩, 34, [], 34⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69844397842 154618822656 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 118591 (mod 262144): B = 69948206866 (mod 154618822656), clock 34, endpoint 175265651 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨69948206866, 154618822656⟩, 34, [], 34⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69948206866 154618822656 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 119112 (mod 262144): B = 70255505170 (mod 154618822656), clock 34, endpoint 528106898 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨70255505170, 154618822656⟩, 34, [], 34⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70255505170 154618822656 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 119148 (mod 262144): B = 70276738834 (mod 154618822656), clock 34, endpoint 14263195736 + 31381059609 z. -/
def route690 : Chain :=
  ⟨⟨70276738834, 154618822656⟩, 34, [], 34⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70276738834 154618822656 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 119564 (mod 262144): B = 70522105618 (mod 154618822656), clock 34, endpoint 530110919 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨70522105618, 154618822656⟩, 34, [], 34⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70522105618 154618822656 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 119659 (mod 262144): B = 70578138898 (mod 154618822656), clock 34, endpoint 530532119 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨70578138898, 154618822656⟩, 34, [], 34⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70578138898 154618822656 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 119775 (mod 262144): B = 70646558482 (mod 154618822656), clock 34, endpoint 177015476 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨70646558482, 154618822656⟩, 34, [], 34⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70646558482 154618822656 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 120116 (mod 262144): B = 70847688466 (mod 154618822656), clock 34, endpoint 532558307 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨70847688466, 154618822656⟩, 34, [], 34⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70847688466 154618822656 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 120349 (mod 262144): B = 70985117458 (mod 154618822656), clock 34, endpoint 533591354 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨70985117458, 154618822656⟩, 34, [], 34⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70985117458 154618822656 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 120410 (mod 262144): B = 71021096722 (mod 154618822656), clock 34, endpoint 4804756265 + 10460353203 z. -/
def route696 : Chain :=
  ⟨⟨71021096722, 154618822656⟩, 34, [], 34⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71021096722 154618822656 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 120514 (mod 262144): B = 71082438418 (mod 154618822656), clock 34, endpoint 534322910 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨71082438418, 154618822656⟩, 34, [], 34⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71082438418 154618822656 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 120674 (mod 262144): B = 71176810258 (mod 154618822656), clock 34, endpoint 1605096893 + 3486784401 z. -/
def route698 : Chain :=
  ⟨⟨71176810258, 154618822656⟩, 34, [], 34⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71176810258 154618822656 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 121507 (mod 262144): B = 71668133650 (mod 154618822656), clock 34, endpoint 179575184 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨71668133650, 154618822656⟩, 34, [], 34⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71668133650 154618822656 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 121590 (mod 262144): B = 71717089042 (mod 154618822656), clock 34, endpoint 1617280634 + 3486784401 z. -/
def route700 : Chain :=
  ⟨⟨71717089042, 154618822656⟩, 34, [], 34⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71717089042 154618822656 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 121594 (mod 262144): B = 71719448338 (mod 154618822656), clock 34, endpoint 4852001513 + 10460353203 z. -/
def route701 : Chain :=
  ⟨⟨71719448338, 154618822656⟩, 34, [], 34⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71719448338 154618822656 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 121674 (mod 262144): B = 71766634258 (mod 154618822656), clock 34, endpoint 1618397921 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨71766634258, 154618822656⟩, 34, [], 34⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71766634258 154618822656 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 122164 (mod 262144): B = 72055648018 (mod 154618822656), clock 34, endpoint 1624915424 + 3486784401 z. -/
def route703 : Chain :=
  ⟨⟨72055648018, 154618822656⟩, 34, [], 34⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72055648018 154618822656 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 122186 (mod 262144): B = 72068624146 (mod 154618822656), clock 34, endpoint 4875624137 + 10460353203 z. -/
def route704 : Chain :=
  ⟨⟨72068624146, 154618822656⟩, 34, [], 34⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72068624146 154618822656 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 122525 (mod 262144): B = 72268574482 (mod 154618822656), clock 34, endpoint 181079678 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨72268574482, 154618822656⟩, 34, [], 34⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72268574482 154618822656 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 122604 (mod 262144): B = 72315170578 (mod 154618822656), clock 34, endpoint 543589292 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨72315170578, 154618822656⟩, 34, [], 34⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72315170578 154618822656 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 122863 (mod 262144): B = 72467934994 (mod 154618822656), clock 34, endpoint 181579205 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨72467934994, 154618822656⟩, 34, [], 34⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72467934994 154618822656 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 122901 (mod 262144): B = 72490348306 (mod 154618822656), clock 34, endpoint 181635365 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨72490348306, 154618822656⟩, 34, [], 34⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72490348306 154618822656 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 122922 (mod 262144): B = 72502734610 (mod 154618822656), clock 34, endpoint 1634997602 + 3486784401 z. -/
def route709 : Chain :=
  ⟨⟨72502734610, 154618822656⟩, 34, [], 34⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72502734610 154618822656 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 123051 (mod 262144): B = 72578821906 (mod 154618822656), clock 34, endpoint 545571146 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨72578821906, 154618822656⟩, 34, [], 34⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72578821906 154618822656 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 123058 (mod 262144): B = 72582950674 (mod 154618822656), clock 34, endpoint 181867394 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨72582950674, 154618822656⟩, 34, [], 34⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72582950674 154618822656 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 124095 (mod 262144): B = 73194598162 (mod 154618822656), clock 34, endpoint 183399968 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨73194598162, 154618822656⟩, 34, [], 34⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73194598162 154618822656 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 124162 (mod 262144): B = 73234116370 (mod 154618822656), clock 34, endpoint 1651490876 + 3486784401 z. -/
def route713 : Chain :=
  ⟨⟨73234116370, 154618822656⟩, 34, [], 34⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73234116370 154618822656 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 124183 (mod 262144): B = 73246502674 (mod 154618822656), clock 34, endpoint 550590068 + 1162261467 z. -/
def route714 : Chain :=
  ⟨⟨73246502674, 154618822656⟩, 34, [], 34⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73246502674 154618822656 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 124504 (mod 262144): B = 73435836178 (mod 154618822656), clock 34, endpoint 184004426 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨73435836178, 154618822656⟩, 34, [], 34⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73435836178 154618822656 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 124532 (mod 262144): B = 73452351250 (mod 154618822656), clock 34, endpoint 4969236764 + 10460353203 z. -/
def route716 : Chain :=
  ⟨⟨73452351250, 154618822656⟩, 34, [], 34⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73452351250 154618822656 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 124540 (mod 262144): B = 73457069842 (mod 154618822656), clock 34, endpoint 552172889 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨73457069842, 154618822656⟩, 34, [], 34⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73457069842 154618822656 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 124652 (mod 262144): B = 73523130130 (mod 154618822656), clock 34, endpoint 1658008379 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨73523130130, 154618822656⟩, 34, [], 34⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73523130130 154618822656 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 124674 (mod 262144): B = 73536106258 (mod 154618822656), clock 34, endpoint 4974903002 + 10460353203 z. -/
def route719 : Chain :=
  ⟨⟨73536106258, 154618822656⟩, 34, [], 34⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73536106258 154618822656 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 125096 (mod 262144): B = 73785011986 (mod 154618822656), clock 34, endpoint 1663914035 + 3486784401 z. -/
def route720 : Chain :=
  ⟨⟨73785011986, 154618822656⟩, 34, [], 34⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73785011986 154618822656 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 125256 (mod 262144): B = 73879383826 (mod 154618822656), clock 34, endpoint 1666042202 + 3486784401 z. -/
def route721 : Chain :=
  ⟨⟨73879383826, 154618822656⟩, 34, [], 34⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73879383826 154618822656 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 125268 (mod 262144): B = 73886461714 (mod 154618822656), clock 34, endpoint 555400604 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨73886461714, 154618822656⟩, 34, [], 34⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73886461714 154618822656 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 125410 (mod 262144): B = 73970216722 (mod 154618822656), clock 34, endpoint 1668090557 + 3486784401 z. -/
def route723 : Chain :=
  ⟨⟨73970216722, 154618822656⟩, 34, [], 34⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73970216722 154618822656 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 125490 (mod 262144): B = 74017402642 (mod 154618822656), clock 34, endpoint 556384880 + 1162261467 z. -/
def route724 : Chain :=
  ⟨⟨74017402642, 154618822656⟩, 34, [], 34⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74017402642 154618822656 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 125508 (mod 262144): B = 74028019474 (mod 154618822656), clock 34, endpoint 185488229 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨74028019474, 154618822656⟩, 34, [], 34⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74028019474 154618822656 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 125565 (mod 262144): B = 74061639442 (mod 154618822656), clock 34, endpoint 185572469 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨74061639442, 154618822656⟩, 34, [], 34⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74061639442 154618822656 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 125771 (mod 262144): B = 74183143186 (mod 154618822656), clock 34, endpoint 61958972 + 129140163 z. -/
def route727 : Chain :=
  ⟨⟨74183143186, 154618822656⟩, 34, [], 34⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74183143186 154618822656 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 125952 (mod 262144): B = 74289901330 (mod 154618822656), clock 34, endpoint 20682713 + 43046721 z. -/
def route728 : Chain :=
  ⟨⟨74289901330, 154618822656⟩, 34, [], 34⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74289901330 154618822656 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 126045 (mod 262144): B = 74344754962 (mod 154618822656), clock 34, endpoint 558845570 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨74344754962, 154618822656⟩, 34, [], 34⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74344754962 154618822656 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 126576 (mod 262144): B = 74657951506 (mod 154618822656), clock 34, endpoint 561199853 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨74657951506, 154618822656⟩, 34, [], 34⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74657951506 154618822656 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 126612 (mod 262144): B = 74679185170 (mod 154618822656), clock 34, endpoint 15156705521 + 31381059609 z. -/
def route731 : Chain :=
  ⟨⟨74679185170, 154618822656⟩, 34, [], 34⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74679185170 154618822656 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 126859 (mod 262144): B = 74824871698 (mod 154618822656), clock 34, endpoint 187484861 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨74824871698, 154618822656⟩, 34, [], 34⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74824871698 154618822656 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 127178 (mod 262144): B = 75013025554 (mod 154618822656), clock 34, endpoint 1691606774 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨75013025554, 154618822656⟩, 34, [], 34⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75013025554 154618822656 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 127190 (mod 262144): B = 75020103442 (mod 154618822656), clock 34, endpoint 5075299154 + 10460353203 z. -/
def route734 : Chain :=
  ⟨⟨75020103442, 154618822656⟩, 34, [], 34⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75020103442 154618822656 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 127525 (mod 262144): B = 75217694482 (mod 154618822656), clock 34, endpoint 188469137 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨75217694482, 154618822656⟩, 34, [], 34⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75217694482 154618822656 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 127544 (mod 262144): B = 75228901138 (mod 154618822656), clock 34, endpoint 188497217 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨75228901138, 154618822656⟩, 34, [], 34⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75228901138 154618822656 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 127691 (mod 262144): B = 75315605266 (mod 154618822656), clock 34, endpoint 188714468 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨75315605266, 154618822656⟩, 34, [], 34⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75315605266 154618822656 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 127813 (mod 262144): B = 75387563794 (mod 154618822656), clock 34, endpoint 566684309 + 1162261467 z. -/
def route738 : Chain :=
  ⟨⟨75387563794, 154618822656⟩, 34, [], 34⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75387563794 154618822656 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 127978 (mod 262144): B = 75484884754 (mod 154618822656), clock 34, endpoint 567415865 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨75484884754, 154618822656⟩, 34, [], 34⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75484884754 154618822656 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 128022 (mod 262144): B = 75510837010 (mod 154618822656), clock 34, endpoint 5108498516 + 10460353203 z. -/
def route740 : Chain :=
  ⟨⟨75510837010, 154618822656⟩, 34, [], 34⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75510837010 154618822656 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 128082 (mod 262144): B = 75546226450 (mod 154618822656), clock 34, endpoint 137994102920 + 282429536481 z. -/
def route741 : Chain :=
  ⟨⟨75546226450, 154618822656⟩, 34, [], 34⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75546226450 154618822656 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 128200 (mod 262144): B = 75615825682 (mod 154618822656), clock 34, endpoint 189466715 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨75615825682, 154618822656⟩, 34, [], 34⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75615825682 154618822656 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 128555 (mod 262144): B = 75825213202 (mod 154618822656), clock 34, endpoint 569974097 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨75825213202, 154618822656⟩, 34, [], 34⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75825213202 154618822656 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 128774 (mod 262144): B = 75954384658 (mod 154618822656), clock 34, endpoint 570945071 + 1162261467 z. -/
def route744 : Chain :=
  ⟨⟨75954384658, 154618822656⟩, 34, [], 34⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75954384658 154618822656 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 129045 (mod 262144): B = 76114226962 (mod 154618822656), clock 34, endpoint 572146598 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨76114226962, 154618822656⟩, 34, [], 34⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76114226962 154618822656 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 129052 (mod 262144): B = 76118355730 (mod 154618822656), clock 34, endpoint 190725878 + 387420489 z. -/
def route746 : Chain :=
  ⟨⟨76118355730, 154618822656⟩, 34, [], 34⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76118355730 154618822656 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 129504 (mod 262144): B = 76384956178 (mod 154618822656), clock 34, endpoint 191393885 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨76384956178, 154618822656⟩, 34, [], 34⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76384956178 154618822656 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 129666 (mod 262144): B = 76480507666 (mod 154618822656), clock 34, endpoint 1724699729 + 3486784401 z. -/
def route748 : Chain :=
  ⟨⟨76480507666, 154618822656⟩, 34, [], 34⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76480507666 154618822656 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 129678 (mod 262144): B = 76487585554 (mod 154618822656), clock 34, endpoint 5174578019 + 10460353203 z. -/
def route749 : Chain :=
  ⟨⟨76487585554, 154618822656⟩, 34, [], 34⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76487585554 154618822656 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 129989 (mod 262144): B = 76671020818 (mod 154618822656), clock 34, endpoint 192110663 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨76671020818, 154618822656⟩, 34, [], 34⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76671020818 154618822656 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 130008 (mod 262144): B = 76682227474 (mod 154618822656), clock 34, endpoint 192138743 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨76682227474, 154618822656⟩, 34, [], 34⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76682227474 154618822656 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 130013 (mod 262144): B = 76685176594 (mod 154618822656), clock 34, endpoint 192146132 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨76685176594, 154618822656⟩, 34, [], 34⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76685176594 154618822656 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 130143 (mod 262144): B = 76761853714 (mod 154618822656), clock 34, endpoint 64112753 + 129140163 z. -/
def route753 : Chain :=
  ⟨⟨76761853714, 154618822656⟩, 34, [], 34⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76761853714 154618822656 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 130460 (mod 262144): B = 76948827922 (mod 154618822656), clock 34, endpoint 192806750 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨76948827922, 154618822656⟩, 34, [], 34⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76948827922 154618822656 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 130466 (mod 262144): B = 76952366866 (mod 154618822656), clock 34, endpoint 578446850 + 1162261467 z. -/
def route755 : Chain :=
  ⟨⟨76952366866, 154618822656⟩, 34, [], 34⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76952366866 154618822656 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 130595 (mod 262144): B = 77028454162 (mod 154618822656), clock 34, endpoint 64335422 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨77028454162, 154618822656⟩, 34, [], 34⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77028454162 154618822656 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 130652 (mod 262144): B = 77062074130 (mod 154618822656), clock 34, endpoint 64363502 + 129140163 z. -/
def route757 : Chain :=
  ⟨⟨77062074130, 154618822656⟩, 34, [], 34⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77062074130 154618822656 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 130772 (mod 262144): B = 77132853010 (mod 154618822656), clock 34, endpoint 579803555 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨77132853010, 154618822656⟩, 34, [], 34⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77132853010 154618822656 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 130774 (mod 262144): B = 77134032658 (mod 154618822656), clock 34, endpoint 1739437265 + 3486784401 z. -/
def route759 : Chain :=
  ⟨⟨77134032658, 154618822656⟩, 34, [], 34⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77134032658 154618822656 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 131007 (mod 262144): B = 77271461650 (mod 154618822656), clock 34, endpoint 193615157 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨77271461650, 154618822656⟩, 34, [], 34⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77271461650 154618822656 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 131031 (mod 262144): B = 77285617426 (mod 154618822656), clock 34, endpoint 193650626 + 387420489 z. -/
def route761 : Chain :=
  ⟨⟨77285617426, 154618822656⟩, 34, [], 34⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77285617426 154618822656 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 131275 (mod 262144): B = 77429534482 (mod 154618822656), clock 34, endpoint 64670411 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨77429534482, 154618822656⟩, 34, [], 34⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77429534482 154618822656 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 132380 (mod 262144): B = 78081290002 (mod 154618822656), clock 34, endpoint 5282396147 + 10460353203 z. -/
def route763 : Chain :=
  ⟨⟨78081290002, 154618822656⟩, 34, [], 34⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78081290002 154618822656 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 132456 (mod 262144): B = 78126116626 (mod 154618822656), clock 34, endpoint 587269865 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨78126116626, 154618822656⟩, 34, [], 34⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78126116626 154618822656 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 132631 (mod 262144): B = 78229335826 (mod 154618822656), clock 34, endpoint 65338418 + 129140163 z. -/
def route765 : Chain :=
  ⟨⟨78229335826, 154618822656⟩, 34, [], 34⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78229335826 154618822656 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 132720 (mod 262144): B = 78281830162 (mod 154618822656), clock 34, endpoint 1765321067 + 3486784401 z. -/
def route766 : Chain :=
  ⟨⟨78281830162, 154618822656⟩, 34, [], 34⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78281830162 154618822656 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 132751 (mod 262144): B = 78300114706 (mod 154618822656), clock 34, endpoint 588577799 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨78300114706, 154618822656⟩, 34, [], 34⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78300114706 154618822656 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 132778 (mod 262144): B = 78316039954 (mod 154618822656), clock 34, endpoint 588697508 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨78316039954, 154618822656⟩, 34, [], 34⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78316039954 154618822656 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 132782 (mod 262144): B = 78318399250 (mod 154618822656), clock 34, endpoint 1766145728 + 3486784401 z. -/
def route769 : Chain :=
  ⟨⟨78318399250, 154618822656⟩, 34, [], 34⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78318399250 154618822656 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 132874 (mod 262144): B = 78372663058 (mod 154618822656), clock 34, endpoint 1767369422 + 3486784401 z. -/
def route770 : Chain :=
  ⟨⟨78372663058, 154618822656⟩, 34, [], 34⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78372663058 154618822656 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 132965 (mod 262144): B = 78426337042 (mod 154618822656), clock 34, endpoint 589526606 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨78426337042, 154618822656⟩, 34, [], 34⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78426337042 154618822656 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 133029 (mod 262144): B = 78464085778 (mod 154618822656), clock 34, endpoint 196603454 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨78464085778, 154618822656⟩, 34, [], 34⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78464085778 154618822656 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 133324 (mod 262144): B = 78638083858 (mod 154618822656), clock 34, endpoint 197039432 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨78638083858, 154618822656⟩, 34, [], 34⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78638083858 154618822656 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 133706 (mod 262144): B = 78863396626 (mod 154618822656), clock 34, endpoint 1778435876 + 3486784401 z. -/
def route774 : Chain :=
  ⟨⟨78863396626, 154618822656⟩, 34, [], 34⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78863396626 154618822656 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 133947 (mod 262144): B = 79005544210 (mod 154618822656), clock 34, endpoint 197960159 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨79005544210, 154618822656⟩, 34, [], 34⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79005544210 154618822656 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 134078 (mod 262144): B = 79082811154 (mod 154618822656), clock 34, endpoint 594461288 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨79082811154, 154618822656⟩, 34, [], 34⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79082811154 154618822656 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 134135 (mod 262144): B = 79116431122 (mod 154618822656), clock 34, endpoint 594714008 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨79116431122, 154618822656⟩, 34, [], 34⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79116431122 154618822656 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 134591 (mod 262144): B = 79385390866 (mod 154618822656), clock 34, endpoint 66303974 + 129140163 z. -/
def route778 : Chain :=
  ⟨⟨79385390866, 154618822656⟩, 34, [], 34⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79385390866 154618822656 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 134699 (mod 262144): B = 79449091858 (mod 154618822656), clock 34, endpoint 1791643799 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨79449091858, 154618822656⟩, 34, [], 34⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79449091858 154618822656 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 134830 (mod 262144): B = 79526358802 (mod 154618822656), clock 34, endpoint 5380158692 + 10460353203 z. -/
def route780 : Chain :=
  ⟨⟨79526358802, 154618822656⟩, 34, [], 34⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79526358802 154618822656 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 134965 (mod 262144): B = 79605985042 (mod 154618822656), clock 34, endpoint 199464653 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨79605985042, 154618822656⟩, 34, [], 34⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79605985042 154618822656 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 135008 (mod 262144): B = 79631347474 (mod 154618822656), clock 34, endpoint 199528202 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨79631347474, 154618822656⟩, 34, [], 34⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79631347474 154618822656 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 135266 (mod 262144): B = 79783522066 (mod 154618822656), clock 34, endpoint 599728493 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨79783522066, 154618822656⟩, 34, [], 34⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79783522066 154618822656 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 135320 (mod 262144): B = 79815372562 (mod 154618822656), clock 34, endpoint 48597400811 + 94143178827 z. -/
def route784 : Chain :=
  ⟨⟨79815372562, 154618822656⟩, 34, [], 34⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79815372562 154618822656 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 135362 (mod 262144): B = 79840145170 (mod 154618822656), clock 34, endpoint 1800462377 + 3486784401 z. -/
def route785 : Chain :=
  ⟨⟨79840145170, 154618822656⟩, 34, [], 34⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79840145170 154618822656 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 135630 (mod 262144): B = 79998218002 (mod 154618822656), clock 34, endpoint 1804027052 + 3486784401 z. -/
def route786 : Chain :=
  ⟨⟨79998218002, 154618822656⟩, 34, [], 34⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79998218002 154618822656 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 135695 (mod 262144): B = 80036556562 (mod 154618822656), clock 34, endpoint 1804891619 + 3486784401 z. -/
def route787 : Chain :=
  ⟨⟨80036556562, 154618822656⟩, 34, [], 34⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80036556562 154618822656 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 135869 (mod 262144): B = 80139185938 (mod 154618822656), clock 34, endpoint 200800667 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨80139185938, 154618822656⟩, 34, [], 34⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80139185938 154618822656 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 135943 (mod 262144): B = 80182832914 (mod 154618822656), clock 34, endpoint 5424570830 + 10460353203 z. -/
def route789 : Chain :=
  ⟨⟨80182832914, 154618822656⟩, 34, [], 34⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80182832914 154618822656 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 136194 (mod 262144): B = 80330878738 (mod 154618822656), clock 34, endpoint 1811528831 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨80330878738, 154618822656⟩, 34, [], 34⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80330878738 154618822656 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 136302 (mod 262144): B = 80394579730 (mod 154618822656), clock 34, endpoint 201440594 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨80394579730, 154618822656⟩, 34, [], 34⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80394579730 154618822656 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 137099 (mod 262144): B = 80864669458 (mod 154618822656), clock 34, endpoint 607855421 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨80864669458, 154618822656⟩, 34, [], 34⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80864669458 154618822656 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 137191 (mod 262144): B = 80918933266 (mod 154618822656), clock 34, endpoint 202754441 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨80918933266, 154618822656⟩, 34, [], 34⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80918933266 154618822656 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 137477 (mod 262144): B = 81087622930 (mod 154618822656), clock 34, endpoint 203177117 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨81087622930, 154618822656⟩, 34, [], 34⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81087622930 154618822656 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 137584 (mod 262144): B = 81150734098 (mod 154618822656), clock 34, endpoint 610005755 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨81150734098, 154618822656⟩, 34, [], 34⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81150734098 154618822656 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 137607 (mod 262144): B = 81164300050 (mod 154618822656), clock 34, endpoint 67789748 + 129140163 z. -/
def route796 : Chain :=
  ⟨⟨81164300050, 154618822656⟩, 34, [], 34⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81164300050 154618822656 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 137620 (mod 262144): B = 81171967762 (mod 154618822656), clock 34, endpoint 1830496097 + 3486784401 z. -/
def route797 : Chain :=
  ⟨⟨81171967762, 154618822656⟩, 34, [], 34⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81171967762 154618822656 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 137791 (mod 262144): B = 81272827666 (mod 154618822656), clock 34, endpoint 203641175 + 387420489 z. -/
def route798 : Chain :=
  ⟨⟨81272827666, 154618822656⟩, 34, [], 34⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81272827666 154618822656 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 137903 (mod 262144): B = 81338887954 (mod 154618822656), clock 34, endpoint 611420096 + 1162261467 z. -/
def route799 : Chain :=
  ⟨⟨81338887954, 154618822656⟩, 34, [], 34⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81338887954 154618822656 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 137930 (mod 262144): B = 81354813202 (mod 154618822656), clock 34, endpoint 611539805 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨81354813202, 154618822656⟩, 34, [], 34⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81354813202 154618822656 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 138102 (mod 262144): B = 81456262930 (mod 154618822656), clock 34, endpoint 1836907190 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨81456262930, 154618822656⟩, 34, [], 34⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81456262930 154618822656 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 138198 (mod 262144): B = 81512886034 (mod 154618822656), clock 34, endpoint 612728030 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨81512886034, 154618822656⟩, 34, [], 34⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81512886034 154618822656 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 138471 (mod 262144): B = 81673907986 (mod 154618822656), clock 34, endpoint 204646142 + 387420489 z. -/
def route803 : Chain :=
  ⟨⟨81673907986, 154618822656⟩, 34, [], 34⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81673907986 154618822656 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 138514 (mod 262144): B = 81699270418 (mod 154618822656), clock 34, endpoint 204709691 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨81699270418, 154618822656⟩, 34, [], 34⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81699270418 154618822656 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 139090 (mod 262144): B = 82039009042 (mod 154618822656), clock 34, endpoint 1850048606 + 3486784401 z. -/
def route805 : Chain :=
  ⟨⟨82039009042, 154618822656⟩, 34, [], 34⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82039009042 154618822656 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 139354 (mod 262144): B = 82194722578 (mod 154618822656), clock 34, endpoint 617853359 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨82194722578, 154618822656⟩, 34, [], 34⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82194722578 154618822656 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 139468 (mod 262144): B = 82261962514 (mod 154618822656), clock 34, endpoint 618358799 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨82261962514, 154618822656⟩, 34, [], 34⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82261962514 154618822656 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 140253 (mod 262144): B = 82724974354 (mod 154618822656), clock 34, endpoint 621839234 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨82724974354, 154618822656⟩, 34, [], 34⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82724974354 154618822656 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 140412 (mod 262144): B = 82818756370 (mod 154618822656), clock 34, endpoint 207514730 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨82818756370, 154618822656⟩, 34, [], 34⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82818756370 154618822656 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 140418 (mod 262144): B = 82822295314 (mod 154618822656), clock 34, endpoint 622570790 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨82822295314, 154618822656⟩, 34, [], 34⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82822295314 154618822656 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 140475 (mod 262144): B = 82855915282 (mod 154618822656), clock 34, endpoint 69202613 + 129140163 z. -/
def route811 : Chain :=
  ⟨⟨82855915282, 154618822656⟩, 34, [], 34⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82855915282 154618822656 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 140908 (mod 262144): B = 83111309074 (mod 154618822656), clock 34, endpoint 624743291 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨83111309074, 154618822656⟩, 34, [], 34⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83111309074 154618822656 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 140959 (mod 262144): B = 83141390098 (mod 154618822656), clock 34, endpoint 208323137 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨83141390098, 154618822656⟩, 34, [], 34⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83141390098 154618822656 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 141151 (mod 262144): B = 83254636306 (mod 154618822656), clock 34, endpoint 69535631 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨83254636306, 154618822656⟩, 34, [], 34⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83254636306 154618822656 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 141806 (mod 262144): B = 83640971026 (mod 154618822656), clock 34, endpoint 209574911 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨83640971026, 154618822656⟩, 34, [], 34⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83640971026 154618822656 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 141823 (mod 262144): B = 83650998034 (mod 154618822656), clock 34, endpoint 5659200938 + 10460353203 z. -/
def route816 : Chain :=
  ⟨⟨83650998034, 154618822656⟩, 34, [], 34⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83650998034 154618822656 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 142055 (mod 262144): B = 83787837202 (mod 154618822656), clock 34, endpoint 69980969 + 129140163 z. -/
def route817 : Chain :=
  ⟨⟨83787837202, 154618822656⟩, 34, [], 34⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83787837202 154618822656 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 142167 (mod 262144): B = 83853897490 (mod 154618822656), clock 34, endpoint 210108431 + 387420489 z. -/
def route818 : Chain :=
  ⟨⟨83853897490, 154618822656⟩, 34, [], 34⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83853897490 154618822656 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 142446 (mod 262144): B = 84018458386 (mod 154618822656), clock 34, endpoint 631562285 + 1162261467 z. -/
def route819 : Chain :=
  ⟨⟨84018458386, 154618822656⟩, 34, [], 34⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84018458386 154618822656 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 142499 (mod 262144): B = 84049719058 (mod 154618822656), clock 34, endpoint 210599090 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨84049719058, 154618822656⟩, 34, [], 34⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84049719058 154618822656 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 142640 (mod 262144): B = 84132884242 (mod 154618822656), clock 34, endpoint 70269158 + 129140163 z. -/
def route821 : Chain :=
  ⟨⟨84132884242, 154618822656⟩, 34, [], 34⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84132884242 154618822656 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 142734 (mod 262144): B = 84188327698 (mod 154618822656), clock 34, endpoint 1898517548 + 3486784401 z. -/
def route822 : Chain :=
  ⟨⟨84188327698, 154618822656⟩, 34, [], 34⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84188327698 154618822656 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 143149 (mod 262144): B = 84433104658 (mod 154618822656), clock 34, endpoint 70519907 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨84433104658, 154618822656⟩, 34, [], 34⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84433104658 154618822656 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 143212 (mod 262144): B = 84470263570 (mod 154618822656), clock 34, endpoint 634958480 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨84470263570, 154618822656⟩, 34, [], 34⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84470263570 154618822656 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 143316 (mod 262144): B = 84531605266 (mod 154618822656), clock 34, endpoint 1906258745 + 3486784401 z. -/
def route825 : Chain :=
  ⟨⟨84531605266, 154618822656⟩, 34, [], 34⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84531605266 154618822656 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 143414 (mod 262144): B = 84589408018 (mod 154618822656), clock 34, endpoint 211951361 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨84589408018, 154618822656⟩, 34, [], 34⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84589408018 154618822656 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 143556 (mod 262144): B = 84673163026 (mod 154618822656), clock 34, endpoint 1909450991 + 3486784401 z. -/
def route827 : Chain :=
  ⟨⟨84673163026, 154618822656⟩, 34, [], 34⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84673163026 154618822656 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 143702 (mod 262144): B = 84759277330 (mod 154618822656), clock 34, endpoint 637130981 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨84759277330, 154618822656⟩, 34, [], 34⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84759277330 154618822656 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 143973 (mod 262144): B = 84919119634 (mod 154618822656), clock 34, endpoint 638332508 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨84919119634, 154618822656⟩, 34, [], 34⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84919119634 154618822656 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 144594 (mod 262144): B = 85285400338 (mod 154618822656), clock 34, endpoint 1923257459 + 3486784401 z. -/
def route830 : Chain :=
  ⟨⟨85285400338, 154618822656⟩, 34, [], 34⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85285400338 154618822656 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 144720 (mod 262144): B = 85359718162 (mod 154618822656), clock 34, endpoint 641644463 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨85359718162, 154618822656⟩, 34, [], 34⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85359718162 154618822656 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 144746 (mod 262144): B = 85375053586 (mod 154618822656), clock 34, endpoint 213919913 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨85375053586, 154618822656⟩, 34, [], 34⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85375053586 154618822656 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 144782 (mod 262144): B = 85396287250 (mod 154618822656), clock 34, endpoint 5777274152 + 10460353203 z. -/
def route833 : Chain :=
  ⟨⟨85396287250, 154618822656⟩, 34, [], 34⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85396287250 154618822656 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 144917 (mod 262144): B = 85475913490 (mod 154618822656), clock 34, endpoint 214172633 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨85475913490, 154618822656⟩, 34, [], 34⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85475913490 154618822656 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 144941 (mod 262144): B = 85490069266 (mod 154618822656), clock 34, endpoint 214208102 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨85490069266, 154618822656⟩, 34, [], 34⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85490069266 154618822656 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 145084 (mod 262144): B = 85574414098 (mod 154618822656), clock 34, endpoint 1929774962 + 3486784401 z. -/
def route836 : Chain :=
  ⟨⟨85574414098, 154618822656⟩, 34, [], 34⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85574414098 154618822656 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 145172 (mod 262144): B = 85626318610 (mod 154618822656), clock 34, endpoint 643648484 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨85626318610, 154618822656⟩, 34, [], 34⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85626318610 154618822656 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 145483 (mod 262144): B = 85809753874 (mod 154618822656), clock 34, endpoint 215009120 + 387420489 z. -/
def route838 : Chain :=
  ⟨⟨85809753874, 154618822656⟩, 34, [], 34⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85809753874 154618822656 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 145551 (mod 262144): B = 85849861906 (mod 154618822656), clock 34, endpoint 645328847 + 1162261467 z. -/
def route839 : Chain :=
  ⟨⟨85849861906, 154618822656⟩, 34, [], 34⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85849861906 154618822656 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 145582 (mod 262144): B = 85868146450 (mod 154618822656), clock 34, endpoint 1936398872 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨85868146450, 154618822656⟩, 34, [], 34⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85868146450 154618822656 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 145708 (mod 262144): B = 85942464274 (mod 154618822656), clock 34, endpoint 646024934 + 1162261467 z. -/
def route841 : Chain :=
  ⟨⟨85942464274, 154618822656⟩, 34, [], 34⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85942464274 154618822656 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 145850 (mod 262144): B = 86026219282 (mod 154618822656), clock 34, endpoint 1939963547 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨86026219282, 154618822656⟩, 34, [], 34⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86026219282 154618822656 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 145949 (mod 262144): B = 86084611858 (mod 154618822656), clock 34, endpoint 647093450 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨86084611858, 154618822656⟩, 34, [], 34⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86084611858 154618822656 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 146298 (mod 262144): B = 86290460434 (mod 154618822656), clock 34, endpoint 5837767220 + 10460353203 z. -/
def route844 : Chain :=
  ⟨⟨86290460434, 154618822656⟩, 34, [], 34⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86290460434 154618822656 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 146896 (mod 262144): B = 86643175186 (mod 154618822656), clock 34, endpoint 217097381 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨86643175186, 154618822656⟩, 34, [], 34⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86643175186 154618822656 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 147107 (mod 262144): B = 86767628050 (mod 154618822656), clock 34, endpoint 72469739 + 129140163 z. -/
def route846 : Chain :=
  ⟨⟨86767628050, 154618822656⟩, 34, [], 34⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86767628050 154618822656 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 147234 (mod 262144): B = 86842535698 (mod 154618822656), clock 34, endpoint 217596908 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨86842535698, 154618822656⟩, 34, [], 34⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86842535698 154618822656 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 147272 (mod 262144): B = 86864949010 (mod 154618822656), clock 34, endpoint 217653068 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨86864949010, 154618822656⟩, 34, [], 34⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86864949010 154618822656 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 147855 (mod 262144): B = 87208816402 (mod 154618822656), clock 34, endpoint 655544036 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨87208816402, 154618822656⟩, 34, [], 34⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87208816402 154618822656 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 148196 (mod 262144): B = 87409946386 (mod 154618822656), clock 34, endpoint 657055919 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨87409946386, 154618822656⟩, 34, [], 34⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87409946386 154618822656 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 148252 (mod 262144): B = 87442976530 (mod 154618822656), clock 34, endpoint 219101402 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨87442976530, 154618822656⟩, 34, [], 34⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87442976530 154618822656 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 148423 (mod 262144): B = 87543836434 (mod 154618822656), clock 34, endpoint 219354122 + 387420489 z. -/
def route852 : Chain :=
  ⟨⟨87543836434, 154618822656⟩, 34, [], 34⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87543836434 154618822656 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 148532 (mod 262144): B = 87608127250 (mod 154618822656), clock 34, endpoint 1975636901 + 3486784401 z. -/
def route853 : Chain :=
  ⟨⟨87608127250, 154618822656⟩, 34, [], 34⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87608127250 154618822656 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 148909 (mod 262144): B = 87830490898 (mod 154618822656), clock 34, endpoint 660217130 + 1162261467 z. -/
def route854 : Chain :=
  ⟨⟨87830490898, 154618822656⟩, 34, [], 34⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87830490898 154618822656 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 148918 (mod 262144): B = 87835799314 (mod 154618822656), clock 34, endpoint 220085678 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨87835799314, 154618822656⟩, 34, [], 34⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87835799314 154618822656 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 148956 (mod 262144): B = 87858212626 (mod 154618822656), clock 34, endpoint 220141838 + 387420489 z. -/
def route856 : Chain :=
  ⟨⟨87858212626, 154618822656⟩, 34, [], 34⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87858212626 154618822656 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 149067 (mod 262144): B = 87923683090 (mod 154618822656), clock 34, endpoint 73435295 + 129140163 z. -/
def route857 : Chain :=
  ⟨⟨87923683090, 154618822656⟩, 34, [], 34⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87923683090 154618822656 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 149199 (mod 262144): B = 88001539858 (mod 154618822656), clock 34, endpoint 1984508687 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨88001539858, 154618822656⟩, 34, [], 34⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88001539858 154618822656 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 149364 (mod 262144): B = 88098860818 (mod 154618822656), clock 34, endpoint 17880330197 + 31381059609 z. -/
def route859 : Chain :=
  ⟨⟨88098860818, 154618822656⟩, 34, [], 34⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88098860818 154618822656 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 149515 (mod 262144): B = 88187924242 (mod 154618822656), clock 34, endpoint 662903939 + 1162261467 z. -/
def route860 : Chain :=
  ⟨⟨88187924242, 154618822656⟩, 34, [], 34⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88187924242 154618822656 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 149917 (mod 262144): B = 88425033490 (mod 154618822656), clock 34, endpoint 221562092 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨88425033490, 154618822656⟩, 34, [], 34⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88425033490 154618822656 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 149936 (mod 262144): B = 88436240146 (mod 154618822656), clock 34, endpoint 221590172 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨88436240146, 154618822656⟩, 34, [], 34⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88436240146 154618822656 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 150058 (mod 262144): B = 88508198674 (mod 154618822656), clock 34, endpoint 1995934268 + 3486784401 z. -/
def route863 : Chain :=
  ⟨⟨88508198674, 154618822656⟩, 34, [], 34⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88508198674 154618822656 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 150416 (mod 262144): B = 88719355666 (mod 154618822656), clock 34, endpoint 666898679 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨88719355666, 154618822656⟩, 34, [], 34⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88719355666 154618822656 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 150445 (mod 262144): B = 88736460562 (mod 154618822656), clock 34, endpoint 222342419 + 387420489 z. -/
def route865 : Chain :=
  ⟨⟨88736460562, 154618822656⟩, 34, [], 34⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88736460562 154618822656 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 150527 (mod 262144): B = 88784826130 (mod 154618822656), clock 34, endpoint 667390817 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨88784826130, 154618822656⟩, 34, [], 34⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88784826130 154618822656 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 150676 (mod 262144): B = 88872709906 (mod 154618822656), clock 34, endpoint 668051435 + 1162261467 z. -/
def route867 : Chain :=
  ⟨⟨88872709906, 154618822656⟩, 34, [], 34⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88872709906 154618822656 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 150724 (mod 262144): B = 88901021458 (mod 154618822656), clock 34, endpoint 2004792752 + 3486784401 z. -/
def route868 : Chain :=
  ⟨⟨88901021458, 154618822656⟩, 34, [], 34⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88901021458 154618822656 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 150826 (mod 262144): B = 88961183506 (mod 154618822656), clock 34, endpoint 2006149457 + 3486784401 z. -/
def route869 : Chain :=
  ⟨⟨88961183506, 154618822656⟩, 34, [], 34⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88961183506 154618822656 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 151020 (mod 262144): B = 89075609362 (mod 154618822656), clock 34, endpoint 2008729856 + 3486784401 z. -/
def route870 : Chain :=
  ⟨⟨89075609362, 154618822656⟩, 34, [], 34⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89075609362 154618822656 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 151122 (mod 262144): B = 89135771410 (mod 154618822656), clock 34, endpoint 2010086561 + 3486784401 z. -/
def route871 : Chain :=
  ⟨⟨89135771410, 154618822656⟩, 34, [], 34⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89135771410 154618822656 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 151896 (mod 262144): B = 89592295186 (mod 154618822656), clock 34, endpoint 224486840 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨89592295186, 154618822656⟩, 34, [], 34⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89592295186 154618822656 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 151915 (mod 262144): B = 89603501842 (mod 154618822656), clock 34, endpoint 224514920 + 387420489 z. -/
def route873 : Chain :=
  ⟨⟨89603501842, 154618822656⟩, 34, [], 34⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89603501842 154618822656 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 152184 (mod 262144): B = 89762164498 (mod 154618822656), clock 34, endpoint 674737418 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨89762164498, 154618822656⟩, 34, [], 34⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89762164498 154618822656 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 152381 (mod 262144): B = 89878359826 (mod 154618822656), clock 34, endpoint 225203618 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨89878359826, 154618822656⟩, 34, [], 34⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89878359826 154618822656 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 152535 (mod 262144): B = 89969192722 (mod 154618822656), clock 34, endpoint 75143738 + 129140163 z. -/
def route876 : Chain :=
  ⟨⟨89969192722, 154618822656⟩, 34, [], 34⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89969192722 154618822656 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 152546 (mod 262144): B = 89975680786 (mod 154618822656), clock 34, endpoint 2029027223 + 3486784401 z. -/
def route877 : Chain :=
  ⟨⟨89975680786, 154618822656⟩, 34, [], 34⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89975680786 154618822656 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 152548 (mod 262144): B = 89976860434 (mod 154618822656), clock 34, endpoint 2029053827 + 3486784401 z. -/
def route878 : Chain :=
  ⟨⟨89976860434, 154618822656⟩, 34, [], 34⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89976860434 154618822656 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 152831 (mod 262144): B = 90143780626 (mod 154618822656), clock 34, endpoint 677606006 + 1162261467 z. -/
def route879 : Chain :=
  ⟨⟨90143780626, 154618822656⟩, 34, [], 34⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90143780626 154618822656 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 152876 (mod 262144): B = 90170322706 (mod 154618822656), clock 34, endpoint 225935174 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨90170322706, 154618822656⟩, 34, [], 34⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90170322706 154618822656 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 153164 (mod 262144): B = 90340192018 (mod 154618822656), clock 34, endpoint 679082420 + 1162261467 z. -/
def route881 : Chain :=
  ⟨⟨90340192018, 154618822656⟩, 34, [], 34⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90340192018 154618822656 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 153172 (mod 262144): B = 90344910610 (mod 154618822656), clock 34, endpoint 679117889 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨90344910610, 154618822656⟩, 34, [], 34⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90344910610 154618822656 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 153268 (mod 262144): B = 90401533714 (mod 154618822656), clock 34, endpoint 2038630565 + 3486784401 z. -/
def route883 : Chain :=
  ⟨⟨90401533714, 154618822656⟩, 34, [], 34⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90401533714 154618822656 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 153314 (mod 262144): B = 90428665618 (mod 154618822656), clock 34, endpoint 2039242412 + 3486784401 z. -/
def route884 : Chain :=
  ⟨⟨90428665618, 154618822656⟩, 34, [], 34⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90428665618 154618822656 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 153413 (mod 262144): B = 90487058194 (mod 154618822656), clock 34, endpoint 680186405 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨90487058194, 154618822656⟩, 34, [], 34⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90487058194 154618822656 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 153416 (mod 262144): B = 90488827666 (mod 154618822656), clock 34, endpoint 680199707 + 1162261467 z. -/
def route886 : Chain :=
  ⟨⟨90488827666, 154618822656⟩, 34, [], 34⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90488827666 154618822656 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 153423 (mod 262144): B = 90492956434 (mod 154618822656), clock 34, endpoint 226743581 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨90492956434, 154618822656⟩, 34, [], 34⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90492956434 154618822656 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 153719 (mod 262144): B = 90667544338 (mod 154618822656), clock 34, endpoint 681543110 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨90667544338, 154618822656⟩, 34, [], 34⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90667544338 154618822656 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 153951 (mod 262144): B = 90804383506 (mod 154618822656), clock 34, endpoint 227523908 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨90804383506, 154618822656⟩, 34, [], 34⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90804383506 154618822656 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 154039 (mod 262144): B = 90856288018 (mod 154618822656), clock 34, endpoint 682961888 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨90856288018, 154618822656⟩, 34, [], 34⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90856288018 154618822656 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 154119 (mod 262144): B = 90903473938 (mod 154618822656), clock 34, endpoint 75924065 + 129140163 z. -/
def route891 : Chain :=
  ⟨⟨90903473938, 154618822656⟩, 34, [], 34⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90903473938 154618822656 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 154360 (mod 262144): B = 91045621522 (mod 154618822656), clock 34, endpoint 228128366 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨91045621522, 154618822656⟩, 34, [], 34⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91045621522 154618822656 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 154382 (mod 262144): B = 91058597650 (mod 154618822656), clock 34, endpoint 6160343726 + 10460353203 z. -/
def route893 : Chain :=
  ⟨⟨91058597650, 154618822656⟩, 34, [], 34⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91058597650 154618822656 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 154384 (mod 262144): B = 91059777298 (mod 154618822656), clock 34, endpoint 228163835 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨91059777298, 154618822656⟩, 34, [], 34⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91059777298 154618822656 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 154396 (mod 262144): B = 91066855186 (mod 154618822656), clock 34, endpoint 684544709 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨91066855186, 154618822656⟩, 34, [], 34⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91066855186 154618822656 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 155189 (mod 262144): B = 91534585618 (mod 154618822656), clock 34, endpoint 688060613 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨91534585618, 154618822656⟩, 34, [], 34⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91534585618 154618822656 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 155346 (mod 262144): B = 91627187986 (mod 154618822656), clock 34, endpoint 688756700 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨91627187986, 154618822656⟩, 34, [], 34⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91627187986 154618822656 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 155364 (mod 262144): B = 91637804818 (mod 154618822656), clock 34, endpoint 229612169 + 387420489 z. -/
def route898 : Chain :=
  ⟨⟨91637804818, 154618822656⟩, 34, [], 34⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91637804818 154618822656 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 155421 (mod 262144): B = 91671424786 (mod 154618822656), clock 34, endpoint 229696409 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨91671424786, 154618822656⟩, 34, [], 34⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91671424786 154618822656 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 155599 (mod 262144): B = 91776413458 (mod 154618822656), clock 34, endpoint 2069635259 + 3486784401 z. -/
def route900 : Chain :=
  ⟨⟨91776413458, 154618822656⟩, 34, [], 34⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91776413458 154618822656 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 155623 (mod 262144): B = 91790569234 (mod 154618822656), clock 34, endpoint 689984831 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨91790569234, 154618822656⟩, 34, [], 34⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91790569234 154618822656 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 155660 (mod 262144): B = 91812392722 (mod 154618822656), clock 34, endpoint 690148874 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨91812392722, 154618822656⟩, 34, [], 34⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91812392722 154618822656 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 155700 (mod 262144): B = 91835985682 (mod 154618822656), clock 34, endpoint 2070978662 + 3486784401 z. -/
def route903 : Chain :=
  ⟨⟨91835985682, 154618822656⟩, 34, [], 34⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91835985682 154618822656 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 155756 (mod 262144): B = 91869015826 (mod 154618822656), clock 34, endpoint 2071723520 + 3486784401 z. -/
def route904 : Chain :=
  ⟨⟨91869015826, 154618822656⟩, 34, [], 34⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91869015826 154618822656 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 156246 (mod 262144): B = 92158029586 (mod 154618822656), clock 34, endpoint 2078241023 + 3486784401 z. -/
def route905 : Chain :=
  ⟨⟨92158029586, 154618822656⟩, 34, [], 34⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92158029586 154618822656 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 156250 (mod 262144): B = 92160388882 (mod 154618822656), clock 34, endpoint 6234882680 + 10460353203 z. -/
def route906 : Chain :=
  ⟨⟨92160388882, 154618822656⟩, 34, [], 34⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92160388882 154618822656 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 156751 (mod 262144): B = 92455890706 (mod 154618822656), clock 34, endpoint 6254874128 + 10460353203 z. -/
def route907 : Chain :=
  ⟨⟨92455890706, 154618822656⟩, 34, [], 34⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92455890706 154618822656 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 157336 (mod 262144): B = 92800937746 (mod 154618822656), clock 34, endpoint 697579715 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨92800937746, 154618822656⟩, 34, [], 34⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92800937746 154618822656 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 157381 (mod 262144): B = 92827479826 (mod 154618822656), clock 34, endpoint 232593077 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨92827479826, 154618822656⟩, 34, [], 34⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92827479826 154618822656 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 157400 (mod 262144): B = 92838686482 (mod 154618822656), clock 34, endpoint 232621157 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨92838686482, 154618822656⟩, 34, [], 34⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92838686482 154618822656 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 157443 (mod 262144): B = 92864048914 (mod 154618822656), clock 34, endpoint 77561570 + 129140163 z. -/
def route911 : Chain :=
  ⟨⟨92864048914, 154618822656⟩, 34, [], 34⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92864048914 154618822656 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 157885 (mod 262144): B = 93124751122 (mod 154618822656), clock 34, endpoint 233337935 + 387420489 z. -/
def route912 : Chain :=
  ⟨⟨93124751122, 154618822656⟩, 34, [], 34⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93124751122 154618822656 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 157997 (mod 262144): B = 93190811410 (mod 154618822656), clock 34, endpoint 700510376 + 1162261467 z. -/
def route913 : Chain :=
  ⟨⟨93190811410, 154618822656⟩, 34, [], 34⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93190811410 154618822656 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 158026 (mod 262144): B = 93207916306 (mod 154618822656), clock 34, endpoint 6305750552 + 10460353203 z. -/
def route914 : Chain :=
  ⟨⟨93207916306, 154618822656⟩, 34, [], 34⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93207916306 154618822656 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 158068 (mod 262144): B = 93232688914 (mod 154618822656), clock 34, endpoint 2102475494 + 3486784401 z. -/
def route915 : Chain :=
  ⟨⟨93232688914, 154618822656⟩, 34, [], 34⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93232688914 154618822656 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 158077 (mod 262144): B = 93237997330 (mod 154618822656), clock 34, endpoint 77873897 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨93237997330, 154618822656⟩, 34, [], 34⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93237997330 154618822656 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 158140 (mod 262144): B = 93275156242 (mod 154618822656), clock 34, endpoint 701144390 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨93275156242, 154618822656⟩, 34, [], 34⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93275156242 154618822656 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 158148 (mod 262144): B = 93279874834 (mod 154618822656), clock 34, endpoint 701179859 + 1162261467 z. -/
def route918 : Chain :=
  ⟨⟨93279874834, 154618822656⟩, 34, [], 34⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93279874834 154618822656 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 158188 (mod 262144): B = 93303467794 (mod 154618822656), clock 34, endpoint 2104071617 + 3486784401 z. -/
def route919 : Chain :=
  ⟨⟨93303467794, 154618822656⟩, 34, [], 34⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93303467794 154618822656 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 158318 (mod 262144): B = 93380144914 (mod 154618822656), clock 34, endpoint 233977862 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨93380144914, 154618822656⟩, 34, [], 34⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93380144914 154618822656 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 158638 (mod 262144): B = 93568888594 (mod 154618822656), clock 34, endpoint 703352360 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨93568888594, 154618822656⟩, 34, [], 34⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93568888594 154618822656 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 158981 (mod 262144): B = 93771198226 (mod 154618822656), clock 34, endpoint 78319235 + 129140163 z. -/
def route922 : Chain :=
  ⟨⟨93771198226, 154618822656⟩, 34, [], 34⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93771198226 154618822656 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 159066 (mod 262144): B = 93821333266 (mod 154618822656), clock 34, endpoint 19041749264 + 31381059609 z. -/
def route923 : Chain :=
  ⟨⟨93821333266, 154618822656⟩, 34, [], 34⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93821333266 154618822656 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 159336 (mod 262144): B = 93980585746 (mod 154618822656), clock 34, endpoint 235482356 + 387420489 z. -/
def route924 : Chain :=
  ⟨⟨93980585746, 154618822656⟩, 34, [], 34⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93980585746 154618822656 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 159547 (mod 262144): B = 94105038610 (mod 154618822656), clock 34, endpoint 78598064 + 129140163 z. -/
def route925 : Chain :=
  ⟨⟨94105038610, 154618822656⟩, 34, [], 34⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94105038610 154618822656 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 159869 (mod 262144): B = 94294961938 (mod 154618822656), clock 34, endpoint 236270072 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨94294961938, 154618822656⟩, 34, [], 34⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94294961938 154618822656 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 159927 (mod 262144): B = 94329171730 (mod 154618822656), clock 34, endpoint 78785264 + 129140163 z. -/
def route927 : Chain :=
  ⟨⟨94329171730, 154618822656⟩, 34, [], 34⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94329171730 154618822656 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 160012 (mod 262144): B = 94379306770 (mod 154618822656), clock 34, endpoint 2128332692 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨94379306770, 154618822656⟩, 34, [], 34⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94379306770 154618822656 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 160122 (mod 262144): B = 94444187410 (mod 154618822656), clock 34, endpoint 6389387408 + 10460353203 z. -/
def route929 : Chain :=
  ⟨⟨94444187410, 154618822656⟩, 34, [], 34⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94444187410 154618822656 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 160164 (mod 262144): B = 94468960018 (mod 154618822656), clock 34, endpoint 236706050 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨94468960018, 154618822656⟩, 34, [], 34⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94468960018 154618822656 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 160240 (mod 262144): B = 94513786642 (mod 154618822656), clock 34, endpoint 236818370 + 387420489 z. -/
def route931 : Chain :=
  ⟨⟨94513786642, 154618822656⟩, 34, [], 34⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94513786642 154618822656 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 160316 (mod 262144): B = 94558613266 (mod 154618822656), clock 34, endpoint 236930690 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨94558613266, 154618822656⟩, 34, [], 34⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94558613266 154618822656 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 160485 (mod 262144): B = 94658293522 (mod 154618822656), clock 34, endpoint 711541361 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨94658293522, 154618822656⟩, 34, [], 34⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94658293522 154618822656 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 160514 (mod 262144): B = 94675398418 (mod 154618822656), clock 34, endpoint 6405029417 + 10460353203 z. -/
def route934 : Chain :=
  ⟨⟨94675398418, 154618822656⟩, 34, [], 34⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94675398418 154618822656 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 160863 (mod 262144): B = 94881246994 (mod 154618822656), clock 34, endpoint 237739097 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨94881246994, 154618822656⟩, 34, [], 34⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94881246994 154618822656 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 161372 (mod 262144): B = 95181467410 (mod 154618822656), clock 34, endpoint 238491344 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨95181467410, 154618822656⟩, 34, [], 34⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95181467410 154618822656 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 161620 (mod 262144): B = 95327743762 (mod 154618822656), clock 34, endpoint 2149720742 + 3486784401 z. -/
def route937 : Chain :=
  ⟨⟨95327743762, 154618822656⟩, 34, [], 34⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95327743762 154618822656 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 161848 (mod 262144): B = 95462223634 (mod 154618822656), clock 34, endpoint 239194820 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨95462223634, 154618822656⟩, 34, [], 34⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95462223634 154618822656 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 162162 (mod 262144): B = 95647428370 (mod 154618822656), clock 34, endpoint 239658878 + 387420489 z. -/
def route939 : Chain :=
  ⟨⟨95647428370, 154618822656⟩, 34, [], 34⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95647428370 154618822656 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 162357 (mod 262144): B = 95762444050 (mod 154618822656), clock 34, endpoint 239947067 + 387420489 z. -/
def route940 : Chain :=
  ⟨⟨95762444050, 154618822656⟩, 34, [], 34⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95762444050 154618822656 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 162634 (mod 262144): B = 95925825298 (mod 154618822656), clock 34, endpoint 721069328 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨95925825298, 154618822656⟩, 34, [], 34⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95925825298 154618822656 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 162828 (mod 262144): B = 96040251154 (mod 154618822656), clock 34, endpoint 240643154 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨96040251154, 154618822656⟩, 34, [], 34⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96040251154 154618822656 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 162885 (mod 262144): B = 96073871122 (mod 154618822656), clock 34, endpoint 240727394 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨96073871122, 154618822656⟩, 34, [], 34⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96073871122 154618822656 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 163116 (mod 262144): B = 96210120466 (mod 154618822656), clock 34, endpoint 723206360 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨96210120466, 154618822656⟩, 34, [], 34⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96210120466 154618822656 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 163124 (mod 262144): B = 96214839058 (mod 154618822656), clock 34, endpoint 723241829 + 1162261467 z. -/
def route945 : Chain :=
  ⟨⟨96214839058, 154618822656⟩, 34, [], 34⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96214839058 154618822656 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 163180 (mod 262144): B = 96247869202 (mod 154618822656), clock 34, endpoint 241163372 + 387420489 z. -/
def route946 : Chain :=
  ⟨⟨96247869202, 154618822656⟩, 34, [], 34⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96247869202 154618822656 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 163278 (mod 262144): B = 96305671954 (mod 154618822656), clock 34, endpoint 2171773844 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨96305671954, 154618822656⟩, 34, [], 34⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96305671954 154618822656 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 163351 (mod 262144): B = 96348729106 (mod 154618822656), clock 34, endpoint 241416092 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨96348729106, 154618822656⟩, 34, [], 34⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96348729106 154618822656 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 163499 (mod 262144): B = 96436023058 (mod 154618822656), clock 34, endpoint 2174713373 + 3486784401 z. -/
def route949 : Chain :=
  ⟨⟨96436023058, 154618822656⟩, 34, [], 34⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96436023058 154618822656 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 163543 (mod 262144): B = 96461975314 (mod 154618822656), clock 34, endpoint 80566616 + 129140163 z. -/
def route950 : Chain :=
  ⟨⟨96461975314, 154618822656⟩, 34, [], 34⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96461975314 154618822656 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 163822 (mod 262144): B = 96626536210 (mod 154618822656), clock 34, endpoint 242112179 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨96626536210, 154618822656⟩, 34, [], 34⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96626536210 154618822656 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 164447 (mod 262144): B = 96995176210 (mod 154618822656), clock 34, endpoint 81011954 + 129140163 z. -/
def route952 : Chain :=
  ⟨⟨96995176210, 154618822656⟩, 34, [], 34⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96995176210 154618822656 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 164624 (mod 262144): B = 97099575058 (mod 154618822656), clock 34, endpoint 729892343 + 1162261467 z. -/
def route953 : Chain :=
  ⟨⟨97099575058, 154618822656⟩, 34, [], 34⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97099575058 154618822656 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 165122 (mod 262144): B = 97393307410 (mod 154618822656), clock 34, endpoint 732100313 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨97393307410, 154618822656⟩, 34, [], 34⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97393307410 154618822656 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 165251 (mod 262144): B = 97469394706 (mod 154618822656), clock 34, endpoint 27136010 + 43046721 z. -/
def route955 : Chain :=
  ⟨⟨97469394706, 154618822656⟩, 34, [], 34⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97469394706 154618822656 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 165604 (mod 262144): B = 97677602578 (mod 154618822656), clock 34, endpoint 734237345 + 1162261467 z. -/
def route956 : Chain :=
  ⟨⟨97677602578, 154618822656⟩, 34, [], 34⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97677602578 154618822656 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 165612 (mod 262144): B = 97682321170 (mod 154618822656), clock 34, endpoint 734272814 + 1162261467 z. -/
def route957 : Chain :=
  ⟨⟨97682321170, 154618822656⟩, 34, [], 34⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97682321170 154618822656 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 166102 (mod 262144): B = 97971334930 (mod 154618822656), clock 34, endpoint 736445315 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨97971334930, 154618822656⟩, 34, [], 34⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97971334930 154618822656 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 166106 (mod 262144): B = 97973694226 (mod 154618822656), clock 34, endpoint 6628167443 + 10460353203 z. -/
def route959 : Chain :=
  ⟨⟨97973694226, 154618822656⟩, 34, [], 34⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97973694226 154618822656 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 166194 (mod 262144): B = 98025598738 (mod 154618822656), clock 34, endpoint 6631678919 + 10460353203 z. -/
def route960 : Chain :=
  ⟨⟨98025598738, 154618822656⟩, 34, [], 34⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98025598738 154618822656 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 166391 (mod 262144): B = 98141794066 (mod 154618822656), clock 34, endpoint 245908883 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨98141794066, 154618822656⟩, 34, [], 34⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98141794066 154618822656 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 166445 (mod 262144): B = 98173644562 (mod 154618822656), clock 34, endpoint 81996230 + 129140163 z. -/
def route962 : Chain :=
  ⟨⟨98173644562, 154618822656⟩, 34, [], 34⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98173644562 154618822656 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 167047 (mod 262144): B = 98528718610 (mod 154618822656), clock 34, endpoint 246878381 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨98528718610, 154618822656⟩, 34, [], 34⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98528718610 154618822656 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 167333 (mod 262144): B = 98697408274 (mod 154618822656), clock 34, endpoint 247301057 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨98697408274, 154618822656⟩, 34, [], 34⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98697408274 154618822656 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 167453 (mod 262144): B = 98768187154 (mod 154618822656), clock 34, endpoint 742435211 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨98768187154, 154618822656⟩, 34, [], 34⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98768187154 154618822656 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 167499 (mod 262144): B = 98795319058 (mod 154618822656), clock 34, endpoint 247546388 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨98795319058, 154618822656⟩, 34, [], 34⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98795319058 154618822656 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 167520 (mod 262144): B = 98807705362 (mod 154618822656), clock 34, endpoint 82525808 + 129140163 z. -/
def route967 : Chain :=
  ⟨⟨98807705362, 154618822656⟩, 34, [], 34⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98807705362 154618822656 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 167978 (mod 262144): B = 99077844754 (mod 154618822656), clock 34, endpoint 6702866012 + 10460353203 z. -/
def route968 : Chain :=
  ⟨⟨99077844754, 154618822656⟩, 34, [], 34⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99077844754 154618822656 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 168020 (mod 262144): B = 99102617362 (mod 154618822656), clock 34, endpoint 2234847314 + 3486784401 z. -/
def route969 : Chain :=
  ⟨⟨99102617362, 154618822656⟩, 34, [], 34⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99102617362 154618822656 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 168092 (mod 262144): B = 99145084690 (mod 154618822656), clock 34, endpoint 745268330 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨99145084690, 154618822656⟩, 34, [], 34⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99145084690 154618822656 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 168186 (mod 262144): B = 99200528146 (mod 154618822656), clock 34, endpoint 2237055284 + 3486784401 z. -/
def route971 : Chain :=
  ⟨⟨99200528146, 154618822656⟩, 34, [], 34⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99200528146 154618822656 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 168344 (mod 262144): B = 99293720338 (mod 154618822656), clock 34, endpoint 746385617 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨99293720338, 154618822656⟩, 34, [], 34⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99293720338 154618822656 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 168908 (mod 262144): B = 99626381074 (mod 154618822656), clock 34, endpoint 20219927636 + 31381059609 z. -/
def route973 : Chain :=
  ⟨⟨99626381074, 154618822656⟩, 34, [], 34⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99626381074 154618822656 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 168967 (mod 262144): B = 99661180690 (mod 154618822656), clock 34, endpoint 749147798 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨99661180690, 154618822656⟩, 34, [], 34⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99661180690 154618822656 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 169103 (mod 262144): B = 99741396754 (mod 154618822656), clock 34, endpoint 2249252327 + 3486784401 z. -/
def route975 : Chain :=
  ⟨⟨99741396754, 154618822656⟩, 34, [], 34⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99741396754 154618822656 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 169288 (mod 262144): B = 99850514194 (mod 154618822656), clock 34, endpoint 250190336 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨99850514194, 154618822656⟩, 34, [], 34⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99850514194 154618822656 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 169312 (mod 262144): B = 99864669970 (mod 154618822656), clock 34, endpoint 250225805 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨99864669970, 154618822656⟩, 34, [], 34⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99864669970 154618822656 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 169402 (mod 262144): B = 99917754130 (mod 154618822656), clock 34, endpoint 6759687998 + 10460353203 z. -/
def route978 : Chain :=
  ⟨⟨99917754130, 154618822656⟩, 34, [], 34⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99917754130 154618822656 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 169455 (mod 262144): B = 99949014802 (mod 154618822656), clock 34, endpoint 2253934289 + 3486784401 z. -/
def route979 : Chain :=
  ⟨⟨99949014802, 154618822656⟩, 34, [], 34⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99949014802 154618822656 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 169524 (mod 262144): B = 99989712658 (mod 154618822656), clock 34, endpoint 751617353 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨99989712658, 154618822656⟩, 34, [], 34⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99989712658 154618822656 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 169821 (mod 262144): B = 100164890386 (mod 154618822656), clock 34, endpoint 250978052 + 387420489 z. -/
def route981 : Chain :=
  ⟨⟨100164890386, 154618822656⟩, 34, [], 34⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100164890386 154618822656 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 170311 (mod 262144): B = 100453904146 (mod 154618822656), clock 34, endpoint 251702219 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨100453904146, 154618822656⟩, 34, [], 34⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100453904146 154618822656 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 170320 (mod 262144): B = 100459212562 (mod 154618822656), clock 34, endpoint 755146559 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨100459212562, 154618822656⟩, 34, [], 34⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100459212562 154618822656 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 170466 (mod 262144): B = 100545326866 (mod 154618822656), clock 34, endpoint 6802144877 + 10460353203 z. -/
def route984 : Chain :=
  ⟨⟨100545326866, 154618822656⟩, 34, [], 34⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100545326866 154618822656 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 170618 (mod 262144): B = 100634980114 (mod 154618822656), clock 34, endpoint 20424630431 + 31381059609 z. -/
def route985 : Chain :=
  ⟨⟨100634980114, 154618822656⟩, 34, [], 34⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100634980114 154618822656 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 170644 (mod 262144): B = 100650315538 (mod 154618822656), clock 34, endpoint 252194357 + 387420489 z. -/
def route986 : Chain :=
  ⟨⟨100650315538, 154618822656⟩, 34, [], 34⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100650315538 154618822656 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 170767 (mod 262144): B = 100722863890 (mod 154618822656), clock 34, endpoint 2271385235 + 3486784401 z. -/
def route987 : Chain :=
  ⟨⟨100722863890, 154618822656⟩, 34, [], 34⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100722863890 154618822656 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 171151 (mod 262144): B = 100949356306 (mod 154618822656), clock 34, endpoint 6829478489 + 10460353203 z. -/
def route988 : Chain :=
  ⟨⟨100949356306, 154618822656⟩, 34, [], 34⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100949356306 154618822656 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 171310 (mod 262144): B = 101043138322 (mod 154618822656), clock 34, endpoint 253178633 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨101043138322, 154618822656⟩, 34, [], 34⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101043138322 154618822656 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 171421 (mod 262144): B = 101108608786 (mod 154618822656), clock 34, endpoint 84447560 + 129140163 z. -/
def route990 : Chain :=
  ⟨⟨101108608786, 154618822656⟩, 34, [], 34⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101108608786 154618822656 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 171562 (mod 262144): B = 101191773970 (mod 154618822656), clock 34, endpoint 2281959551 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨101191773970, 154618822656⟩, 34, [], 34⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101191773970 154618822656 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 171819 (mod 262144): B = 101343358738 (mod 154618822656), clock 34, endpoint 253930880 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨101343358738, 154618822656⟩, 34, [], 34⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101343358738 154618822656 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 172154 (mod 262144): B = 101540949778 (mod 154618822656), clock 34, endpoint 2289833759 + 3486784401 z. -/
def route993 : Chain :=
  ⟨⟨101540949778, 154618822656⟩, 34, [], 34⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101540949778 154618822656 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 172309 (mod 262144): B = 101632372498 (mod 154618822656), clock 34, endpoint 254655047 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨101632372498, 154618822656⟩, 34, [], 34⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101632372498 154618822656 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 172597 (mod 262144): B = 101802241810 (mod 154618822656), clock 34, endpoint 765242039 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨101802241810, 154618822656⟩, 34, [], 34⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101802241810 154618822656 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 172623 (mod 262144): B = 101817577234 (mod 154618822656), clock 34, endpoint 255119105 + 387420489 z. -/
def route996 : Chain :=
  ⟨⟨101817577234, 154618822656⟩, 34, [], 34⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101817577234 154618822656 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 172837 (mod 262144): B = 101943799570 (mod 154618822656), clock 34, endpoint 255435374 + 387420489 z. -/
def route997 : Chain :=
  ⟨⟨101943799570, 154618822656⟩, 34, [], 34⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101943799570 154618822656 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 172900 (mod 262144): B = 101980958482 (mod 154618822656), clock 34, endpoint 766585442 + 1162261467 z. -/
def route998 : Chain :=
  ⟨⟨101980958482, 154618822656⟩, 34, [], 34⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101980958482 154618822656 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 172925 (mod 262144): B = 101995704082 (mod 154618822656), clock 34, endpoint 766696286 + 1162261467 z. -/
def route999 : Chain :=
  ⟨⟨101995704082, 154618822656⟩, 34, [], 34⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101995704082 154618822656 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 172996 (mod 262144): B = 102037581586 (mod 154618822656), clock 34, endpoint 2301033224 + 3486784401 z. -/
def route1000 : Chain :=
  ⟨⟨102037581586, 154618822656⟩, 34, [], 34⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102037581586 154618822656 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 173068 (mod 262144): B = 102080048914 (mod 154618822656), clock 34, endpoint 767330300 + 1162261467 z. -/
def route1001 : Chain :=
  ⟨⟨102080048914, 154618822656⟩, 34, [], 34⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102080048914 154618822656 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 173230 (mod 262144): B = 102175600402 (mod 154618822656), clock 34, endpoint 2304145664 + 3486784401 z. -/
def route1002 : Chain :=
  ⟨⟨102175600402, 154618822656⟩, 34, [], 34⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102175600402 154618822656 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 173280 (mod 262144): B = 102205091602 (mod 154618822656), clock 34, endpoint 768270239 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨102205091602, 154618822656⟩, 34, [], 34⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102205091602 154618822656 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 173566 (mod 262144): B = 102373781266 (mod 154618822656), clock 34, endpoint 769538270 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨102373781266, 154618822656⟩, 34, [], 34⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102373781266 154618822656 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 173742 (mod 262144): B = 102477590290 (mod 154618822656), clock 34, endpoint 770318597 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨102477590290, 154618822656⟩, 34, [], 34⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102477590290 154618822656 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 174004 (mod 262144): B = 102632124178 (mod 154618822656), clock 34, endpoint 2314440659 + 3486784401 z. -/
def route1006 : Chain :=
  ⟨⟨102632124178, 154618822656⟩, 34, [], 34⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102632124178 154618822656 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 174050 (mod 262144): B = 102659256082 (mod 154618822656), clock 34, endpoint 2315052506 + 3486784401 z. -/
def route1007 : Chain :=
  ⟨⟨102659256082, 154618822656⟩, 34, [], 34⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102659256082 154618822656 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 174079 (mod 262144): B = 102676360978 (mod 154618822656), clock 34, endpoint 2315438237 + 3486784401 z. -/
def route1008 : Chain :=
  ⟨⟨102676360978, 154618822656⟩, 34, [], 34⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102676360978 154618822656 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 174288 (mod 262144): B = 102799634194 (mod 154618822656), clock 34, endpoint 257579795 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨102799634194, 154618822656⟩, 34, [], 34⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102799634194 154618822656 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 174378 (mod 262144): B = 102852718354 (mod 154618822656), clock 34, endpoint 6958245728 + 10460353203 z. -/
def route1010 : Chain :=
  ⟨⟨102852718354, 154618822656⟩, 34, [], 34⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102852718354 154618822656 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 174550 (mod 262144): B = 102954168082 (mod 154618822656), clock 34, endpoint 2321703020 + 3486784401 z. -/
def route1011 : Chain :=
  ⟨⟨102954168082, 154618822656⟩, 34, [], 34⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102954168082 154618822656 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 174557 (mod 262144): B = 102958296850 (mod 154618822656), clock 34, endpoint 773932043 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨102958296850, 154618822656⟩, 34, [], 34⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102958296850 154618822656 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 174816 (mod 262144): B = 103111061266 (mod 154618822656), clock 34, endpoint 258360122 + 387420489 z. -/
def route1013 : Chain :=
  ⟨⟨103111061266, 154618822656⟩, 34, [], 34⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103111061266 154618822656 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 174917 (mod 262144): B = 103170633490 (mod 154618822656), clock 34, endpoint 775528166 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨103170633490, 154618822656⟩, 34, [], 34⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103170633490 154618822656 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 175118 (mod 262144): B = 103289188114 (mod 154618822656), clock 34, endpoint 6987774008 + 10460353203 z. -/
def route1015 : Chain :=
  ⟨⟨103289188114, 154618822656⟩, 34, [], 34⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103289188114 154618822656 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 175204 (mod 262144): B = 103339912978 (mod 154618822656), clock 34, endpoint 776800631 + 1162261467 z. -/
def route1016 : Chain :=
  ⟨⟨103339912978, 154618822656⟩, 34, [], 34⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103339912978 154618822656 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 175307 (mod 262144): B = 103400664850 (mod 154618822656), clock 34, endpoint 86361923 + 129140163 z. -/
def route1017 : Chain :=
  ⟨⟨103400664850, 154618822656⟩, 34, [], 34⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103400664850 154618822656 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 175878 (mod 262144): B = 103737454354 (mod 154618822656), clock 34, endpoint 779788928 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨103737454354, 154618822656⟩, 34, [], 34⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103737454354 154618822656 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 176054 (mod 262144): B = 103841263378 (mod 154618822656), clock 34, endpoint 780569255 + 1162261467 z. -/
def route1019 : Chain :=
  ⟨⟨103841263378, 154618822656⟩, 34, [], 34⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103841263378 154618822656 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 176267 (mod 262144): B = 103966895890 (mod 154618822656), clock 34, endpoint 260504543 + 387420489 z. -/
def route1020 : Chain :=
  ⟨⟨103966895890, 154618822656⟩, 34, [], 34⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103966895890 154618822656 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 176343 (mod 262144): B = 104011722514 (mod 154618822656), clock 34, endpoint 260616863 + 387420489 z. -/
def route1021 : Chain :=
  ⟨⟨104011722514, 154618822656⟩, 34, [], 34⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104011722514 154618822656 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 176543 (mod 262144): B = 104129687314 (mod 154618822656), clock 34, endpoint 2348211971 + 3486784401 z. -/
def route1022 : Chain :=
  ⟨⟨104129687314, 154618822656⟩, 34, [], 34⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104129687314 154618822656 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 176752 (mod 262144): B = 104252960530 (mod 154618822656), clock 34, endpoint 261221321 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨104252960530, 154618822656⟩, 34, [], 34⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104252960530 154618822656 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 176866 (mod 262144): B = 104320200466 (mod 154618822656), clock 34, endpoint 7057524593 + 10460353203 z. -/
def route1024 : Chain :=
  ⟨⟨104320200466, 154618822656⟩, 34, [], 34⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104320200466 154618822656 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 176986 (mod 262144): B = 104390979346 (mod 154618822656), clock 34, endpoint 7062312962 + 10460353203 z. -/
def route1025 : Chain :=
  ⟨⟨104390979346, 154618822656⟩, 34, [], 34⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104390979346 154618822656 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 177202 (mod 262144): B = 104518381330 (mod 154618822656), clock 34, endpoint 785659115 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨104518381330, 154618822656⟩, 34, [], 34⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104518381330 154618822656 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 177223 (mod 262144): B = 104530767634 (mod 154618822656), clock 34, endpoint 261917408 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨104530767634, 154618822656⟩, 34, [], 34⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104530767634 154618822656 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 177535 (mod 262144): B = 104714792722 (mod 154618822656), clock 34, endpoint 787135529 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨104714792722, 154618822656⟩, 34, [], 34⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104714792722 154618822656 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 177573 (mod 262144): B = 104737206034 (mod 154618822656), clock 34, endpoint 787304009 + 1162261467 z. -/
def route1029 : Chain :=
  ⟨⟨104737206034, 154618822656⟩, 34, [], 34⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104737206034 154618822656 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 177784 (mod 262144): B = 104861658898 (mod 154618822656), clock 34, endpoint 788239514 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨104861658898, 154618822656⟩, 34, [], 34⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104861658898 154618822656 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 177930 (mod 262144): B = 104947773202 (mod 154618822656), clock 34, endpoint 7099981472 + 10460353203 z. -/
def route1031 : Chain :=
  ⟨⟨104947773202, 154618822656⟩, 34, [], 34⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104947773202 154618822656 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 178203 (mod 262144): B = 105108795154 (mod 154618822656), clock 34, endpoint 263365742 + 387420489 z. -/
def route1032 : Chain :=
  ⟨⟨105108795154, 154618822656⟩, 34, [], 34⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105108795154 154618822656 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 178403 (mod 262144): B = 105226759954 (mod 154618822656), clock 34, endpoint 263661320 + 387420489 z. -/
def route1033 : Chain :=
  ⟨⟨105226759954, 154618822656⟩, 34, [], 34⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105226759954 154618822656 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 178731 (mod 262144): B = 105420222226 (mod 154618822656), clock 34, endpoint 264146069 + 387420489 z. -/
def route1034 : Chain :=
  ⟨⟨105420222226, 154618822656⟩, 34, [], 34⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105420222226 154618822656 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 178767 (mod 262144): B = 105441455890 (mod 154618822656), clock 34, endpoint 792597818 + 1162261467 z. -/
def route1035 : Chain :=
  ⟨⟨105441455890, 154618822656⟩, 34, [], 34⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105441455890 154618822656 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 178885 (mod 262144): B = 105511055122 (mod 154618822656), clock 34, endpoint 88124555 + 129140163 z. -/
def route1036 : Chain :=
  ⟨⟨105511055122, 154618822656⟩, 34, [], 34⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105511055122 154618822656 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 179276 (mod 262144): B = 105741676306 (mod 154618822656), clock 34, endpoint 794854559 + 1162261467 z. -/
def route1037 : Chain :=
  ⟨⟨105741676306, 154618822656⟩, 34, [], 34⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105741676306 154618822656 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 179407 (mod 262144): B = 105818943250 (mod 154618822656), clock 34, endpoint 2386306109 + 3486784401 z. -/
def route1038 : Chain :=
  ⟨⟨105818943250, 154618822656⟩, 34, [], 34⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105818943250 154618822656 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 179560 (mod 262144): B = 105909186322 (mod 154618822656), clock 34, endpoint 796113722 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨105909186322, 154618822656⟩, 34, [], 34⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105909186322 154618822656 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 179738 (mod 262144): B = 106014174994 (mod 154618822656), clock 34, endpoint 2390708747 + 3486784401 z. -/
def route1040 : Chain :=
  ⟨⟨106014174994, 154618822656⟩, 34, [], 34⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106014174994 154618822656 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 179773 (mod 262144): B = 106034818834 (mod 154618822656), clock 34, endpoint 265686032 + 387420489 z. -/
def route1041 : Chain :=
  ⟨⟨106034818834, 154618822656⟩, 34, [], 34⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106034818834 154618822656 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 179792 (mod 262144): B = 106046025490 (mod 154618822656), clock 34, endpoint 265714112 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨106046025490, 154618822656⟩, 34, [], 34⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106046025490 154618822656 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 179916 (mod 262144): B = 106119163666 (mod 154618822656), clock 34, endpoint 2393076332 + 3486784401 z. -/
def route1043 : Chain :=
  ⟨⟨106119163666, 154618822656⟩, 34, [], 34⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106119163666 154618822656 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 180050 (mod 262144): B = 106198200082 (mod 154618822656), clock 34, endpoint 798286223 + 1162261467 z. -/
def route1044 : Chain :=
  ⟨⟨106198200082, 154618822656⟩, 34, [], 34⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106198200082 154618822656 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 180069 (mod 262144): B = 106209406738 (mod 154618822656), clock 34, endpoint 798370463 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨106209406738, 154618822656⟩, 34, [], 34⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106209406738 154618822656 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 180330 (mod 262144): B = 106363350802 (mod 154618822656), clock 34, endpoint 21587246597 + 31381059609 z. -/
def route1046 : Chain :=
  ⟨⟨106363350802, 154618822656⟩, 34, [], 34⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106363350802 154618822656 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 180364 (mod 262144): B = 106383404818 (mod 154618822656), clock 34, endpoint 799678397 + 1162261467 z. -/
def route1047 : Chain :=
  ⟨⟨106383404818, 154618822656⟩, 34, [], 34⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106383404818 154618822656 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 180404 (mod 262144): B = 106406997778 (mod 154618822656), clock 34, endpoint 2399567231 + 3486784401 z. -/
def route1048 : Chain :=
  ⟨⟨106406997778, 154618822656⟩, 34, [], 34⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106406997778 154618822656 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 180418 (mod 262144): B = 106415255314 (mod 154618822656), clock 34, endpoint 7199260337 + 10460353203 z. -/
def route1049 : Chain :=
  ⟨⟨106415255314, 154618822656⟩, 34, [], 34⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106415255314 154618822656 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 180460 (mod 262144): B = 106440027922 (mod 154618822656), clock 34, endpoint 2400312089 + 3486784401 z. -/
def route1050 : Chain :=
  ⟨⟨106440027922, 154618822656⟩, 34, [], 34⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106440027922 154618822656 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 180506 (mod 262144): B = 106467159826 (mod 154618822656), clock 34, endpoint 2400923936 + 3486784401 z. -/
def route1051 : Chain :=
  ⟨⟨106467159826, 154618822656⟩, 34, [], 34⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106467159826 154618822656 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 180551 (mod 262144): B = 106493701906 (mod 154618822656), clock 34, endpoint 800507495 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨106493701906, 154618822656⟩, 34, [], 34⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106493701906 154618822656 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 180820 (mod 262144): B = 106652364562 (mod 154618822656), clock 34, endpoint 21645904124 + 31381059609 z. -/
def route1053 : Chain :=
  ⟨⟨106652364562, 154618822656⟩, 34, [], 34⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106652364562 154618822656 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 180845 (mod 262144): B = 106667110162 (mod 154618822656), clock 34, endpoint 89090111 + 129140163 z. -/
def route1054 : Chain :=
  ⟨⟨106667110162, 154618822656⟩, 34, [], 34⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106667110162 154618822656 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 180950 (mod 262144): B = 106729041682 (mod 154618822656), clock 34, endpoint 2406829592 + 3486784401 z. -/
def route1055 : Chain :=
  ⟨⟨106729041682, 154618822656⟩, 34, [], 34⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106729041682 154618822656 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 181373 (mod 262144): B = 106978537234 (mod 154618822656), clock 34, endpoint 89350220 + 129140163 z. -/
def route1056 : Chain :=
  ⟨⟨106978537234, 154618822656⟩, 34, [], 34⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106978537234 154618822656 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 181493 (mod 262144): B = 107049316114 (mod 154618822656), clock 34, endpoint 804684017 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨107049316114, 154618822656⟩, 34, [], 34⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107049316114 154618822656 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 181620 (mod 262144): B = 107124223762 (mod 154618822656), clock 34, endpoint 7247223839 + 10460353203 z. -/
def route1058 : Chain :=
  ⟨⟨107124223762, 154618822656⟩, 34, [], 34⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107124223762 154618822656 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 181752 (mod 262144): B = 107202080530 (mod 154618822656), clock 34, endpoint 268610780 + 387420489 z. -/
def route1059 : Chain :=
  ⟨⟨107202080530, 154618822656⟩, 34, [], 34⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107202080530 154618822656 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 181771 (mod 262144): B = 107213287186 (mod 154618822656), clock 34, endpoint 268638860 + 387420489 z. -/
def route1060 : Chain :=
  ⟨⟨107213287186, 154618822656⟩, 34, [], 34⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107213287186 154618822656 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 181782 (mod 262144): B = 107219775250 (mod 154618822656), clock 34, endpoint 2417896046 + 3486784401 z. -/
def route1061 : Chain :=
  ⟨⟨107219775250, 154618822656⟩, 34, [], 34⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107219775250 154618822656 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 182066 (mod 262144): B = 107387285266 (mod 154618822656), clock 34, endpoint 269074838 + 387420489 z. -/
def route1062 : Chain :=
  ⟨⟨107387285266, 154618822656⟩, 34, [], 34⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107387285266 154618822656 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 182180 (mod 262144): B = 107454525202 (mod 154618822656), clock 34, endpoint 269243318 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨107454525202, 154618822656⟩, 34, [], 34⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107454525202 154618822656 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 182256 (mod 262144): B = 107499351826 (mod 154618822656), clock 34, endpoint 269355638 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨107499351826, 154618822656⟩, 34, [], 34⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107499351826 154618822656 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 182368 (mod 262144): B = 107565412114 (mod 154618822656), clock 34, endpoint 808563485 + 1162261467 z. -/
def route1065 : Chain :=
  ⟨⟨107565412114, 154618822656⟩, 34, [], 34⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107565412114 154618822656 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 182429 (mod 262144): B = 107601391378 (mod 154618822656), clock 34, endpoint 89870438 + 129140163 z. -/
def route1066 : Chain :=
  ⟨⟨107601391378, 154618822656⟩, 34, [], 34⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107601391378 154618822656 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 182448 (mod 262144): B = 107612598034 (mod 154618822656), clock 34, endpoint 89879798 + 129140163 z. -/
def route1067 : Chain :=
  ⟨⟨107612598034, 154618822656⟩, 34, [], 34⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107612598034 154618822656 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 182492 (mod 262144): B = 107638550290 (mod 154618822656), clock 34, endpoint 809113259 + 1162261467 z. -/
def route1068 : Chain :=
  ⟨⟨107638550290, 154618822656⟩, 34, [], 34⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107638550290 154618822656 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 182511 (mod 262144): B = 107649756946 (mod 154618822656), clock 34, endpoint 809197499 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨107649756946, 154618822656⟩, 34, [], 34⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107649756946 154618822656 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 182668 (mod 262144): B = 107742359314 (mod 154618822656), clock 34, endpoint 809893586 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨107742359314, 154618822656⟩, 34, [], 34⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107742359314 154618822656 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 182770 (mod 262144): B = 107802521362 (mod 154618822656), clock 34, endpoint 270115274 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨107802521362, 154618822656⟩, 34, [], 34⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107802521362 154618822656 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 182818 (mod 262144): B = 107830832914 (mod 154618822656), clock 34, endpoint 21885083192 + 31381059609 z. -/
def route1072 : Chain :=
  ⟨⟨107830832914, 154618822656⟩, 34, [], 34⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107830832914 154618822656 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 183226 (mod 262144): B = 108071481106 (mod 154618822656), clock 34, endpoint 7311308186 + 10460353203 z. -/
def route1073 : Chain :=
  ⟨⟨108071481106, 154618822656⟩, 34, [], 34⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108071481106 154618822656 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 183255 (mod 262144): B = 108088586002 (mod 154618822656), clock 34, endpoint 270832052 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨108088586002, 154618822656⟩, 34, [], 34⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108088586002 154618822656 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 183352 (mod 262144): B = 108145798930 (mod 154618822656), clock 34, endpoint 90325136 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨108145798930, 154618822656⟩, 34, [], 34⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108145798930 154618822656 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 183438 (mod 262144): B = 108196523794 (mod 154618822656), clock 34, endpoint 2439922547 + 3486784401 z. -/
def route1076 : Chain :=
  ⟨⟨108196523794, 154618822656⟩, 34, [], 34⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108196523794 154618822656 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 183541 (mod 262144): B = 108257275666 (mod 154618822656), clock 34, endpoint 2441292554 + 3486784401 z. -/
def route1077 : Chain :=
  ⟨⟨108257275666, 154618822656⟩, 34, [], 34⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108257275666 154618822656 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 183694 (mod 262144): B = 108347518738 (mod 154618822656), clock 34, endpoint 814442537 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨108347518738, 154618822656⟩, 34, [], 34⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108347518738 154618822656 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 183786 (mod 262144): B = 108401782546 (mod 154618822656), clock 34, endpoint 814850435 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨108401782546, 154618822656⟩, 34, [], 34⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108401782546 154618822656 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 183836 (mod 262144): B = 108431273746 (mod 154618822656), clock 34, endpoint 22006947206 + 31381059609 z. -/
def route1080 : Chain :=
  ⟨⟨108431273746, 154618822656⟩, 34, [], 34⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108431273746 154618822656 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 184007 (mod 262144): B = 108532133650 (mod 154618822656), clock 34, endpoint 2447490836 + 3486784401 z. -/
def route1081 : Chain :=
  ⟨⟨108532133650, 154618822656⟩, 34, [], 34⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108532133650 154618822656 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 184240 (mod 262144): B = 108669562642 (mod 154618822656), clock 34, endpoint 272287775 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨108669562642, 154618822656⟩, 34, [], 34⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108669562642 154618822656 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 184252 (mod 262144): B = 108676640530 (mod 154618822656), clock 34, endpoint 816916529 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨108676640530, 154618822656⟩, 34, [], 34⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108676640530 154618822656 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 184351 (mod 262144): B = 108735033106 (mod 154618822656), clock 34, endpoint 90817274 + 129140163 z. -/
def route1084 : Chain :=
  ⟨⟨108735033106, 154618822656⟩, 34, [], 34⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108735033106 154618822656 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 184383 (mod 262144): B = 108753907474 (mod 154618822656), clock 34, endpoint 2452492019 + 3486784401 z. -/
def route1085 : Chain :=
  ⟨⟨108753907474, 154618822656⟩, 34, [], 34⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108753907474 154618822656 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 184714 (mod 262144): B = 108949139218 (mod 154618822656), clock 34, endpoint 2456894657 + 3486784401 z. -/
def route1086 : Chain :=
  ⟨⟨108949139218, 154618822656⟩, 34, [], 34⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108949139218 154618822656 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 184856 (mod 262144): B = 109032894226 (mod 154618822656), clock 34, endpoint 819594470 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨109032894226, 154618822656⟩, 34, [], 34⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109032894226 154618822656 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 185007 (mod 262144): B = 109121957650 (mod 154618822656), clock 34, endpoint 820263953 + 1162261467 z. -/
def route1088 : Chain :=
  ⟨⟨109121957650, 154618822656⟩, 34, [], 34⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109121957650 154618822656 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 185420 (mod 262144): B = 109365554962 (mod 154618822656), clock 34, endpoint 2466285185 + 3486784401 z. -/
def route1089 : Chain :=
  ⟨⟨109365554962, 154618822656⟩, 34, [], 34⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109365554962 154618822656 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 185479 (mod 262144): B = 109400354578 (mod 154618822656), clock 34, endpoint 822356651 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨109400354578, 154618822656⟩, 34, [], 34⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109400354578 154618822656 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 185482 (mod 262144): B = 109402124050 (mod 154618822656), clock 34, endpoint 2467109846 + 3486784401 z. -/
def route1091 : Chain :=
  ⟨⟨109402124050, 154618822656⟩, 34, [], 34⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109402124050 154618822656 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 185710 (mod 262144): B = 109536603922 (mod 154618822656), clock 34, endpoint 274460276 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨109536603922, 154618822656⟩, 34, [], 34⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109536603922 154618822656 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 185834 (mod 262144): B = 109609742098 (mod 154618822656), clock 34, endpoint 2471791808 + 3486784401 z. -/
def route1093 : Chain :=
  ⟨⟨109609742098, 154618822656⟩, 34, [], 34⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109609742098 154618822656 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 185930 (mod 262144): B = 109666365202 (mod 154618822656), clock 34, endpoint 7419206117 + 10460353203 z. -/
def route1094 : Chain :=
  ⟨⟨109666365202, 154618822656⟩, 34, [], 34⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109666365202 154618822656 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 186202 (mod 262144): B = 109826797330 (mod 154618822656), clock 34, endpoint 7430059754 + 10460353203 z. -/
def route1095 : Chain :=
  ⟨⟨109826797330, 154618822656⟩, 34, [], 34⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109826797330 154618822656 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 186219 (mod 262144): B = 109836824338 (mod 154618822656), clock 34, endpoint 275212523 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨109836824338, 154618822656⟩, 34, [], 34⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109836824338 154618822656 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 186274 (mod 262144): B = 109869264658 (mod 154618822656), clock 34, endpoint 825881420 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨109869264658, 154618822656⟩, 34, [], 34⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109869264658 154618822656 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 186728 (mod 262144): B = 110137044754 (mod 154618822656), clock 34, endpoint 275964770 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨110137044754, 154618822656⟩, 34, [], 34⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110137044754 154618822656 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 186839 (mod 262144): B = 110202515218 (mod 154618822656), clock 34, endpoint 92042939 + 129140163 z. -/
def route1099 : Chain :=
  ⟨⟨110202515218, 154618822656⟩, 34, [], 34⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110202515218 154618822656 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 187202 (mod 262144): B = 110416621330 (mod 154618822656), clock 34, endpoint 2489987612 + 3486784401 z. -/
def route1100 : Chain :=
  ⟨⟨110416621330, 154618822656⟩, 34, [], 34⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110416621330 154618822656 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 187256 (mod 262144): B = 110448471826 (mod 154618822656), clock 34, endpoint 276745097 + 387420489 z. -/
def route1101 : Chain :=
  ⟨⟨110448471826, 154618822656⟩, 34, [], 34⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110448471826 154618822656 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 187970 (mod 262144): B = 110869606162 (mod 154618822656), clock 34, endpoint 2500202801 + 3486784401 z. -/
def route1102 : Chain :=
  ⟨⟨110869606162, 154618822656⟩, 34, [], 34⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110869606162 154618822656 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 188054 (mod 262144): B = 110919151378 (mod 154618822656), clock 34, endpoint 7503960260 + 10460353203 z. -/
def route1103 : Chain :=
  ⟨⟨110919151378, 154618822656⟩, 34, [], 34⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110919151378 154618822656 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 188202 (mod 262144): B = 111006445330 (mod 154618822656), clock 34, endpoint 7509865916 + 10460353203 z. -/
def route1104 : Chain :=
  ⟨⟨111006445330, 154618822656⟩, 34, [], 34⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111006445330 154618822656 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 188210 (mod 262144): B = 111011163922 (mod 154618822656), clock 34, endpoint 834465017 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨111011163922, 154618822656⟩, 34, [], 34⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111011163922 154618822656 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 188322 (mod 262144): B = 111077224210 (mod 154618822656), clock 34, endpoint 2504884763 + 3486784401 z. -/
def route1106 : Chain :=
  ⟨⟨111077224210, 154618822656⟩, 34, [], 34⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111077224210 154618822656 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 188372 (mod 262144): B = 111106715410 (mod 154618822656), clock 34, endpoint 7516649441 + 10460353203 z. -/
def route1107 : Chain :=
  ⟨⟨111106715410, 154618822656⟩, 34, [], 34⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111106715410 154618822656 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 188418 (mod 262144): B = 111133847314 (mod 154618822656), clock 34, endpoint 7518484982 + 10460353203 z. -/
def route1108 : Chain :=
  ⟨⟨111133847314, 154618822656⟩, 34, [], 34⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111133847314 154618822656 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 188938 (mod 262144): B = 111440555794 (mod 154618822656), clock 34, endpoint 837692732 + 1162261467 z. -/
def route1109 : Chain :=
  ⟨⟨111440555794, 154618822656⟩, 34, [], 34⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111440555794 154618822656 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 189701 (mod 262144): B = 111890591506 (mod 154618822656), clock 34, endpoint 280358543 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨111890591506, 154618822656⟩, 34, [], 34⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111890591506 154618822656 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 189725 (mod 262144): B = 111904747282 (mod 154618822656), clock 34, endpoint 280394012 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨111904747282, 154618822656⟩, 34, [], 34⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111904747282 154618822656 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 189855 (mod 262144): B = 111981424402 (mod 154618822656), clock 34, endpoint 93528713 + 129140163 z. -/
def route1112 : Chain :=
  ⟨⟨111981424402, 154618822656⟩, 34, [], 34⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111981424402 154618822656 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 189893 (mod 262144): B = 112003837714 (mod 154618822656), clock 34, endpoint 93547433 + 129140163 z. -/
def route1113 : Chain :=
  ⟨⟨112003837714, 154618822656⟩, 34, [], 34⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112003837714 154618822656 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 190159 (mod 262144): B = 112160730898 (mod 154618822656), clock 34, endpoint 843106250 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨112160730898, 154618822656⟩, 34, [], 34⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112160730898 154618822656 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 190187 (mod 262144): B = 112177245970 (mod 154618822656), clock 34, endpoint 843230393 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨112177245970, 154618822656⟩, 34, [], 34⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112177245970 154618822656 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 190396 (mod 262144): B = 112300519186 (mod 154618822656), clock 34, endpoint 2532471095 + 3486784401 z. -/
def route1116 : Chain :=
  ⟨⟨112300519186, 154618822656⟩, 34, [], 34⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112300519186 154618822656 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 190484 (mod 262144): B = 112352423698 (mod 154618822656), clock 34, endpoint 844547195 + 1162261467 z. -/
def route1117 : Chain :=
  ⟨⟨112352423698, 154618822656⟩, 34, [], 34⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112352423698 154618822656 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 190690 (mod 262144): B = 112473927442 (mod 154618822656), clock 34, endpoint 7609144781 + 10460353203 z. -/
def route1118 : Chain :=
  ⟨⟨112473927442, 154618822656⟩, 34, [], 34⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112473927442 154618822656 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 190816 (mod 262144): B = 112548245266 (mod 154618822656), clock 34, endpoint 94002131 + 129140163 z. -/
def route1119 : Chain :=
  ⟨⟨112548245266, 154618822656⟩, 34, [], 34⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112548245266 154618822656 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 190843 (mod 262144): B = 112564170514 (mod 154618822656), clock 34, endpoint 282046295 + 387420489 z. -/
def route1120 : Chain :=
  ⟨⟨112564170514, 154618822656⟩, 34, [], 34⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112564170514 154618822656 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 190909 (mod 262144): B = 112603098898 (mod 154618822656), clock 34, endpoint 282143837 + 387420489 z. -/
def route1121 : Chain :=
  ⟨⟨112603098898, 154618822656⟩, 34, [], 34⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112603098898 154618822656 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 191214 (mod 262144): B = 112782995218 (mod 154618822656), clock 34, endpoint 282594593 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨112782995218, 154618822656⟩, 34, [], 34⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112782995218 154618822656 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 191338 (mod 262144): B = 112856133394 (mod 154618822656), clock 34, endpoint 2545000661 + 3486784401 z. -/
def route1123 : Chain :=
  ⟨⟨112856133394, 154618822656⟩, 34, [], 34⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112856133394 154618822656 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 191426 (mod 262144): B = 112908037906 (mod 154618822656), clock 34, endpoint 848723717 + 1162261467 z. -/
def route1124 : Chain :=
  ⟨⟨112908037906, 154618822656⟩, 34, [], 34⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112908037906 154618822656 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 191572 (mod 262144): B = 112994152210 (mod 154618822656), clock 34, endpoint 7644339299 + 10460353203 z. -/
def route1125 : Chain :=
  ⟨⟨112994152210, 154618822656⟩, 34, [], 34⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112994152210 154618822656 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 191704 (mod 262144): B = 113072008978 (mod 154618822656), clock 34, endpoint 283318760 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨113072008978, 154618822656⟩, 34, [], 34⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113072008978 154618822656 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 191819 (mod 262144): B = 113139838738 (mod 154618822656), clock 34, endpoint 94496240 + 129140163 z. -/
def route1127 : Chain :=
  ⟨⟨113139838738, 154618822656⟩, 34, [], 34⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113139838738 154618822656 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 191824 (mod 262144): B = 113142787858 (mod 154618822656), clock 34, endpoint 850488320 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨113142787858, 154618822656⟩, 34, [], 34⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113142787858 154618822656 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 192018 (mod 262144): B = 113257213714 (mod 154618822656), clock 34, endpoint 283782818 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨113257213714, 154618822656⟩, 34, [], 34⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113257213714 154618822656 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 192724 (mod 262144): B = 113673629458 (mod 154618822656), clock 34, endpoint 2563435883 + 3486784401 z. -/
def route1130 : Chain :=
  ⟨⟨113673629458, 154618822656⟩, 34, [], 34⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113673629458 154618822656 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 192741 (mod 262144): B = 113683656466 (mod 154618822656), clock 34, endpoint 284851334 + 387420489 z. -/
def route1131 : Chain :=
  ⟨⟨113683656466, 154618822656⟩, 34, [], 34⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113683656466 154618822656 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 193695 (mod 262144): B = 114246348562 (mod 154618822656), clock 34, endpoint 858783728 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨114246348562, 154618822656⟩, 34, [], 34⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114246348562 154618822656 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 193750 (mod 262144): B = 114278788882 (mod 154618822656), clock 34, endpoint 23193744626 + 31381059609 z. -/
def route1133 : Chain :=
  ⟨⟨114278788882, 154618822656⟩, 34, [], 34⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114278788882 154618822656 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 193826 (mod 262144): B = 114323615506 (mod 154618822656), clock 34, endpoint 2578093616 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨114323615506, 154618822656⟩, 34, [], 34⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114323615506 154618822656 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 194192 (mod 262144): B = 114539491090 (mod 154618822656), clock 34, endpoint 286995755 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨114539491090, 154618822656⟩, 34, [], 34⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114539491090 154618822656 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 194204 (mod 262144): B = 114546568978 (mod 154618822656), clock 34, endpoint 861040469 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨114546568978, 154618822656⟩, 34, [], 34⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114546568978 154618822656 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 194844 (mod 262144): B = 114924056338 (mod 154618822656), clock 34, endpoint 2591634062 + 3486784401 z. -/
def route1137 : Chain :=
  ⟨⟨114924056338, 154618822656⟩, 34, [], 34⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114924056338 154618822656 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 194959 (mod 262144): B = 114991886098 (mod 154618822656), clock 34, endpoint 864387893 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨114991886098, 154618822656⟩, 34, [], 34⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114991886098 154618822656 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 195229 (mod 262144): B = 115151138578 (mod 154618822656), clock 34, endpoint 288528329 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨115151138578, 154618822656⟩, 34, [], 34⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115151138578 154618822656 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 195283 (mod 262144): B = 115182989074 (mod 154618822656), clock 34, endpoint 96202712 + 129140163 z. -/
def route1140 : Chain :=
  ⟨⟨115182989074, 154618822656⟩, 34, [], 34⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115182989074 154618822656 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 195792 (mod 262144): B = 115483209490 (mod 154618822656), clock 34, endpoint 96453461 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨115483209490, 154618822656⟩, 34, [], 34⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115483209490 154618822656 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 196452 (mod 262144): B = 115872493330 (mod 154618822656), clock 34, endpoint 2613022112 + 3486784401 z. -/
def route1142 : Chain :=
  ⟨⟨115872493330, 154618822656⟩, 34, [], 34⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115872493330 154618822656 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 196670 (mod 262144): B = 116001074962 (mod 154618822656), clock 34, endpoint 871973912 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨116001074962, 154618822656⟩, 34, [], 34⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116001074962 154618822656 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 196680 (mod 262144): B = 116006973202 (mod 154618822656), clock 34, endpoint 290672750 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨116006973202, 154618822656⟩, 34, [], 34⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116006973202 154618822656 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 196795 (mod 262144): B = 116074802962 (mod 154618822656), clock 34, endpoint 96947570 + 129140163 z. -/
def route1145 : Chain :=
  ⟨⟨116074802962, 154618822656⟩, 34, [], 34⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116074802962 154618822656 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 196826 (mod 262144): B = 116093087506 (mod 154618822656), clock 34, endpoint 7853990084 + 10460353203 z. -/
def route1146 : Chain :=
  ⟨⟨116093087506, 154618822656⟩, 34, [], 34⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116093087506 154618822656 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 196867 (mod 262144): B = 116117270290 (mod 154618822656), clock 34, endpoint 96983039 + 129140163 z. -/
def route1147 : Chain :=
  ⟨⟨116117270290, 154618822656⟩, 34, [], 34⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116117270290 154618822656 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 196942 (mod 262144): B = 116161507090 (mod 154618822656), clock 34, endpoint 2619539615 + 3486784401 z. -/
def route1148 : Chain :=
  ⟨⟨116161507090, 154618822656⟩, 34, [], 34⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116161507090 154618822656 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 196968 (mod 262144): B = 116176842514 (mod 154618822656), clock 34, endpoint 873295148 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨116176842514, 154618822656⟩, 34, [], 34⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116176842514 154618822656 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 197165 (mod 262144): B = 116293037842 (mod 154618822656), clock 34, endpoint 291389528 + 387420489 z. -/
def route1150 : Chain :=
  ⟨⟨116293037842, 154618822656⟩, 34, [], 34⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116293037842 154618822656 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 197189 (mod 262144): B = 116307193618 (mod 154618822656), clock 34, endpoint 291424997 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨116307193618, 154618822656⟩, 34, [], 34⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116307193618 154618822656 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 197208 (mod 262144): B = 116318400274 (mod 154618822656), clock 34, endpoint 291453077 + 387420489 z. -/
def route1152 : Chain :=
  ⟨⟨116318400274, 154618822656⟩, 34, [], 34⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116318400274 154618822656 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 197237 (mod 262144): B = 116335505170 (mod 154618822656), clock 34, endpoint 212500536797 + 282429536481 z. -/
def route1153 : Chain :=
  ⟨⟨116335505170, 154618822656⟩, 34, [], 34⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116335505170 154618822656 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 197296 (mod 262144): B = 116370304786 (mod 154618822656), clock 34, endpoint 874749395 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨116370304786, 154618822656⟩, 34, [], 34⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116370304786 154618822656 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 197319 (mod 262144): B = 116383870738 (mod 154618822656), clock 34, endpoint 97205708 + 129140163 z. -/
def route1155 : Chain :=
  ⟨⟨116383870738, 154618822656⟩, 34, [], 34⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116383870738 154618822656 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 197439 (mod 262144): B = 116454649618 (mod 154618822656), clock 34, endpoint 875383409 + 1162261467 z. -/
def route1156 : Chain :=
  ⟨⟨116454649618, 154618822656⟩, 34, [], 34⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116454649618 154618822656 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 197746 (mod 262144): B = 116635725586 (mod 154618822656), clock 34, endpoint 23672102762 + 31381059609 z. -/
def route1157 : Chain :=
  ⟨⟨116635725586, 154618822656⟩, 34, [], 34⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116635725586 154618822656 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 198324 (mod 262144): B = 116976643858 (mod 154618822656), clock 34, endpoint 7913764901 + 10460353203 z. -/
def route1158 : Chain :=
  ⟨⟨116976643858, 154618822656⟩, 34, [], 34⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116976643858 154618822656 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 198500 (mod 262144): B = 117080452882 (mod 154618822656), clock 34, endpoint 7920787844 + 10460353203 z. -/
def route1159 : Chain :=
  ⟨⟨117080452882, 154618822656⟩, 34, [], 34⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117080452882 154618822656 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 198928 (mod 262144): B = 117332897554 (mod 154618822656), clock 34, endpoint 881985152 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨117332897554, 154618822656⟩, 34, [], 34⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117332897554 154618822656 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 198935 (mod 262144): B = 117337026322 (mod 154618822656), clock 34, endpoint 2646048566 + 3486784401 z. -/
def route1161 : Chain :=
  ⟨⟨117337026322, 154618822656⟩, 34, [], 34⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117337026322 154618822656 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 199156 (mod 262144): B = 117467377426 (mod 154618822656), clock 34, endpoint 7946964263 + 10460353203 z. -/
def route1162 : Chain :=
  ⟨⟨117467377426, 154618822656⟩, 34, [], 34⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117467377426 154618822656 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 199288 (mod 262144): B = 117545234194 (mod 154618822656), clock 34, endpoint 883581275 + 1162261467 z. -/
def route1163 : Chain :=
  ⟨⟨117545234194, 154618822656⟩, 34, [], 34⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117545234194 154618822656 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 199615 (mod 262144): B = 117738106642 (mod 154618822656), clock 34, endpoint 295010363 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨117738106642, 154618822656⟩, 34, [], 34⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117738106642 154618822656 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 199935 (mod 262144): B = 117926850322 (mod 154618822656), clock 34, endpoint 886449863 + 1162261467 z. -/
def route1165 : Chain :=
  ⟨⟨117926850322, 154618822656⟩, 34, [], 34⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117926850322 154618822656 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 200084 (mod 262144): B = 118014734098 (mod 154618822656), clock 34, endpoint 887110481 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨118014734098, 154618822656⟩, 34, [], 34⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118014734098 154618822656 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 200348 (mod 262144): B = 118170447634 (mod 154618822656), clock 34, endpoint 2664842915 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨118170447634, 154618822656⟩, 34, [], 34⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118170447634 154618822656 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 200638 (mod 262144): B = 118341496594 (mod 154618822656), clock 34, endpoint 296522246 + 387420489 z. -/
def route1168 : Chain :=
  ⟨⟨118341496594, 154618822656⟩, 34, [], 34⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118341496594 154618822656 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 200671 (mod 262144): B = 118360960786 (mod 154618822656), clock 34, endpoint 296571017 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨118360960786, 154618822656⟩, 34, [], 34⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118360960786 154618822656 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 200812 (mod 262144): B = 118444125970 (mod 154618822656), clock 34, endpoint 8013043766 + 10460353203 z. -/
def route1170 : Chain :=
  ⟨⟨118444125970, 154618822656⟩, 34, [], 34⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118444125970 154618822656 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 201159 (mod 262144): B = 118648794898 (mod 154618822656), clock 34, endpoint 891876683 + 1162261467 z. -/
def route1171 : Chain :=
  ⟨⟨118648794898, 154618822656⟩, 34, [], 34⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118648794898 154618822656 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 201242 (mod 262144): B = 118697750290 (mod 154618822656), clock 34, endpoint 2676734030 + 3486784401 z. -/
def route1172 : Chain :=
  ⟨⟨118697750290, 154618822656⟩, 34, [], 34⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118697750290 154618822656 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 201277 (mod 262144): B = 118718394130 (mod 154618822656), clock 34, endpoint 99155540 + 129140163 z. -/
def route1173 : Chain :=
  ⟨⟨118718394130, 154618822656⟩, 34, [], 34⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118718394130 154618822656 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 201302 (mod 262144): B = 118733139730 (mod 154618822656), clock 34, endpoint 8032596275 + 10460353203 z. -/
def route1174 : Chain :=
  ⟨⟨118733139730, 154618822656⟩, 34, [], 34⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118733139730 154618822656 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 201428 (mod 262144): B = 118807457554 (mod 154618822656), clock 34, endpoint 2679208022 + 3486784401 z. -/
def route1175 : Chain :=
  ⟨⟨118807457554, 154618822656⟩, 34, [], 34⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118807457554 154618822656 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 201906 (mod 262144): B = 119089393426 (mod 154618822656), clock 34, endpoint 895188638 + 1162261467 z. -/
def route1176 : Chain :=
  ⟨⟨119089393426, 154618822656⟩, 34, [], 34⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119089393426 154618822656 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 201908 (mod 262144): B = 119090573074 (mod 154618822656), clock 34, endpoint 2685592514 + 3486784401 z. -/
def route1177 : Chain :=
  ⟨⟨119090573074, 154618822656⟩, 34, [], 34⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119090573074 154618822656 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 201944 (mod 262144): B = 119111806738 (mod 154618822656), clock 34, endpoint 895357118 + 1162261467 z. -/
def route1178 : Chain :=
  ⟨⟨119111806738, 154618822656⟩, 34, [], 34⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119111806738 154618822656 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 202010 (mod 262144): B = 119150735122 (mod 154618822656), clock 34, endpoint 2686949219 + 3486784401 z. -/
def route1179 : Chain :=
  ⟨⟨119150735122, 154618822656⟩, 34, [], 34⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119150735122 154618822656 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 202044 (mod 262144): B = 119170789138 (mod 154618822656), clock 34, endpoint 8062204367 + 10460353203 z. -/
def route1180 : Chain :=
  ⟨⟨119170789138, 154618822656⟩, 34, [], 34⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119170789138 154618822656 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 202127 (mod 262144): B = 119219744530 (mod 154618822656), clock 34, endpoint 298722827 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨119219744530, 154618822656⟩, 34, [], 34⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119219744530 154618822656 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 202141 (mod 262144): B = 119228002066 (mod 154618822656), clock 34, endpoint 298743518 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨119228002066, 154618822656⟩, 34, [], 34⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119228002066 154618822656 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 202155 (mod 262144): B = 119236259602 (mod 154618822656), clock 34, endpoint 896292623 + 1162261467 z. -/
def route1183 : Chain :=
  ⟨⟨119236259602, 154618822656⟩, 34, [], 34⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119236259602 154618822656 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 202186 (mod 262144): B = 119254544146 (mod 154618822656), clock 34, endpoint 2689290200 + 3486784401 z. -/
def route1184 : Chain :=
  ⟨⟨119254544146, 154618822656⟩, 34, [], 34⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119254544146 154618822656 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 202255 (mod 262144): B = 119295242002 (mod 154618822656), clock 34, endpoint 8070623912 + 10460353203 z. -/
def route1185 : Chain :=
  ⟨⟨119295242002, 154618822656⟩, 34, [], 34⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119295242002 154618822656 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 202693 (mod 262144): B = 119553584914 (mod 154618822656), clock 34, endpoint 299559314 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨119553584914, 154618822656⟩, 34, [], 34⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119553584914 154618822656 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 202783 (mod 262144): B = 119606669074 (mod 154618822656), clock 34, endpoint 299692325 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨119606669074, 154618822656⟩, 34, [], 34⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119606669074 154618822656 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 203256 (mod 262144): B = 119885655826 (mod 154618822656), clock 34, endpoint 100130456 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨119885655826, 154618822656⟩, 34, [], 34⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119885655826 154618822656 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 203476 (mod 262144): B = 120015417106 (mod 154618822656), clock 34, endpoint 8119345574 + 10460353203 z. -/
def route1189 : Chain :=
  ⟨⟨120015417106, 154618822656⟩, 34, [], 34⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120015417106 154618822656 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 203916 (mod 262144): B = 120274939666 (mod 154618822656), clock 34, endpoint 2712300977 + 3486784401 z. -/
def route1190 : Chain :=
  ⟨⟨120274939666, 154618822656⟩, 34, [], 34⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120274939666 154618822656 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 204144 (mod 262144): B = 120409419538 (mod 154618822656), clock 34, endpoint 301703735 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨120409419538, 154618822656⟩, 34, [], 34⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120409419538 154618822656 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 204287 (mod 262144): B = 120493764370 (mod 154618822656), clock 34, endpoint 2717235659 + 3486784401 z. -/
def route1192 : Chain :=
  ⟨⟨120493764370, 154618822656⟩, 34, [], 34⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120493764370 154618822656 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 204394 (mod 262144): B = 120556875538 (mod 154618822656), clock 34, endpoint 906219623 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨120556875538, 154618822656⟩, 34, [], 34⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120556875538 154618822656 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 204440 (mod 262144): B = 120584007442 (mod 154618822656), clock 34, endpoint 906423572 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨120584007442, 154618822656⟩, 34, [], 34⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120584007442 154618822656 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 204502 (mod 262144): B = 120620576530 (mod 154618822656), clock 34, endpoint 8160286133 + 10460353203 z. -/
def route1195 : Chain :=
  ⟨⟨120620576530, 154618822656⟩, 34, [], 34⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120620576530 154618822656 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 204674 (mod 262144): B = 120722026258 (mod 154618822656), clock 34, endpoint 2722383155 + 3486784401 z. -/
def route1196 : Chain :=
  ⟨⟨120722026258, 154618822656⟩, 34, [], 34⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120722026258 154618822656 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 205216 (mod 262144): B = 121041710866 (mod 154618822656), clock 34, endpoint 101096012 + 129140163 z. -/
def route1197 : Chain :=
  ⟨⟨121041710866, 154618822656⟩, 34, [], 34⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121041710866 154618822656 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 205386 (mod 262144): B = 121141980946 (mod 154618822656), clock 34, endpoint 2731853486 + 3486784401 z. -/
def route1198 : Chain :=
  ⟨⟨121141980946, 154618822656⟩, 34, [], 34⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121141980946 154618822656 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 205558 (mod 262144): B = 121243430674 (mod 154618822656), clock 34, endpoint 911380421 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨121243430674, 154618822656⟩, 34, [], 34⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121243430674 154618822656 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 205614 (mod 262144): B = 121276460818 (mod 154618822656), clock 34, endpoint 303876236 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨121276460818, 154618822656⟩, 34, [], 34⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121276460818 154618822656 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 205654 (mod 262144): B = 121300053778 (mod 154618822656), clock 34, endpoint 2735418161 + 3486784401 z. -/
def route1201 : Chain :=
  ⟨⟨121300053778, 154618822656⟩, 34, [], 34⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121300053778 154618822656 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 205725 (mod 262144): B = 121341931282 (mod 154618822656), clock 34, endpoint 101346761 + 129140163 z. -/
def route1202 : Chain :=
  ⟨⟨121341931282, 154618822656⟩, 34, [], 34⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121341931282 154618822656 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 205744 (mod 262144): B = 121353137938 (mod 154618822656), clock 34, endpoint 101356121 + 129140163 z. -/
def route1203 : Chain :=
  ⟨⟨121353137938, 154618822656⟩, 34, [], 34⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121353137938 154618822656 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 205864 (mod 262144): B = 121423916818 (mod 154618822656), clock 34, endpoint 912737126 + 1162261467 z. -/
def route1204 : Chain :=
  ⟨⟨121423916818, 154618822656⟩, 34, [], 34⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121423916818 154618822656 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 205964 (mod 262144): B = 121482899218 (mod 154618822656), clock 34, endpoint 8218624439 + 10460353203 z. -/
def route1205 : Chain :=
  ⟨⟨121482899218, 154618822656⟩, 34, [], 34⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121482899218 154618822656 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 206218 (mod 262144): B = 121632714514 (mod 154618822656), clock 34, endpoint 2742919940 + 3486784401 z. -/
def route1206 : Chain :=
  ⟨⟨121632714514, 154618822656⟩, 34, [], 34⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121632714514 154618822656 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 206743 (mod 262144): B = 121942372114 (mod 154618822656), clock 34, endpoint 101848259 + 129140163 z. -/
def route1207 : Chain :=
  ⟨⟨121942372114, 154618822656⟩, 34, [], 34⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121942372114 154618822656 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 206764 (mod 262144): B = 121954758418 (mod 154618822656), clock 34, endpoint 2750182301 + 3486784401 z. -/
def route1208 : Chain :=
  ⟨⟨121954758418, 154618822656⟩, 34, [], 34⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121954758418 154618822656 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 206800 (mod 262144): B = 121975992082 (mod 154618822656), clock 34, endpoint 101876339 + 129140163 z. -/
def route1209 : Chain :=
  ⟨⟨121975992082, 154618822656⟩, 34, [], 34⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121975992082 154618822656 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 206882 (mod 262144): B = 122024357650 (mod 154618822656), clock 34, endpoint 917250608 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨122024357650, 154618822656⟩, 34, [], 34⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122024357650 154618822656 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 206890 (mod 262144): B = 122029076242 (mod 154618822656), clock 34, endpoint 917286077 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨122029076242, 154618822656⟩, 34, [], 34⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122029076242 154618822656 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 206894 (mod 262144): B = 122031435538 (mod 154618822656), clock 34, endpoint 2751911435 + 3486784401 z. -/
def route1212 : Chain :=
  ⟨⟨122031435538, 154618822656⟩, 34, [], 34⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122031435538 154618822656 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 206986 (mod 262144): B = 122085699346 (mod 154618822656), clock 34, endpoint 2753135129 + 3486784401 z. -/
def route1213 : Chain :=
  ⟨⟨122085699346, 154618822656⟩, 34, [], 34⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122085699346 154618822656 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 207141 (mod 262144): B = 122177122066 (mod 154618822656), clock 34, endpoint 306132977 + 387420489 z. -/
def route1214 : Chain :=
  ⟨⟨122177122066, 154618822656⟩, 34, [], 34⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122177122066 154618822656 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 207436 (mod 262144): B = 122351120146 (mod 154618822656), clock 34, endpoint 306568955 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨122351120146, 154618822656⟩, 34, [], 34⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122351120146 154618822656 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 207547 (mod 262144): B = 122416590610 (mod 154618822656), clock 34, endpoint 34081445 + 43046721 z. -/
def route1216 : Chain :=
  ⟨⟨122416590610, 154618822656⟩, 34, [], 34⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122416590610 154618822656 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 207669 (mod 262144): B = 122488549138 (mod 154618822656), clock 34, endpoint 306913304 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨122488549138, 154618822656⟩, 34, [], 34⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122488549138 154618822656 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 207723 (mod 262144): B = 122520399634 (mod 154618822656), clock 34, endpoint 102331037 + 129140163 z. -/
def route1218 : Chain :=
  ⟨⟨122520399634, 154618822656⟩, 34, [], 34⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122520399634 154618822656 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 207874 (mod 262144): B = 122609463058 (mod 154618822656), clock 34, endpoint 2764946441 + 3486784401 z. -/
def route1219 : Chain :=
  ⟨⟨122609463058, 154618822656⟩, 34, [], 34⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122609463058 154618822656 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 207912 (mod 262144): B = 122631876370 (mod 154618822656), clock 34, endpoint 2765451881 + 3486784401 z. -/
def route1220 : Chain :=
  ⟨⟨122631876370, 154618822656⟩, 34, [], 34⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122631876370 154618822656 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 207964 (mod 262144): B = 122662547218 (mod 154618822656), clock 34, endpoint 307349282 + 387420489 z. -/
def route1221 : Chain :=
  ⟨⟨122662547218, 154618822656⟩, 34, [], 34⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122662547218 154618822656 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 208142 (mod 262144): B = 122767535890 (mod 154618822656), clock 34, endpoint 2768511116 + 3486784401 z. -/
def route1222 : Chain :=
  ⟨⟨122767535890, 154618822656⟩, 34, [], 34⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122767535890 154618822656 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 208207 (mod 262144): B = 122805874450 (mod 154618822656), clock 34, endpoint 24924381149 + 31381059609 z. -/
def route1223 : Chain :=
  ⟨⟨122805874450, 154618822656⟩, 34, [], 34⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122805874450 154618822656 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 208245 (mod 262144): B = 122828287762 (mod 154618822656), clock 34, endpoint 2769881123 + 3486784401 z. -/
def route1224 : Chain :=
  ⟨⟨122828287762, 154618822656⟩, 34, [], 34⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122828287762 154618822656 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 208559 (mod 262144): B = 123013492498 (mod 154618822656), clock 34, endpoint 2774057645 + 3486784401 z. -/
def route1225 : Chain :=
  ⟨⟨123013492498, 154618822656⟩, 34, [], 34⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123013492498 154618822656 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 208587 (mod 262144): B = 123030007570 (mod 154618822656), clock 34, endpoint 308270009 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨123030007570, 154618822656⟩, 34, [], 34⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123030007570 154618822656 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 208623 (mod 262144): B = 123051241234 (mod 154618822656), clock 34, endpoint 924969638 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨123051241234, 154618822656⟩, 34, [], 34⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123051241234 154618822656 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 208706 (mod 262144): B = 123100196626 (mod 154618822656), clock 34, endpoint 2776012895 + 3486784401 z. -/
def route1228 : Chain :=
  ⟨⟨123100196626, 154618822656⟩, 34, [], 34⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123100196626 154618822656 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 208754 (mod 262144): B = 123128508178 (mod 154618822656), clock 34, endpoint 2776651346 + 3486784401 z. -/
def route1229 : Chain :=
  ⟨⟨123128508178, 154618822656⟩, 34, [], 34⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123128508178 154618822656 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 208925 (mod 262144): B = 123229368082 (mod 154618822656), clock 34, endpoint 308769536 + 387420489 z. -/
def route1230 : Chain :=
  ⟨⟨123229368082, 154618822656⟩, 34, [], 34⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123229368082 154618822656 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 209252 (mod 262144): B = 123422240530 (mod 154618822656), clock 34, endpoint 2783275256 + 3486784401 z. -/
def route1231 : Chain :=
  ⟨⟨123422240530, 154618822656⟩, 34, [], 34⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123422240530 154618822656 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 209332 (mod 262144): B = 123469426450 (mod 154618822656), clock 34, endpoint 928113113 + 1162261467 z. -/
def route1232 : Chain :=
  ⟨⟨123469426450, 154618822656⟩, 34, [], 34⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123469426450 154618822656 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 209378 (mod 262144): B = 123496558354 (mod 154618822656), clock 34, endpoint 928317062 + 1162261467 z. -/
def route1233 : Chain :=
  ⟨⟨123496558354, 154618822656⟩, 34, [], 34⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123496558354 154618822656 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 209474 (mod 262144): B = 123553181458 (mod 154618822656), clock 34, endpoint 2786228084 + 3486784401 z. -/
def route1234 : Chain :=
  ⟨⟨123553181458, 154618822656⟩, 34, [], 34⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123553181458 154618822656 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 209567 (mod 262144): B = 123608035090 (mod 154618822656), clock 34, endpoint 309718343 + 387420489 z. -/
def route1235 : Chain :=
  ⟨⟨123608035090, 154618822656⟩, 34, [], 34⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123608035090 154618822656 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 209605 (mod 262144): B = 123630448402 (mod 154618822656), clock 34, endpoint 309774503 + 387420489 z. -/
def route1236 : Chain :=
  ⟨⟨123630448402, 154618822656⟩, 34, [], 34⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123630448402 154618822656 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 210063 (mod 262144): B = 123900587794 (mod 154618822656), clock 34, endpoint 931354130 + 1162261467 z. -/
def route1237 : Chain :=
  ⟨⟨123900587794, 154618822656⟩, 34, [], 34⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123900587794 154618822656 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 210325 (mod 262144): B = 124055121682 (mod 154618822656), clock 34, endpoint 103612862 + 129140163 z. -/
def route1238 : Chain :=
  ⟨⟨124055121682, 154618822656⟩, 34, [], 34⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124055121682 154618822656 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 212093 (mod 262144): B = 125097930514 (mod 154618822656), clock 34, endpoint 313451498 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨125097930514, 154618822656⟩, 34, [], 34⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125097930514 154618822656 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 212202 (mod 262144): B = 125162221330 (mod 154618822656), clock 34, endpoint 2822513285 + 3486784401 z. -/
def route1240 : Chain :=
  ⟨⟨125162221330, 154618822656⟩, 34, [], 34⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125162221330 154618822656 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 212247 (mod 262144): B = 125188763410 (mod 154618822656), clock 34, endpoint 104559698 + 129140163 z. -/
def route1241 : Chain :=
  ⟨⟨125188763410, 154618822656⟩, 34, [], 34⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125188763410 154618822656 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 212285 (mod 262144): B = 125211176722 (mod 154618822656), clock 34, endpoint 104578418 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨125211176722, 154618822656⟩, 34, [], 34⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125211176722 154618822656 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 212314 (mod 262144): B = 125228281618 (mod 154618822656), clock 34, endpoint 8472008999 + 10460353203 z. -/
def route1243 : Chain :=
  ⟨⟨125228281618, 154618822656⟩, 34, [], 34⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125228281618 154618822656 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 212367 (mod 262144): B = 125259542290 (mod 154618822656), clock 34, endpoint 941569319 + 1162261467 z. -/
def route1244 : Chain :=
  ⟨⟨125259542290, 154618822656⟩, 34, [], 34⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125259542290 154618822656 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 212412 (mod 262144): B = 125286084370 (mod 154618822656), clock 34, endpoint 313922945 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨125286084370, 154618822656⟩, 34, [], 34⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125286084370 154618822656 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 212431 (mod 262144): B = 125297291026 (mod 154618822656), clock 34, endpoint 313951025 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨125297291026, 154618822656⟩, 34, [], 34⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125297291026 154618822656 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 212940 (mod 262144): B = 125597511442 (mod 154618822656), clock 34, endpoint 314703272 + 387420489 z. -/
def route1247 : Chain :=
  ⟨⟨125597511442, 154618822656⟩, 34, [], 34⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125597511442 154618822656 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 212957 (mod 262144): B = 125607538450 (mod 154618822656), clock 34, endpoint 8497666685 + 10460353203 z. -/
def route1248 : Chain :=
  ⟨⟨125607538450, 154618822656⟩, 34, [], 34⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125607538450 154618822656 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 213189 (mod 262144): B = 125744377618 (mod 154618822656), clock 34, endpoint 105023756 + 129140163 z. -/
def route1249 : Chain :=
  ⟨⟨125744377618, 154618822656⟩, 34, [], 34⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125744377618 154618822656 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 213580 (mod 262144): B = 125974998802 (mod 154618822656), clock 34, endpoint 946947368 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨125974998802, 154618822656⟩, 34, [], 34⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125974998802 154618822656 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 213749 (mod 262144): B = 126074679058 (mod 154618822656), clock 34, endpoint 2843089976 + 3486784401 z. -/
def route1251 : Chain :=
  ⟨⟨126074679058, 154618822656⟩, 34, [], 34⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126074679058 154618822656 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 213868 (mod 262144): B = 126144868114 (mod 154618822656), clock 34, endpoint 2844672797 + 3486784401 z. -/
def route1252 : Chain :=
  ⟨⟨126144868114, 154618822656⟩, 34, [], 34⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126144868114 154618822656 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 214072 (mod 262144): B = 126265192210 (mod 154618822656), clock 34, endpoint 316376246 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨126265192210, 154618822656⟩, 34, [], 34⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126265192210 154618822656 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 214096 (mod 262144): B = 126279347986 (mod 154618822656), clock 34, endpoint 316411715 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨126279347986, 154618822656⟩, 34, [], 34⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126279347986 154618822656 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 214108 (mod 262144): B = 126286425874 (mod 154618822656), clock 34, endpoint 949288349 + 1162261467 z. -/
def route1255 : Chain :=
  ⟨⟨126286425874, 154618822656⟩, 34, [], 34⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126286425874 154618822656 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 214264 (mod 262144): B = 126378438418 (mod 154618822656), clock 34, endpoint 105553334 + 129140163 z. -/
def route1256 : Chain :=
  ⟨⟨126378438418, 154618822656⟩, 34, [], 34⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126378438418 154618822656 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 214283 (mod 262144): B = 126389645074 (mod 154618822656), clock 34, endpoint 105562694 + 129140163 z. -/
def route1257 : Chain :=
  ⟨⟨126389645074, 154618822656⟩, 34, [], 34⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126389645074 154618822656 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 214358 (mod 262144): B = 126433881874 (mod 154618822656), clock 34, endpoint 2851190300 + 3486784401 z. -/
def route1258 : Chain :=
  ⟨⟨126433881874, 154618822656⟩, 34, [], 34⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126433881874 154618822656 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 214426 (mod 262144): B = 126473989906 (mod 154618822656), clock 34, endpoint 8556284306 + 10460353203 z. -/
def route1259 : Chain :=
  ⟨⟨126473989906, 154618822656⟩, 34, [], 34⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126473989906 154618822656 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 214690 (mod 262144): B = 126629703442 (mod 154618822656), clock 34, endpoint 2855606240 + 3486784401 z. -/
def route1260 : Chain :=
  ⟨⟨126629703442, 154618822656⟩, 34, [], 34⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126629703442 154618822656 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 214767 (mod 262144): B = 126675119890 (mod 154618822656), clock 34, endpoint 2856630422 + 3486784401 z. -/
def route1261 : Chain :=
  ⟨⟨126675119890, 154618822656⟩, 34, [], 34⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126675119890 154618822656 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 214787 (mod 262144): B = 126686916370 (mod 154618822656), clock 34, endpoint 35270327 + 43046721 z. -/
def route1262 : Chain :=
  ⟨⟨126686916370, 154618822656⟩, 34, [], 34⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126686916370 154618822656 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 214836 (mod 262144): B = 126715817746 (mod 154618822656), clock 34, endpoint 952516064 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨126715817746, 154618822656⟩, 34, [], 34⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126715817746 154618822656 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 215039 (mod 262144): B = 126835552018 (mod 154618822656), clock 34, endpoint 953416100 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨126835552018, 154618822656⟩, 34, [], 34⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126835552018 154618822656 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 215164 (mod 262144): B = 126909280018 (mod 154618822656), clock 34, endpoint 953970311 + 1162261467 z. -/
def route1265 : Chain :=
  ⟨⟨126909280018, 154618822656⟩, 34, [], 34⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126909280018 154618822656 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 215271 (mod 262144): B = 126972391186 (mod 154618822656), clock 34, endpoint 318148238 + 387420489 z. -/
def route1266 : Chain :=
  ⟨⟨126972391186, 154618822656⟩, 34, [], 34⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126972391186 154618822656 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 215280 (mod 262144): B = 126977699602 (mod 154618822656), clock 34, endpoint 318161540 + 387420489 z. -/
def route1267 : Chain :=
  ⟨⟨126977699602, 154618822656⟩, 34, [], 34⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126977699602 154618822656 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 215854 (mod 262144): B = 127316258578 (mod 154618822656), clock 34, endpoint 957029546 + 1162261467 z. -/
def route1268 : Chain :=
  ⟨⟨127316258578, 154618822656⟩, 34, [], 34⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127316258578 154618822656 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 215916 (mod 262144): B = 127352827666 (mod 154618822656), clock 34, endpoint 8615739899 + 10460353203 z. -/
def route1269 : Chain :=
  ⟨⟨127352827666, 154618822656⟩, 34, [], 34⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127352827666 154618822656 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 216075 (mod 262144): B = 127446609682 (mod 154618822656), clock 34, endpoint 319336463 + 387420489 z. -/
def route1270 : Chain :=
  ⟨⟨127446609682, 154618822656⟩, 34, [], 34⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127446609682 154618822656 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 216087 (mod 262144): B = 127453687570 (mod 154618822656), clock 34, endpoint 958062593 + 1162261467 z. -/
def route1271 : Chain :=
  ⟨⟨127453687570, 154618822656⟩, 34, [], 34⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127453687570 154618822656 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 216306 (mod 262144): B = 127582859026 (mod 154618822656), clock 34, endpoint 959033567 + 1162261467 z. -/
def route1272 : Chain :=
  ⟨⟨127582859026, 154618822656⟩, 34, [], 34⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127582859026 154618822656 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 216363 (mod 262144): B = 127616478994 (mod 154618822656), clock 34, endpoint 959286287 + 1162261467 z. -/
def route1273 : Chain :=
  ⟨⟨127616478994, 154618822656⟩, 34, [], 34⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127616478994 154618822656 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 216389 (mod 262144): B = 127631814418 (mod 154618822656), clock 34, endpoint 319800521 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨127631814418, 154618822656⟩, 34, [], 34⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127631814418 154618822656 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 216406 (mod 262144): B = 127641841426 (mod 154618822656), clock 34, endpoint 8635292408 + 10460353203 z. -/
def route1275 : Chain :=
  ⟨⟨127641841426, 154618822656⟩, 34, [], 34⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127641841426 154618822656 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 216716 (mod 262144): B = 127824686866 (mod 154618822656), clock 34, endpoint 2882554121 + 3486784401 z. -/
def route1276 : Chain :=
  ⟨⟨127824686866, 154618822656⟩, 34, [], 34⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127824686866 154618822656 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 216842 (mod 262144): B = 127899004690 (mod 154618822656), clock 34, endpoint 961410017 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨127899004690, 154618822656⟩, 34, [], 34⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127899004690 154618822656 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 217031 (mod 262144): B = 128010481426 (mod 154618822656), clock 34, endpoint 320749328 + 387420489 z. -/
def route1278 : Chain :=
  ⟨⟨128010481426, 154618822656⟩, 34, [], 34⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128010481426 154618822656 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 217112 (mod 262144): B = 128058257170 (mod 154618822656), clock 34, endpoint 320869037 + 387420489 z. -/
def route1279 : Chain :=
  ⟨⟨128058257170, 154618822656⟩, 34, [], 34⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128058257170 154618822656 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 217428 (mod 262144): B = 128244641554 (mod 154618822656), clock 34, endpoint 2892024452 + 3486784401 z. -/
def route1280 : Chain :=
  ⟨⟨128244641554, 154618822656⟩, 34, [], 34⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128244641554 154618822656 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 217594 (mod 262144): B = 128342552338 (mod 154618822656), clock 34, endpoint 2894232422 + 3486784401 z. -/
def route1281 : Chain :=
  ⟨⟨128342552338, 154618822656⟩, 34, [], 34⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128342552338 154618822656 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 217621 (mod 262144): B = 128358477586 (mod 154618822656), clock 34, endpoint 321621284 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨128358477586, 154618822656⟩, 34, [], 34⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128358477586 154618822656 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 217876 (mod 262144): B = 128508882706 (mod 154618822656), clock 34, endpoint 78245549417 + 94143178827 z. -/
def route1283 : Chain :=
  ⟨⟨128508882706, 154618822656⟩, 34, [], 34⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128508882706 154618822656 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 218052 (mod 262144): B = 128612691730 (mod 154618822656), clock 34, endpoint 8700972878 + 10460353203 z. -/
def route1284 : Chain :=
  ⟨⟨128612691730, 154618822656⟩, 34, [], 34⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128612691730 154618822656 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 218556 (mod 262144): B = 128909963026 (mod 154618822656), clock 34, endpoint 969009338 + 1162261467 z. -/
def route1285 : Chain :=
  ⟨⟨128909963026, 154618822656⟩, 34, [], 34⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128909963026 154618822656 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 219053 (mod 262144): B = 129203105554 (mod 154618822656), clock 34, endpoint 323737625 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨129203105554, 154618822656⟩, 34, [], 34⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129203105554 154618822656 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 219215 (mod 262144): B = 129298657042 (mod 154618822656), clock 34, endpoint 2915793389 + 3486784401 z. -/
def route1287 : Chain :=
  ⟨⟨129298657042, 154618822656⟩, 34, [], 34⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129298657042 154618822656 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 219330 (mod 262144): B = 129366486802 (mod 154618822656), clock 34, endpoint 972441002 + 1162261467 z. -/
def route1288 : Chain :=
  ⟨⟨129366486802, 154618822656⟩, 34, [], 34⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129366486802 154618822656 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 219370 (mod 262144): B = 129390079762 (mod 154618822656), clock 34, endpoint 2917855046 + 3486784401 z. -/
def route1289 : Chain :=
  ⟨⟨129390079762, 154618822656⟩, 34, [], 34⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129390079762 154618822656 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 219598 (mod 262144): B = 129524559634 (mod 154618822656), clock 34, endpoint 973629227 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨129524559634, 154618822656⟩, 34, [], 34⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129524559634 154618822656 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 219600 (mod 262144): B = 129525739282 (mod 154618822656), clock 34, endpoint 324546032 + 387420489 z. -/
def route1291 : Chain :=
  ⟨⟨129525739282, 154618822656⟩, 34, [], 34⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129525739282 154618822656 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 219663 (mod 262144): B = 129562898194 (mod 154618822656), clock 34, endpoint 973917416 + 1162261467 z. -/
def route1292 : Chain :=
  ⟨⟨129562898194, 154618822656⟩, 34, [], 34⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129562898194 154618822656 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 219988 (mod 262144): B = 129754590994 (mod 154618822656), clock 34, endpoint 975358361 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨129754590994, 154618822656⟩, 34, [], 34⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129754590994 154618822656 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 220043 (mod 262144): B = 129787031314 (mod 154618822656), clock 34, endpoint 975602213 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨129787031314, 154618822656⟩, 34, [], 34⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129787031314 154618822656 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 220163 (mod 262144): B = 129857810194 (mod 154618822656), clock 34, endpoint 108459362 + 129140163 z. -/
def route1295 : Chain :=
  ⟨⟨129857810194, 154618822656⟩, 34, [], 34⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129857810194 154618822656 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 220277 (mod 262144): B = 129925050130 (mod 154618822656), clock 34, endpoint 2929919078 + 3486784401 z. -/
def route1296 : Chain :=
  ⟨⟨129925050130, 154618822656⟩, 34, [], 34⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129925050130 154618822656 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 220575 (mod 262144): B = 130100817682 (mod 154618822656), clock 34, endpoint 325986977 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨130100817682, 154618822656⟩, 34, [], 34⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130100817682 154618822656 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 220599 (mod 262144): B = 130114973458 (mod 154618822656), clock 34, endpoint 326022446 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨130114973458, 154618822656⟩, 34, [], 34⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130114973458 154618822656 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 221051 (mod 262144): B = 130381573906 (mod 154618822656), clock 34, endpoint 326690453 + 387420489 z. -/
def route1299 : Chain :=
  ⟨⟨130381573906, 154618822656⟩, 34, [], 34⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130381573906 154618822656 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 221332 (mod 262144): B = 130547314450 (mod 154618822656), clock 34, endpoint 2943951662 + 3486784401 z. -/
def route1300 : Chain :=
  ⟨⟨130547314450, 154618822656⟩, 34, [], 34⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130547314450 154618822656 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 221536 (mod 262144): B = 130667638546 (mod 154618822656), clock 34, endpoint 327407231 + 387420489 z. -/
def route1301 : Chain :=
  ⟨⟨130667638546, 154618822656⟩, 34, [], 34⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130667638546 154618822656 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 221560 (mod 262144): B = 130681794322 (mod 154618822656), clock 34, endpoint 327442700 + 387420489 z. -/
def route1302 : Chain :=
  ⟨⟨130681794322, 154618822656⟩, 34, [], 34⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130681794322 154618822656 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 221579 (mod 262144): B = 130693000978 (mod 154618822656), clock 34, endpoint 327470780 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨130693000978, 154618822656⟩, 34, [], 34⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130693000978 154618822656 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 221608 (mod 262144): B = 130710105874 (mod 154618822656), clock 34, endpoint 238757442284 + 282429536481 z. -/
def route1304 : Chain :=
  ⟨⟨130710105874, 154618822656⟩, 34, [], 34⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130710105874 154618822656 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 221661 (mod 262144): B = 130741366546 (mod 154618822656), clock 34, endpoint 982775900 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨130741366546, 154618822656⟩, 34, [], 34⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130741366546 154618822656 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 221671 (mod 262144): B = 130747264786 (mod 154618822656), clock 34, endpoint 109202249 + 129140163 z. -/
def route1306 : Chain :=
  ⟨⟨130747264786, 154618822656⟩, 34, [], 34⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130747264786 154618822656 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 221738 (mod 262144): B = 130786782994 (mod 154618822656), clock 34, endpoint 2949351878 + 3486784401 z. -/
def route1307 : Chain :=
  ⟨⟨130786782994, 154618822656⟩, 34, [], 34⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130786782994 154618822656 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 221810 (mod 262144): B = 130829250322 (mod 154618822656), clock 34, endpoint 983436518 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨130829250322, 154618822656⟩, 34, [], 34⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130829250322 154618822656 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 221858 (mod 262144): B = 130857561874 (mod 154618822656), clock 34, endpoint 2950948001 + 3486784401 z. -/
def route1309 : Chain :=
  ⟨⟨130857561874, 154618822656⟩, 34, [], 34⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130857561874 154618822656 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 222142 (mod 262144): B = 131025071890 (mod 154618822656), clock 34, endpoint 109434278 + 129140163 z. -/
def route1310 : Chain :=
  ⟨⟨131025071890, 154618822656⟩, 34, [], 34⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131025071890 154618822656 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 222199 (mod 262144): B = 131058691858 (mod 154618822656), clock 34, endpoint 109462358 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨131058691858, 154618822656⟩, 34, [], 34⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131058691858 154618822656 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 222308 (mod 262144): B = 131122982674 (mod 154618822656), clock 34, endpoint 985644488 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨131122982674, 154618822656⟩, 34, [], 34⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131122982674 154618822656 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 222364 (mod 262144): B = 131156012818 (mod 154618822656), clock 34, endpoint 328630925 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨131156012818, 154618822656⟩, 34, [], 34⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131156012818 154618822656 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 222651 (mod 262144): B = 131325292306 (mod 154618822656), clock 34, endpoint 109685027 + 129140163 z. -/
def route1314 : Chain :=
  ⟨⟨131325292306, 154618822656⟩, 34, [], 34⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131325292306 154618822656 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 222802 (mod 262144): B = 131414355730 (mod 154618822656), clock 34, endpoint 2963504171 + 3486784401 z. -/
def route1315 : Chain :=
  ⟨⟨131414355730, 154618822656⟩, 34, [], 34⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131414355730 154618822656 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 223063 (mod 262144): B = 131568299794 (mod 154618822656), clock 34, endpoint 329663972 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨131568299794, 154618822656⟩, 34, [], 34⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131568299794 154618822656 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 223380 (mod 262144): B = 131755274002 (mod 154618822656), clock 34, endpoint 8913576494 + 10460353203 z. -/
def route1317 : Chain :=
  ⟨⟨131755274002, 154618822656⟩, 34, [], 34⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131755274002 154618822656 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 223487 (mod 262144): B = 131818385170 (mod 154618822656), clock 34, endpoint 2972615375 + 3486784401 z. -/
def route1318 : Chain :=
  ⟨⟨131818385170, 154618822656⟩, 34, [], 34⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131818385170 154618822656 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 223551 (mod 262144): B = 131856133906 (mod 154618822656), clock 34, endpoint 991155548 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨131856133906, 154618822656⟩, 34, [], 34⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131856133906 154618822656 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 223638 (mod 262144): B = 131907448594 (mod 154618822656), clock 34, endpoint 8923871486 + 10460353203 z. -/
def route1320 : Chain :=
  ⟨⟨131907448594, 154618822656⟩, 34, [], 34⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131907448594 154618822656 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 223659 (mod 262144): B = 131919834898 (mod 154618822656), clock 34, endpoint 991634384 + 1162261467 z. -/
def route1321 : Chain :=
  ⟨⟨131919834898, 154618822656⟩, 34, [], 34⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131919834898 154618822656 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 223866 (mod 262144): B = 132041928466 (mod 154618822656), clock 34, endpoint 8932969388 + 10460353203 z. -/
def route1322 : Chain :=
  ⟨⟨132041928466, 154618822656⟩, 34, [], 34⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132041928466 154618822656 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 223965 (mod 262144): B = 132100321042 (mod 154618822656), clock 34, endpoint 992991089 + 1162261467 z. -/
def route1323 : Chain :=
  ⟨⟨132100321042, 154618822656⟩, 34, [], 34⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132100321042 154618822656 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 224060 (mod 262144): B = 132156354322 (mod 154618822656), clock 34, endpoint 993412289 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨132156354322, 154618822656⟩, 34, [], 34⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132156354322 154618822656 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 224159 (mod 262144): B = 132214746898 (mod 154618822656), clock 34, endpoint 110427914 + 129140163 z. -/
def route1325 : Chain :=
  ⟨⟨132214746898, 154618822656⟩, 34, [], 34⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132214746898 154618822656 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 224226 (mod 262144): B = 132254265106 (mod 154618822656), clock 34, endpoint 2982444833 + 3486784401 z. -/
def route1326 : Chain :=
  ⟨⟨132254265106, 154618822656⟩, 34, [], 34⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132254265106 154618822656 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 224306 (mod 262144): B = 132301451026 (mod 154618822656), clock 34, endpoint 994502972 + 1162261467 z. -/
def route1327 : Chain :=
  ⟨⟨132301451026, 154618822656⟩, 34, [], 34⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132301451026 154618822656 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 224362 (mod 262144): B = 132334481170 (mod 154618822656), clock 34, endpoint 331583753 + 387420489 z. -/
def route1328 : Chain :=
  ⟨⟨132334481170, 154618822656⟩, 34, [], 34⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132334481170 154618822656 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 224501 (mod 262144): B = 132416466706 (mod 154618822656), clock 34, endpoint 995367539 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨132416466706, 154618822656⟩, 34, [], 34⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132416466706 154618822656 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 225085 (mod 262144): B = 132760923922 (mod 154618822656), clock 34, endpoint 332652269 + 387420489 z. -/
def route1330 : Chain :=
  ⟨⟨132760923922, 154618822656⟩, 34, [], 34⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132760923922 154618822656 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 225173 (mod 262144): B = 132812828434 (mod 154618822656), clock 34, endpoint 998346971 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨132812828434, 154618822656⟩, 34, [], 34⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132812828434 154618822656 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 225175 (mod 262144): B = 132814008082 (mod 154618822656), clock 34, endpoint 332785280 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨132814008082, 154618822656⟩, 34, [], 34⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132814008082 154618822656 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 225516 (mod 262144): B = 133015138066 (mod 154618822656), clock 34, endpoint 8998809473 + 10460353203 z. -/
def route1333 : Chain :=
  ⟨⟨133015138066, 154618822656⟩, 34, [], 34⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133015138066 154618822656 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 225518 (mod 262144): B = 133016317714 (mod 154618822656), clock 34, endpoint 333292196 + 387420489 z. -/
def route1334 : Chain :=
  ⟨⟨133016317714, 154618822656⟩, 34, [], 34⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133016317714 154618822656 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 225648 (mod 262144): B = 133092994834 (mod 154618822656), clock 34, endpoint 111161441 + 129140163 z. -/
def route1335 : Chain :=
  ⟨⟨133092994834, 154618822656⟩, 34, [], 34⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133092994834 154618822656 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 225707 (mod 262144): B = 133127794450 (mod 154618822656), clock 34, endpoint 3002143655 + 3486784401 z. -/
def route1336 : Chain :=
  ⟨⟨133127794450, 154618822656⟩, 34, [], 34⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133127794450 154618822656 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 225965 (mod 262144): B = 133279969042 (mod 154618822656), clock 34, endpoint 333952814 + 387420489 z. -/
def route1337 : Chain :=
  ⟨⟨133279969042, 154618822656⟩, 34, [], 34⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133279969042 154618822656 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 226271 (mod 262144): B = 133460455186 (mod 154618822656), clock 34, endpoint 111468350 + 129140163 z. -/
def route1338 : Chain :=
  ⟨⟨133460455186, 154618822656⟩, 34, [], 34⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133460455186 154618822656 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 226512 (mod 262144): B = 133602602770 (mod 154618822656), clock 34, endpoint 334761221 + 387420489 z. -/
def route1339 : Chain :=
  ⟨⟨133602602770, 154618822656⟩, 34, [], 34⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133602602770 154618822656 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 226767 (mod 262144): B = 133753007890 (mod 154618822656), clock 34, endpoint 1005414248 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨133753007890, 154618822656⟩, 34, [], 34⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133753007890 154618822656 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 226794 (mod 262144): B = 133768933138 (mod 154618822656), clock 34, endpoint 1005533957 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨133768933138, 154618822656⟩, 34, [], 34⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133768933138 154618822656 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 226850 (mod 262144): B = 133801963282 (mod 154618822656), clock 34, endpoint 335260748 + 387420489 z. -/
def route1342 : Chain :=
  ⟨⟨133801963282, 154618822656⟩, 34, [], 34⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133801963282 154618822656 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 227064 (mod 262144): B = 133928185618 (mod 154618822656), clock 34, endpoint 335577017 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨133928185618, 154618822656⟩, 34, [], 34⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133928185618 154618822656 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 227150 (mod 262144): B = 133978910482 (mod 154618822656), clock 34, endpoint 3021337037 + 3486784401 z. -/
def route1344 : Chain :=
  ⟨⟨133978910482, 154618822656⟩, 34, [], 34⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133978910482 154618822656 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 227380 (mod 262144): B = 134114570002 (mod 154618822656), clock 34, endpoint 3024396272 + 3486784401 z. -/
def route1345 : Chain :=
  ⟨⟨134114570002, 154618822656⟩, 34, [], 34⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134114570002 154618822656 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 227804 (mod 262144): B = 134364655378 (mod 154618822656), clock 34, endpoint 1010011970 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨134364655378, 154618822656⟩, 34, [], 34⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134364655378 154618822656 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 227868 (mod 262144): B = 134402404114 (mod 154618822656), clock 34, endpoint 336765242 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨134402404114, 154618822656⟩, 34, [], 34⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134402404114 154618822656 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 227990 (mod 262144): B = 134474362642 (mod 154618822656), clock 34, endpoint 3032509898 + 3486784401 z. -/
def route1348 : Chain :=
  ⟨⟨134474362642, 154618822656⟩, 34, [], 34⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134474362642 154618822656 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 228039 (mod 262144): B = 134503264018 (mod 154618822656), clock 34, endpoint 337017962 + 387420489 z. -/
def route1349 : Chain :=
  ⟨⟨134503264018, 154618822656⟩, 34, [], 34⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134503264018 154618822656 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 228063 (mod 262144): B = 134517419794 (mod 154618822656), clock 34, endpoint 337053431 + 387420489 z. -/
def route1350 : Chain :=
  ⟨⟨134517419794, 154618822656⟩, 34, [], 34⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134517419794 154618822656 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 228508 (mod 262144): B = 134779891474 (mod 154618822656), clock 34, endpoint 1013133278 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨134779891474, 154618822656⟩, 34, [], 34⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134779891474 154618822656 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 228658 (mod 262144): B = 134868365074 (mod 154618822656), clock 34, endpoint 3041394986 + 3486784401 z. -/
def route1352 : Chain :=
  ⟨⟨134868365074, 154618822656⟩, 34, [], 34⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134868365074 154618822656 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 229131 (mod 262144): B = 135147351826 (mod 154618822656), clock 34, endpoint 1015895459 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨135147351826, 154618822656⟩, 34, [], 34⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135147351826 154618822656 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 229282 (mod 262144): B = 135236415250 (mod 154618822656), clock 34, endpoint 1016564942 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨135236415250, 154618822656⟩, 34, [], 34⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135236415250 154618822656 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 229293 (mod 262144): B = 135242903314 (mod 154618822656), clock 34, endpoint 1016613713 + 1162261467 z. -/
def route1355 : Chain :=
  ⟨⟨135242903314, 154618822656⟩, 34, [], 34⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135242903314 154618822656 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 229452 (mod 262144): B = 135336685330 (mod 154618822656), clock 34, endpoint 339106223 + 387420489 z. -/
def route1356 : Chain :=
  ⟨⟨135336685330, 154618822656⟩, 34, [], 34⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135336685330 154618822656 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 229471 (mod 262144): B = 135347891986 (mod 154618822656), clock 34, endpoint 339134303 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨135347891986, 154618822656⟩, 34, [], 34⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135347891986 154618822656 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 229550 (mod 262144): B = 135394488082 (mod 154618822656), clock 34, endpoint 1017753167 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨135394488082, 154618822656⟩, 34, [], 34⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135394488082 154618822656 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 229695 (mod 262144): B = 135480012562 (mod 154618822656), clock 34, endpoint 3055188152 + 3486784401 z. -/
def route1359 : Chain :=
  ⟨⟨135480012562, 154618822656⟩, 34, [], 34⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135480012562 154618822656 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 229772 (mod 262144): B = 135525429010 (mod 154618822656), clock 34, endpoint 1018737443 + 1162261467 z. -/
def route1360 : Chain :=
  ⟨⟨135525429010, 154618822656⟩, 34, [], 34⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135525429010 154618822656 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 230096 (mod 262144): B = 135716531986 (mod 154618822656), clock 34, endpoint 113352662 + 129140163 z. -/
def route1361 : Chain :=
  ⟨⟨135716531986, 154618822656⟩, 34, [], 34⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135716531986 154618822656 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 230204 (mod 262144): B = 135780232978 (mod 154618822656), clock 34, endpoint 3061958375 + 3486784401 z. -/
def route1362 : Chain :=
  ⟨⟨135780232978, 154618822656⟩, 34, [], 34⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135780232978 154618822656 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 230358 (mod 262144): B = 135871065874 (mod 154618822656), clock 34, endpoint 3064006730 + 3486784401 z. -/
def route1363 : Chain :=
  ⟨⟨135871065874, 154618822656⟩, 34, [], 34⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135871065874 154618822656 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 231022 (mod 262144): B = 136262709010 (mod 154618822656), clock 34, endpoint 341426513 + 387420489 z. -/
def route1364 : Chain :=
  ⟨⟨136262709010, 154618822656⟩, 34, [], 34⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136262709010 154618822656 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 231474 (mod 262144): B = 136529309458 (mod 154618822656), clock 34, endpoint 342094520 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨136529309458, 154618822656⟩, 34, [], 34⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136529309458 154618822656 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 231512 (mod 262144): B = 136551722770 (mod 154618822656), clock 34, endpoint 342150680 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨136551722770, 154618822656⟩, 34, [], 34⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136551722770 154618822656 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 231514 (mod 262144): B = 136552902418 (mod 154618822656), clock 34, endpoint 3079382717 + 3486784401 z. -/
def route1367 : Chain :=
  ⟨⟨136552902418, 154618822656⟩, 34, [], 34⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136552902418 154618822656 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 231623 (mod 262144): B = 136617193234 (mod 154618822656), clock 34, endpoint 114104909 + 129140163 z. -/
def route1368 : Chain :=
  ⟨⟨136617193234, 154618822656⟩, 34, [], 34⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136617193234 154618822656 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 231807 (mod 262144): B = 136725720850 (mod 154618822656), clock 34, endpoint 342586658 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨136725720850, 154618822656⟩, 34, [], 34⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136725720850 154618822656 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 231959 (mod 262144): B = 136815374098 (mod 154618822656), clock 34, endpoint 342811298 + 387420489 z. -/
def route1370 : Chain :=
  ⟨⟨136815374098, 154618822656⟩, 34, [], 34⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136815374098 154618822656 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 231997 (mod 262144): B = 136837787410 (mod 154618822656), clock 34, endpoint 342867458 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨136837787410, 154618822656⟩, 34, [], 34⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136837787410 154618822656 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 232040 (mod 262144): B = 136863149842 (mod 154618822656), clock 34, endpoint 342931007 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨136863149842, 154618822656⟩, 34, [], 34⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136863149842 154618822656 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 232616 (mod 262144): B = 137202888466 (mod 154618822656), clock 34, endpoint 3094040450 + 3486784401 z. -/
def route1373 : Chain :=
  ⟨⟨137202888466, 154618822656⟩, 34, [], 34⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137202888466 154618822656 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 232749 (mod 262144): B = 137281335058 (mod 154618822656), clock 34, endpoint 3095809490 + 3486784401 z. -/
def route1374 : Chain :=
  ⟨⟨137281335058, 154618822656⟩, 34, [], 34⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137281335058 154618822656 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 232918 (mod 262144): B = 137381015314 (mod 154618822656), clock 34, endpoint 1032685787 + 1162261467 z. -/
def route1375 : Chain :=
  ⟨⟨137381015314, 154618822656⟩, 34, [], 34⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137381015314 154618822656 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 233194 (mod 262144): B = 137543806738 (mod 154618822656), clock 34, endpoint 1033909481 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨137543806738, 154618822656⟩, 34, [], 34⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137543806738 154618822656 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 233296 (mod 262144): B = 137603968786 (mod 154618822656), clock 34, endpoint 344787239 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨137603968786, 154618822656⟩, 34, [], 34⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137603968786 154618822656 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 233370 (mod 262144): B = 137647615762 (mod 154618822656), clock 34, endpoint 1034689808 + 1162261467 z. -/
def route1378 : Chain :=
  ⟨⟨137647615762, 154618822656⟩, 34, [], 34⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137647615762 154618822656 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 233735 (mod 262144): B = 137862901522 (mod 154618822656), clock 34, endpoint 115145345 + 129140163 z. -/
def route1379 : Chain :=
  ⟨⟨137862901522, 154618822656⟩, 34, [], 34⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137862901522 154618822656 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 233976 (mod 262144): B = 138005049106 (mod 154618822656), clock 34, endpoint 345792206 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨138005049106, 154618822656⟩, 34, [], 34⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138005049106 154618822656 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 234187 (mod 262144): B = 138129501970 (mod 154618822656), clock 34, endpoint 115368014 + 129140163 z. -/
def route1381 : Chain :=
  ⟨⟨138129501970, 154618822656⟩, 34, [], 34⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138129501970 154618822656 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 234255 (mod 262144): B = 138169610002 (mod 154618822656), clock 34, endpoint 3115840832 + 3486784401 z. -/
def route1382 : Chain :=
  ⟨⟨138169610002, 154618822656⟩, 34, [], 34⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138169610002 154618822656 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 234412 (mod 262144): B = 138262212370 (mod 154618822656), clock 34, endpoint 3117929093 + 3486784401 z. -/
def route1383 : Chain :=
  ⟨⟨138262212370, 154618822656⟩, 34, [], 34⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138262212370 154618822656 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 234428 (mod 262144): B = 138271649554 (mod 154618822656), clock 34, endpoint 346460213 + 387420489 z. -/
def route1384 : Chain :=
  ⟨⟨138271649554, 154618822656⟩, 34, [], 34⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138271649554 154618822656 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 234538 (mod 262144): B = 138336530194 (mod 154618822656), clock 34, endpoint 28076445200 + 31381059609 z. -/
def route1385 : Chain :=
  ⟨⟨138336530194, 154618822656⟩, 34, [], 34⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138336530194 154618822656 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 234696 (mod 262144): B = 138429722386 (mod 154618822656), clock 34, endpoint 115618763 + 129140163 z. -/
def route1386 : Chain :=
  ⟨⟨138429722386, 154618822656⟩, 34, [], 34⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138429722386 154618822656 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 234956 (mod 262144): B = 138583076626 (mod 154618822656), clock 34, endpoint 347240540 + 387420489 z. -/
def route1387 : Chain :=
  ⟨⟨138583076626, 154618822656⟩, 34, [], 34⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138583076626 154618822656 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 234980 (mod 262144): B = 138597232402 (mod 154618822656), clock 34, endpoint 347276009 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨138597232402, 154618822656⟩, 34, [], 34⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138597232402 154618822656 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 235068 (mod 262144): B = 138649136914 (mod 154618822656), clock 34, endpoint 1042218191 + 1162261467 z. -/
def route1389 : Chain :=
  ⟨⟨138649136914, 154618822656⟩, 34, [], 34⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138649136914 154618822656 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 235581 (mod 262144): B = 138951716626 (mod 154618822656), clock 34, endpoint 116054741 + 129140163 z. -/
def route1390 : Chain :=
  ⟨⟨138951716626, 154618822656⟩, 34, [], 34⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138951716626 154618822656 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 235682 (mod 262144): B = 139011288850 (mod 154618822656), clock 34, endpoint 1044940466 + 1162261467 z. -/
def route1391 : Chain :=
  ⟨⟨139011288850, 154618822656⟩, 34, [], 34⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139011288850 154618822656 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 235758 (mod 262144): B = 139056115474 (mod 154618822656), clock 34, endpoint 1045277426 + 1162261467 z. -/
def route1392 : Chain :=
  ⟨⟨139056115474, 154618822656⟩, 34, [], 34⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139056115474 154618822656 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 236464 (mod 262144): B = 139472531218 (mod 154618822656), clock 34, endpoint 349469201 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨139472531218, 154618822656⟩, 34, [], 34⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139472531218 154618822656 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 236490 (mod 262144): B = 139487866642 (mod 154618822656), clock 34, endpoint 3145568627 + 3486784401 z. -/
def route1394 : Chain :=
  ⟨⟨139487866642, 154618822656⟩, 34, [], 34⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139487866642 154618822656 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 236656 (mod 262144): B = 139585777426 (mod 154618822656), clock 34, endpoint 116584319 + 129140163 z. -/
def route1395 : Chain :=
  ⟨⟨139585777426, 154618822656⟩, 34, [], 34⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139585777426 154618822656 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 236783 (mod 262144): B = 139660685074 (mod 154618822656), clock 34, endpoint 349940648 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨139660685074, 154618822656⟩, 34, [], 34⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139660685074 154618822656 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 236900 (mod 262144): B = 139729694482 (mod 154618822656), clock 34, endpoint 3151022048 + 3486784401 z. -/
def route1397 : Chain :=
  ⟨⟨139729694482, 154618822656⟩, 34, [], 34⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139729694482 154618822656 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 237026 (mod 262144): B = 139804012306 (mod 154618822656), clock 34, endpoint 28374281795 + 31381059609 z. -/
def route1398 : Chain :=
  ⟨⟨139804012306, 154618822656⟩, 34, [], 34⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139804012306 154618822656 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 237051 (mod 262144): B = 139818757906 (mod 154618822656), clock 34, endpoint 116778908 + 129140163 z. -/
def route1399 : Chain :=
  ⟨⟨139818757906, 154618822656⟩, 34, [], 34⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139818757906 154618822656 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 237102 (mod 262144): B = 139848838930 (mod 154618822656), clock 34, endpoint 3153708857 + 3486784401 z. -/
def route1400 : Chain :=
  ⟨⟨139848838930, 154618822656⟩, 34, [], 34⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139848838930 154618822656 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 237236 (mod 262144): B = 139927875346 (mod 154618822656), clock 34, endpoint 1051830398 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨139927875346, 154618822656⟩, 34, [], 34⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139927875346 154618822656 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 237328 (mod 262144): B = 139982139154 (mod 154618822656), clock 34, endpoint 9470144666 + 10460353203 z. -/
def route1402 : Chain :=
  ⟨⟨139982139154, 154618822656⟩, 34, [], 34⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139982139154 154618822656 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 237412 (mod 262144): B = 140031684370 (mod 154618822656), clock 34, endpoint 1052610725 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨140031684370, 154618822656⟩, 34, [], 34⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140031684370 154618822656 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 237560 (mod 262144): B = 140118978322 (mod 154618822656), clock 34, endpoint 117029657 + 129140163 z. -/
def route1404 : Chain :=
  ⟨⟨140118978322, 154618822656⟩, 34, [], 34⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140118978322 154618822656 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 237579 (mod 262144): B = 140130184978 (mod 154618822656), clock 34, endpoint 117039017 + 129140163 z. -/
def route1405 : Chain :=
  ⟨⟨140130184978, 154618822656⟩, 34, [], 34⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140130184978 154618822656 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 237902 (mod 262144): B = 140320698130 (mod 154618822656), clock 34, endpoint 1054783226 + 1162261467 z. -/
def route1406 : Chain :=
  ⟨⟨140320698130, 154618822656⟩, 34, [], 34⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140320698130 154618822656 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 237951 (mod 262144): B = 140349599506 (mod 154618822656), clock 34, endpoint 1055000477 + 1162261467 z. -/
def route1407 : Chain :=
  ⟨⟨140349599506, 154618822656⟩, 34, [], 34⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140349599506 154618822656 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 237959 (mod 262144): B = 140354318098 (mod 154618822656), clock 34, endpoint 117226217 + 129140163 z. -/
def route1408 : Chain :=
  ⟨⟨140354318098, 154618822656⟩, 34, [], 34⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140354318098 154618822656 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 238120 (mod 262144): B = 140449279762 (mod 154618822656), clock 34, endpoint 3167249303 + 3486784401 z. -/
def route1409 : Chain :=
  ⟨⟨140449279762, 154618822656⟩, 34, [], 34⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140449279762 154618822656 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 238443 (mod 262144): B = 140639792914 (mod 154618822656), clock 34, endpoint 352393949 + 387420489 z. -/
def route1410 : Chain :=
  ⟨⟨140639792914, 154618822656⟩, 34, [], 34⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140639792914 154618822656 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 238610 (mod 262144): B = 140738293522 (mod 154618822656), clock 34, endpoint 3173766806 + 3486784401 z. -/
def route1411 : Chain :=
  ⟨⟨140738293522, 154618822656⟩, 34, [], 34⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140738293522 154618822656 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 238635 (mod 262144): B = 140753039122 (mod 154618822656), clock 34, endpoint 117559235 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨140753039122, 154618822656⟩, 34, [], 34⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140753039122 154618822656 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 238788 (mod 262144): B = 140843282194 (mod 154618822656), clock 34, endpoint 9528403160 + 10460353203 z. -/
def route1413 : Chain :=
  ⟨⟨140843282194, 154618822656⟩, 34, [], 34⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140843282194 154618822656 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 238978 (mod 262144): B = 140955348754 (mod 154618822656), clock 34, endpoint 3178661582 + 3486784401 z. -/
def route1414 : Chain :=
  ⟨⟨140955348754, 154618822656⟩, 34, [], 34⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140955348754 154618822656 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 239130 (mod 262144): B = 141045002002 (mod 154618822656), clock 34, endpoint 9542050013 + 10460353203 z. -/
def route1415 : Chain :=
  ⟨⟨141045002002, 154618822656⟩, 34, [], 34⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141045002002 154618822656 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 239567 (mod 262144): B = 141302755090 (mod 154618822656), clock 34, endpoint 1062165296 + 1162261467 z. -/
def route1416 : Chain :=
  ⟨⟨141302755090, 154618822656⟩, 34, [], 34⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141302755090 154618822656 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 239892 (mod 262144): B = 141494447890 (mod 154618822656), clock 34, endpoint 1063606241 + 1162261467 z. -/
def route1417 : Chain :=
  ⟨⟨141494447890, 154618822656⟩, 34, [], 34⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141494447890 154618822656 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 240103 (mod 262144): B = 141618900754 (mod 154618822656), clock 34, endpoint 354847250 + 387420489 z. -/
def route1418 : Chain :=
  ⟨⟨141618900754, 154618822656⟩, 34, [], 34⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141618900754 154618822656 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 240446 (mod 262144): B = 141821210386 (mod 154618822656), clock 34, endpoint 355354166 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨141821210386, 154618822656⟩, 34, [], 34⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141821210386 154618822656 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 240503 (mod 262144): B = 141854830354 (mod 154618822656), clock 34, endpoint 355438406 + 387420489 z. -/
def route1420 : Chain :=
  ⟨⟨141854830354, 154618822656⟩, 34, [], 34⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141854830354 154618822656 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 240760 (mod 262144): B = 142006415122 (mod 154618822656), clock 34, endpoint 355818224 + 387420489 z. -/
def route1421 : Chain :=
  ⟨⟨142006415122, 154618822656⟩, 34, [], 34⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142006415122 154618822656 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 240967 (mod 262144): B = 142128508690 (mod 154618822656), clock 34, endpoint 1068372443 + 1162261467 z. -/
def route1422 : Chain :=
  ⟨⟨142128508690, 154618822656⟩, 34, [], 34⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142128508690 154618822656 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 241343 (mod 262144): B = 142350282514 (mod 154618822656), clock 34, endpoint 9630355538 + 10460353203 z. -/
def route1423 : Chain :=
  ⟨⟨142350282514, 154618822656⟩, 34, [], 34⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142350282514 154618822656 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 241714 (mod 262144): B = 142569107218 (mod 154618822656), clock 34, endpoint 1071684398 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨142569107218, 154618822656⟩, 34, [], 34⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142569107218 154618822656 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 241778 (mod 262144): B = 142606855954 (mod 154618822656), clock 34, endpoint 357322718 + 387420489 z. -/
def route1425 : Chain :=
  ⟨⟨142606855954, 154618822656⟩, 34, [], 34⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142606855954 154618822656 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 241871 (mod 262144): B = 142661709586 (mod 154618822656), clock 34, endpoint 1072380485 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨142661709586, 154618822656⟩, 34, [], 34⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142661709586 154618822656 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 241992 (mod 262144): B = 142733078290 (mod 154618822656), clock 34, endpoint 357638987 + 387420489 z. -/
def route1427 : Chain :=
  ⟨⟨142733078290, 154618822656⟩, 34, [], 34⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142733078290 154618822656 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 242103 (mod 262144): B = 142798548754 (mod 154618822656), clock 34, endpoint 119267678 + 129140163 z. -/
def route1428 : Chain :=
  ⟨⟨142798548754, 154618822656⟩, 34, [], 34⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142798548754 154618822656 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 242388 (mod 262144): B = 142966648594 (mod 154618822656), clock 34, endpoint 1074672695 + 1162261467 z. -/
def route1429 : Chain :=
  ⟨⟨142966648594, 154618822656⟩, 34, [], 34⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142966648594 154618822656 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 242437 (mod 262144): B = 142995549970 (mod 154618822656), clock 34, endpoint 1074889946 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨142995549970, 154618822656⟩, 34, [], 34⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142995549970 154618822656 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 242444 (mod 262144): B = 142999678738 (mod 154618822656), clock 34, endpoint 358306994 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨142999678738, 154618822656⟩, 34, [], 34⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142999678738 154618822656 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 242591 (mod 262144): B = 143086382866 (mod 154618822656), clock 34, endpoint 358524245 + 387420489 z. -/
def route1432 : Chain :=
  ⟨⟨143086382866, 154618822656⟩, 34, [], 34⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143086382866 154618822656 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 242927 (mod 262144): B = 143284563730 (mod 154618822656), clock 34, endpoint 1077062447 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨143284563730, 154618822656⟩, 34, [], 34⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143284563730 154618822656 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 242967 (mod 262144): B = 143308156690 (mod 154618822656), clock 34, endpoint 359079932 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨143308156690, 154618822656⟩, 34, [], 34⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143308156690 154618822656 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 243424 (mod 262144): B = 143577706258 (mod 154618822656), clock 34, endpoint 359755328 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨143577706258, 154618822656⟩, 34, [], 34⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143577706258 154618822656 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 243687 (mod 262144): B = 143732829970 (mod 154618822656), clock 34, endpoint 120048005 + 129140163 z. -/
def route1436 : Chain :=
  ⟨⟨143732829970, 154618822656⟩, 34, [], 34⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143732829970 154618822656 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 243719 (mod 262144): B = 143751704338 (mod 154618822656), clock 34, endpoint 3241721756 + 3486784401 z. -/
def route1437 : Chain :=
  ⟨⟨143751704338, 154618822656⟩, 34, [], 34⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143751704338 154618822656 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 243914 (mod 262144): B = 143866720018 (mod 154618822656), clock 34, endpoint 360479495 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨143866720018, 154618822656⟩, 34, [], 34⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143866720018 154618822656 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 244106 (mod 262144): B = 143979966226 (mod 154618822656), clock 34, endpoint 9740607743 + 10460353203 z. -/
def route1439 : Chain :=
  ⟨⟨143979966226, 154618822656⟩, 34, [], 34⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143979966226 154618822656 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 244186 (mod 262144): B = 144027152146 (mod 154618822656), clock 34, endpoint 9743799989 + 10460353203 z. -/
def route1440 : Chain :=
  ⟨⟨144027152146, 154618822656⟩, 34, [], 34⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144027152146 154618822656 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 244314 (mod 262144): B = 144102649618 (mod 154618822656), clock 34, endpoint 29246722751 + 31381059609 z. -/
def route1441 : Chain :=
  ⟨⟨144102649618, 154618822656⟩, 34, [], 34⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144102649618 154618822656 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 244364 (mod 262144): B = 144132140818 (mod 154618822656), clock 34, endpoint 3250300913 + 3486784401 z. -/
def route1442 : Chain :=
  ⟨⟨144132140818, 154618822656⟩, 34, [], 34⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144132140818 154618822656 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 244380 (mod 262144): B = 144141578002 (mod 154618822656), clock 34, endpoint 361168193 + 387420489 z. -/
def route1443 : Chain :=
  ⟨⟨144141578002, 154618822656⟩, 34, [], 34⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144141578002 154618822656 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 244490 (mod 262144): B = 144206458642 (mod 154618822656), clock 34, endpoint 29267791580 + 31381059609 z. -/
def route1444 : Chain :=
  ⟨⟨144206458642, 154618822656⟩, 34, [], 34⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144206458642 154618822656 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 244648 (mod 262144): B = 144299650834 (mod 154618822656), clock 34, endpoint 3254078405 + 3486784401 z. -/
def route1445 : Chain :=
  ⟨⟨144299650834, 154618822656⟩, 34, [], 34⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144299650834 154618822656 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 244876 (mod 262144): B = 144434130706 (mod 154618822656), clock 34, endpoint 1085703680 + 1162261467 z. -/
def route1446 : Chain :=
  ⟨⟨144434130706, 154618822656⟩, 34, [], 34⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144434130706 154618822656 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 245213 (mod 262144): B = 144632901394 (mod 154618822656), clock 34, endpoint 3261593486 + 3486784401 z. -/
def route1447 : Chain :=
  ⟨⟨144632901394, 154618822656⟩, 34, [], 34⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144632901394 154618822656 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 245290 (mod 262144): B = 144678317842 (mod 154618822656), clock 34, endpoint 9787852991 + 10460353203 z. -/
def route1448 : Chain :=
  ⟨⟨144678317842, 154618822656⟩, 34, [], 34⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144678317842 154618822656 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 245526 (mod 262144): B = 144817516306 (mod 154618822656), clock 34, endpoint 3265756706 + 3486784401 z. -/
def route1449 : Chain :=
  ⟨⟨144817516306, 154618822656⟩, 34, [], 34⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144817516306 154618822656 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 245684 (mod 262144): B = 144910708498 (mod 154618822656), clock 34, endpoint 3267858269 + 3486784401 z. -/
def route1450 : Chain :=
  ⟨⟨144910708498, 154618822656⟩, 34, [], 34⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144910708498 154618822656 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 245931 (mod 262144): B = 145056395026 (mod 154618822656), clock 34, endpoint 363460403 + 387420489 z. -/
def route1451 : Chain :=
  ⟨⟨145056395026, 154618822656⟩, 34, [], 34⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145056395026 154618822656 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 246032 (mod 262144): B = 145115967250 (mod 154618822656), clock 34, endpoint 1090829009 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨145115967250, 154618822656⟩, 34, [], 34⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145115967250 154618822656 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 246061 (mod 262144): B = 145133072146 (mod 154618822656), clock 34, endpoint 121217510 + 129140163 z. -/
def route1453 : Chain :=
  ⟨⟨145133072146, 154618822656⟩, 34, [], 34⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145133072146 154618822656 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 246252 (mod 262144): B = 145245728530 (mod 154618822656), clock 34, endpoint 9826239755 + 10460353203 z. -/
def route1454 : Chain :=
  ⟨⟨145245728530, 154618822656⟩, 34, [], 34⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145245728530 154618822656 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 246402 (mod 262144): B = 145334202130 (mod 154618822656), clock 34, endpoint 364156490 + 387420489 z. -/
def route1455 : Chain :=
  ⟨⟨145334202130, 154618822656⟩, 34, [], 34⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145334202130 154618822656 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 246442 (mod 262144): B = 145357795090 (mod 154618822656), clock 34, endpoint 3277940447 + 3486784401 z. -/
def route1456 : Chain :=
  ⟨⟨145357795090, 154618822656⟩, 34, [], 34⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145357795090 154618822656 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 246551 (mod 262144): B = 145422085906 (mod 154618822656), clock 34, endpoint 121458899 + 129140163 z. -/
def route1457 : Chain :=
  ⟨⟨145422085906, 154618822656⟩, 34, [], 34⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145422085906 154618822656 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 246594 (mod 262144): B = 145447448338 (mod 154618822656), clock 34, endpoint 9839886608 + 10460353203 z. -/
def route1458 : Chain :=
  ⟨⟨145447448338, 154618822656⟩, 34, [], 34⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145447448338 154618822656 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 246893 (mod 262144): B = 145623805714 (mod 154618822656), clock 34, endpoint 121627379 + 129140163 z. -/
def route1459 : Chain :=
  ⟨⟨145623805714, 154618822656⟩, 34, [], 34⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145623805714 154618822656 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 246949 (mod 262144): B = 145656835858 (mod 154618822656), clock 34, endpoint 364964897 + 387420489 z. -/
def route1460 : Chain :=
  ⟨⟨145656835858, 154618822656⟩, 34, [], 34⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145656835858 154618822656 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 246978 (mod 262144): B = 145673940754 (mod 154618822656), clock 34, endpoint 29565628175 + 31381059609 z. -/
def route1461 : Chain :=
  ⟨⟨145673940754, 154618822656⟩, 34, [], 34⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145673940754 154618822656 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 247066 (mod 262144): B = 145725845266 (mod 154618822656), clock 34, endpoint 9858720863 + 10460353203 z. -/
def route1462 : Chain :=
  ⟨⟨145725845266, 154618822656⟩, 34, [], 34⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145725845266 154618822656 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 247111 (mod 262144): B = 145752387346 (mod 154618822656), clock 34, endpoint 3286838837 + 3486784401 z. -/
def route1463 : Chain :=
  ⟨⟨145752387346, 154618822656⟩, 34, [], 34⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145752387346 154618822656 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 247188 (mod 262144): B = 145797803794 (mod 154618822656), clock 34, endpoint 1095954338 + 1162261467 z. -/
def route1464 : Chain :=
  ⟨⟨145797803794, 154618822656⟩, 34, [], 34⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145797803794 154618822656 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 247242 (mod 262144): B = 145829654290 (mod 154618822656), clock 34, endpoint 9865743806 + 10460353203 z. -/
def route1465 : Chain :=
  ⟨⟨145829654290, 154618822656⟩, 34, [], 34⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145829654290 154618822656 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 247420 (mod 262144): B = 145934642962 (mod 154618822656), clock 34, endpoint 365660984 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨145934642962, 154618822656⟩, 34, [], 34⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145934642962 154618822656 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 247450 (mod 262144): B = 145952337682 (mod 154618822656), clock 34, endpoint 3291347882 + 3486784401 z. -/
def route1467 : Chain :=
  ⟨⟨145952337682, 154618822656⟩, 34, [], 34⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145952337682 154618822656 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 247677 (mod 262144): B = 146086227730 (mod 154618822656), clock 34, endpoint 3294367220 + 3486784401 z. -/
def route1468 : Chain :=
  ⟨⟨146086227730, 154618822656⟩, 34, [], 34⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146086227730 154618822656 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 247778 (mod 262144): B = 146145799954 (mod 154618822656), clock 34, endpoint 9887131856 + 10460353203 z. -/
def route1469 : Chain :=
  ⟨⟨146145799954, 154618822656⟩, 34, [], 34⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146145799954 154618822656 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 247854 (mod 262144): B = 146190626578 (mod 154618822656), clock 34, endpoint 1098907166 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨146190626578, 154618822656⟩, 34, [], 34⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146190626578 154618822656 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 248336 (mod 262144): B = 146474921746 (mod 154618822656), clock 34, endpoint 1101044198 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨146474921746, 154618822656⟩, 34, [], 34⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146474921746 154618822656 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 248357 (mod 262144): B = 146487308050 (mod 154618822656), clock 34, endpoint 367045769 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨146487308050, 154618822656⟩, 34, [], 34⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146487308050 154618822656 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 248549 (mod 262144): B = 146600554258 (mod 154618822656), clock 34, endpoint 122443175 + 129140163 z. -/
def route1473 : Chain :=
  ⟨⟨146600554258, 154618822656⟩, 34, [], 34⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146600554258 154618822656 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 248663 (mod 262144): B = 146667794194 (mod 154618822656), clock 34, endpoint 122499335 + 129140163 z. -/
def route1474 : Chain :=
  ⟨⟨146667794194, 154618822656⟩, 34, [], 34⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146667794194 154618822656 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 248669 (mod 262144): B = 146671333138 (mod 154618822656), clock 34, endpoint 1102520612 + 1162261467 z. -/
def route1475 : Chain :=
  ⟨⟨146671333138, 154618822656⟩, 34, [], 34⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146671333138 154618822656 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 248872 (mod 262144): B = 146791067410 (mod 154618822656), clock 34, endpoint 1103420648 + 1162261467 z. -/
def route1476 : Chain :=
  ⟨⟨146791067410, 154618822656⟩, 34, [], 34⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146791067410 154618822656 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 248930 (mod 262144): B = 146825277202 (mod 154618822656), clock 34, endpoint 3311033402 + 3486784401 z. -/
def route1477 : Chain :=
  ⟨⟨146825277202, 154618822656⟩, 34, [], 34⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146825277202 154618822656 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 249205 (mod 262144): B = 146987478802 (mod 154618822656), clock 34, endpoint 1104897062 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨146987478802, 154618822656⟩, 34, [], 34⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146987478802 154618822656 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 249418 (mod 262144): B = 147113111314 (mod 154618822656), clock 34, endpoint 9952572908 + 10460353203 z. -/
def route1479 : Chain :=
  ⟨⟨147113111314, 154618822656⟩, 34, [], 34⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147113111314 154618822656 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 249456 (mod 262144): B = 147135524626 (mod 154618822656), clock 34, endpoint 368669972 + 387420489 z. -/
def route1480 : Chain :=
  ⟨⟨147135524626, 154618822656⟩, 34, [], 34⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147135524626 154618822656 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 249519 (mod 262144): B = 147172683538 (mod 154618822656), clock 34, endpoint 1106289236 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨147172683538, 154618822656⟩, 34, [], 34⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147172683538 154618822656 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 249544 (mod 262144): B = 147187429138 (mod 154618822656), clock 34, endpoint 1106400080 + 1162261467 z. -/
def route1482 : Chain :=
  ⟨⟨147187429138, 154618822656⟩, 34, [], 34⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147187429138 154618822656 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 249730 (mod 262144): B = 147297136402 (mod 154618822656), clock 34, endpoint 9965022671 + 10460353203 z. -/
def route1483 : Chain :=
  ⟨⟨147297136402, 154618822656⟩, 34, [], 34⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147297136402 154618822656 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 249884 (mod 262144): B = 147387969298 (mod 154618822656), clock 34, endpoint 369302510 + 387420489 z. -/
def route1484 : Chain :=
  ⟨⟨147387969298, 154618822656⟩, 34, [], 34⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147387969298 154618822656 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 249901 (mod 262144): B = 147397996306 (mod 154618822656), clock 34, endpoint 1107982901 + 1162261467 z. -/
def route1485 : Chain :=
  ⟨⟨147397996306, 154618822656⟩, 34, [], 34⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147397996306 154618822656 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 250031 (mod 262144): B = 147474673426 (mod 154618822656), clock 34, endpoint 3325677833 + 3486784401 z. -/
def route1486 : Chain :=
  ⟨⟨147474673426, 154618822656⟩, 34, [], 34⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147474673426 154618822656 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 250055 (mod 262144): B = 147488829202 (mod 154618822656), clock 34, endpoint 369555230 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨147488829202, 154618822656⟩, 34, [], 34⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147488829202 154618822656 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 250277 (mod 262144): B = 147619770130 (mod 154618822656), clock 34, endpoint 9986849660 + 10460353203 z. -/
def route1488 : Chain :=
  ⟨⟨147619770130, 154618822656⟩, 34, [], 34⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147619770130 154618822656 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 250336 (mod 262144): B = 147654569746 (mod 154618822656), clock 34, endpoint 369970517 + 387420489 z. -/
def route1489 : Chain :=
  ⟨⟨147654569746, 154618822656⟩, 34, [], 34⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147654569746 154618822656 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 250455 (mod 262144): B = 147724758802 (mod 154618822656), clock 34, endpoint 370146386 + 387420489 z. -/
def route1490 : Chain :=
  ⟨⟨147724758802, 154618822656⟩, 34, [], 34⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147724758802 154618822656 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 250650 (mod 262144): B = 147839774482 (mod 154618822656), clock 34, endpoint 3333911168 + 3486784401 z. -/
def route1491 : Chain :=
  ⟨⟨147839774482, 154618822656⟩, 34, [], 34⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147839774482 154618822656 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 250667 (mod 262144): B = 147849801490 (mod 154618822656), clock 34, endpoint 1111379096 + 1162261467 z. -/
def route1492 : Chain :=
  ⟨⟨147849801490, 154618822656⟩, 34, [], 34⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147849801490 154618822656 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 250826 (mod 262144): B = 147943583506 (mod 154618822656), clock 34, endpoint 3336252149 + 3486784401 z. -/
def route1493 : Chain :=
  ⟨⟨147943583506, 154618822656⟩, 34, [], 34⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147943583506 154618822656 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 250878 (mod 262144): B = 147974254354 (mod 154618822656), clock 34, endpoint 1112314601 + 1162261467 z. -/
def route1494 : Chain :=
  ⟨⟨147974254354, 154618822656⟩, 34, [], 34⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147974254354 154618822656 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 250900 (mod 262144): B = 147987230482 (mod 154618822656), clock 34, endpoint 1112412143 + 1162261467 z. -/
def route1495 : Chain :=
  ⟨⟨147987230482, 154618822656⟩, 34, [], 34⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147987230482 154618822656 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 251435 (mod 262144): B = 148302786322 (mod 154618822656), clock 34, endpoint 371594720 + 387420489 z. -/
def route1496 : Chain :=
  ⟨⟨148302786322, 154618822656⟩, 34, [], 34⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148302786322 154618822656 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 251527 (mod 262144): B = 148357050130 (mod 154618822656), clock 34, endpoint 123910229 + 129140163 z. -/
def route1497 : Chain :=
  ⟨⟨148357050130, 154618822656⟩, 34, [], 34⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148357050130 154618822656 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 251711 (mod 262144): B = 148465577746 (mod 154618822656), clock 34, endpoint 372002618 + 387420489 z. -/
def route1498 : Chain :=
  ⟨⟨148465577746, 154618822656⟩, 34, [], 34⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148465577746 154618822656 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 251863 (mod 262144): B = 148555230994 (mod 154618822656), clock 34, endpoint 372227258 + 387420489 z. -/
def route1499 : Chain :=
  ⟨⟨148555230994, 154618822656⟩, 34, [], 34⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148555230994 154618822656 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 251906 (mod 262144): B = 148580593426 (mod 154618822656), clock 34, endpoint 10051851773 + 10460353203 z. -/
def route1500 : Chain :=
  ⟨⟨148580593426, 154618822656⟩, 34, [], 34⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148580593426 154618822656 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 251925 (mod 262144): B = 148591800082 (mod 154618822656), clock 34, endpoint 372318887 + 387420489 z. -/
def route1501 : Chain :=
  ⟨⟨148591800082, 154618822656⟩, 34, [], 34⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148591800082 154618822656 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 252042 (mod 262144): B = 148660809490 (mod 154618822656), clock 34, endpoint 10057278593 + 10460353203 z. -/
def route1502 : Chain :=
  ⟨⟨148660809490, 154618822656⟩, 34, [], 34⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148660809490 154618822656 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 252084 (mod 262144): B = 148685582098 (mod 154618822656), clock 34, endpoint 3352984841 + 3486784401 z. -/
def route1503 : Chain :=
  ⟨⟨148685582098, 154618822656⟩, 34, [], 34⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148685582098 154618822656 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 252239 (mod 262144): B = 148777004818 (mod 154618822656), clock 34, endpoint 372782945 + 387420489 z. -/
def route1504 : Chain :=
  ⟨⟨148777004818, 154618822656⟩, 34, [], 34⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148777004818 154618822656 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 252250 (mod 262144): B = 148783492882 (mod 154618822656), clock 34, endpoint 3355192811 + 3486784401 z. -/
def route1505 : Chain :=
  ⟨⟨148783492882, 154618822656⟩, 34, [], 34⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148783492882 154618822656 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 252862 (mod 262144): B = 149144465170 (mod 154618822656), clock 34, endpoint 373703672 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨149144465170, 154618822656⟩, 34, [], 34⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149144465170 154618822656 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 252916 (mod 262144): B = 149176315666 (mod 154618822656), clock 34, endpoint 3364051295 + 3486784401 z. -/
def route1507 : Chain :=
  ⟨⟨149176315666, 154618822656⟩, 34, [], 34⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149176315666 154618822656 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 252919 (mod 262144): B = 149178085138 (mod 154618822656), clock 34, endpoint 373787912 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨149178085138, 154618822656⟩, 34, [], 34⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149178085138 154618822656 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 253314 (mod 262144): B = 149411065618 (mod 154618822656), clock 34, endpoint 3369345104 + 3486784401 z. -/
def route1509 : Chain :=
  ⟨⟨149411065618, 154618822656⟩, 34, [], 34⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149411065618 154618822656 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 253371 (mod 262144): B = 149444685586 (mod 154618822656), clock 34, endpoint 374455919 + 387420489 z. -/
def route1510 : Chain :=
  ⟨⟨149444685586, 154618822656⟩, 34, [], 34⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149444685586 154618822656 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 253664 (mod 262144): B = 149617504018 (mod 154618822656), clock 34, endpoint 1124666822 + 1162261467 z. -/
def route1511 : Chain :=
  ⟨⟨149617504018, 154618822656⟩, 34, [], 34⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149617504018 154618822656 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 253802 (mod 262144): B = 149698899730 (mod 154618822656), clock 34, endpoint 1125278669 + 1162261467 z. -/
def route1512 : Chain :=
  ⟨⟨149698899730, 154618822656⟩, 34, [], 34⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149698899730 154618822656 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 254154 (mod 262144): B = 149906517778 (mod 154618822656), clock 34, endpoint 1126839323 + 1162261467 z. -/
def route1513 : Chain :=
  ⟨⟨149906517778, 154618822656⟩, 34, [], 34⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149906517778 154618822656 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 254356 (mod 262144): B = 150025662226 (mod 154618822656), clock 34, endpoint 375911642 + 387420489 z. -/
def route1514 : Chain :=
  ⟨⟨150025662226, 154618822656⟩, 34, [], 34⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150025662226 154618822656 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 254530 (mod 262144): B = 150128291602 (mod 154618822656), clock 34, endpoint 10156557458 + 10460353203 z. -/
def route1515 : Chain :=
  ⟨⟨150128291602, 154618822656⟩, 34, [], 34⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150128291602 154618822656 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 254572 (mod 262144): B = 150153064210 (mod 154618822656), clock 34, endpoint 3386077796 + 3486784401 z. -/
def route1516 : Chain :=
  ⟨⟨150153064210, 154618822656⟩, 34, [], 34⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150153064210 154618822656 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 254682 (mod 262144): B = 150217944850 (mod 154618822656), clock 34, endpoint 30487868174 + 31381059609 z. -/
def route1517 : Chain :=
  ⟨⟨150217944850, 154618822656⟩, 34, [], 34⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150217944850 154618822656 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 254828 (mod 262144): B = 150304059154 (mod 154618822656), clock 34, endpoint 1129827620 + 1162261467 z. -/
def route1518 : Chain :=
  ⟨⟨150304059154, 154618822656⟩, 34, [], 34⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150304059154 154618822656 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 255196 (mod 262144): B = 150521114386 (mod 154618822656), clock 34, endpoint 91648196192 + 94143178827 z. -/
def route1519 : Chain :=
  ⟨⟨150521114386, 154618822656⟩, 34, [], 34⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150521114386 154618822656 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 255318 (mod 262144): B = 150593072914 (mod 154618822656), clock 34, endpoint 1132000121 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨150593072914, 154618822656⟩, 34, [], 34⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150593072914 154618822656 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 255485 (mod 262144): B = 150691573522 (mod 154618822656), clock 34, endpoint 125860061 + 129140163 z. -/
def route1521 : Chain :=
  ⟨⟨150691573522, 154618822656⟩, 34, [], 34⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150691573522 154618822656 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 255517 (mod 262144): B = 150710447890 (mod 154618822656), clock 34, endpoint 3398647268 + 3486784401 z. -/
def route1522 : Chain :=
  ⟨⟨150710447890, 154618822656⟩, 34, [], 34⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150710447890 154618822656 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 255626 (mod 262144): B = 150774738706 (mod 154618822656), clock 34, endpoint 3400097078 + 3486784401 z. -/
def route1523 : Chain :=
  ⟨⟨150774738706, 154618822656⟩, 34, [], 34⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150774738706 154618822656 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 255819 (mod 262144): B = 150888574738 (mod 154618822656), clock 34, endpoint 10207992539 + 10460353203 z. -/
def route1524 : Chain :=
  ⟨⟨150888574738, 154618822656⟩, 34, [], 34⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150888574738 154618822656 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 256015 (mod 262144): B = 151004180242 (mod 154618822656), clock 34, endpoint 3405271178 + 3486784401 z. -/
def route1525 : Chain :=
  ⟨⟨151004180242, 154618822656⟩, 34, [], 34⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151004180242 154618822656 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 256178 (mod 262144): B = 151100321554 (mod 154618822656), clock 34, endpoint 378604361 + 387420489 z. -/
def route1526 : Chain :=
  ⟨⟨151100321554, 154618822656⟩, 34, [], 34⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151100321554 154618822656 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 256290 (mod 262144): B = 151166381842 (mod 154618822656), clock 34, endpoint 1136309654 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨151166381842, 154618822656⟩, 34, [], 34⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151166381842 154618822656 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 256368 (mod 262144): B = 151212388114 (mod 154618822656), clock 34, endpoint 378885161 + 387420489 z. -/
def route1528 : Chain :=
  ⟨⟨151212388114, 154618822656⟩, 34, [], 34⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151212388114 154618822656 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 256446 (mod 262144): B = 151258394386 (mod 154618822656), clock 34, endpoint 126333479 + 129140163 z. -/
def route1529 : Chain :=
  ⟨⟨151258394386, 154618822656⟩, 34, [], 34⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151258394386 154618822656 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 256642 (mod 262144): B = 151373999890 (mod 154618822656), clock 34, endpoint 1137870308 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨151373999890, 154618822656⟩, 34, [], 34⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151373999890 154618822656 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 256844 (mod 262144): B = 151493144338 (mod 154618822656), clock 34, endpoint 379588637 + 387420489 z. -/
def route1531 : Chain :=
  ⟨⟨151493144338, 154618822656⟩, 34, [], 34⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151493144338 154618822656 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 257031 (mod 262144): B = 151603441426 (mod 154618822656), clock 34, endpoint 126621668 + 129140163 z. -/
def route1532 : Chain :=
  ⟨⟨151603441426, 154618822656⟩, 34, [], 34⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151603441426 154618822656 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 257120 (mod 262144): B = 151655935762 (mod 154618822656), clock 34, endpoint 3419968817 + 3486784401 z. -/
def route1533 : Chain :=
  ⟨⟨151655935762, 154618822656⟩, 34, [], 34⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151655935762 154618822656 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 257483 (mod 262144): B = 151870041874 (mod 154618822656), clock 34, endpoint 126844337 + 129140163 z. -/
def route1534 : Chain :=
  ⟨⟨151870041874, 154618822656⟩, 34, [], 34⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151870041874 154618822656 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 257855 (mod 262144): B = 152089456402 (mod 154618822656), clock 34, endpoint 1143248357 + 1162261467 z. -/
def route1535 : Chain :=
  ⟨⟨152089456402, 154618822656⟩, 34, [], 34⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152089456402 154618822656 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 258074 (mod 262144): B = 152218627858 (mod 154618822656), clock 34, endpoint 1144219331 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨152218627858, 154618822656⟩, 34, [], 34⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152218627858 154618822656 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 258114 (mod 262144): B = 152242220818 (mod 154618822656), clock 34, endpoint 3433190033 + 3486784401 z. -/
def route1537 : Chain :=
  ⟨⟨152242220818, 154618822656⟩, 34, [], 34⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152242220818 154618822656 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 258309 (mod 262144): B = 152357236498 (mod 154618822656), clock 34, endpoint 381753749 + 387420489 z. -/
def route1538 : Chain :=
  ⟨⟨152357236498, 154618822656⟩, 34, [], 34⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152357236498 154618822656 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 258799 (mod 262144): B = 152646250258 (mod 154618822656), clock 34, endpoint 382477916 + 387420489 z. -/
def route1539 : Chain :=
  ⟨⟨152646250258, 154618822656⟩, 34, [], 34⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152646250258 154618822656 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 259188 (mod 262144): B = 152875691794 (mod 154618822656), clock 34, endpoint 10342426007 + 10460353203 z. -/
def route1540 : Chain :=
  ⟨⟨152875691794, 154618822656⟩, 34, [], 34⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152875691794 154618822656 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 259450 (mod 262144): B = 153030225682 (mod 154618822656), clock 34, endpoint 10352880614 + 10460353203 z. -/
def route1541 : Chain :=
  ⟨⟨153030225682, 154618822656⟩, 34, [], 34⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153030225682 154618822656 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 259952 (mod 262144): B = 153326317330 (mod 154618822656), clock 34, endpoint 128060642 + 129140163 z. -/
def route1542 : Chain :=
  ⟨⟨153326317330, 154618822656⟩, 34, [], 34⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153326317330 154618822656 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 260989 (mod 262144): B = 153937964818 (mod 154618822656), clock 34, endpoint 128571500 + 129140163 z. -/
def route1543 : Chain :=
  ⟨⟨153937964818, 154618822656⟩, 34, [], 34⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153937964818 154618822656 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 261173 (mod 262144): B = 154046492434 (mod 154618822656), clock 34, endpoint 385986431 + 387420489 z. -/
def route1544 : Chain :=
  ⟨⟨154046492434, 154618822656⟩, 34, [], 34⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154046492434 154618822656 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 261194 (mod 262144): B = 154058878738 (mod 154618822656), clock 34, endpoint 3474157196 + 3486784401 z. -/
def route1545 : Chain :=
  ⟨⟨154058878738, 154618822656⟩, 34, [], 34⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154058878738 154618822656 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 261330 (mod 262144): B = 154139094802 (mod 154618822656), clock 34, endpoint 386218460 + 387420489 z. -/
def route1546 : Chain :=
  ⟨⟨154139094802, 154618822656⟩, 34, [], 34⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154139094802 154618822656 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 261618 (mod 262144): B = 154308964114 (mod 154618822656), clock 34, endpoint 1159932278 + 1162261467 z. -/
def route1547 : Chain :=
  ⟨⟨154308964114, 154618822656⟩, 34, [], 34⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154308964114 154618822656 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 261642 (mod 262144): B = 154323119890 (mod 154618822656), clock 34, endpoint 93963133505 + 94143178827 z. -/
def route1548 : Chain :=
  ⟨⟨154323119890, 154618822656⟩, 34, [], 34⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154323119890 154618822656 :=
  path (face J) hinv route1548 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Depth18
