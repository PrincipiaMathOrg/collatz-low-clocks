import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 18: 1051 merged classes

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(through UnifiedMergedRow14Depth17 n-c162135af0); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 411, 750, 1213, 1225, 1375, 1412, 1724, 1921, 2142, 2179, 2365, 2492, 2512, 2862, 2896, 2927, 3332, 3358, 3396, 4146, 4206, 4418, 4461, 4630, 5213, 5495, 5519, 5598, 5611, 5810, 5833, 6050, 6144, 6351, 6759, 6787, 6876, 7650, 7986, 8436, 8516, 8807, 9088, 9238, 9276, 9385, 9394, 9475, 9660, 10319, 10352, 10550, 10717, 11241, 11549, 11666, 11667, 11923, 12116, 12206, 12221, 12348, 12703, 12962, 13921, 14154, 14528, 14638, 14670, 15083, 15961, 16202, 16260, 16298, 16372, 17150, 17641, 18143, 18391, 18832, 18835, 19170, 19239, 19331, 19410, 19689, 19947, 20169, 20603, 20620, 20694, 20937, 20990, 21659, 21727, 21769, 22173, 22663, 22759, 23119, 23512, 24175, 24289, 24738, 25211, 25362, 25394, 25707, 25817, 25889, 25917, 25929, 26000, 26079, 26223, 26288, 26537, 27096, 27417, 27438, 27593, 27600, 27603, 27631, 28455, 28599, 30303, 30754, 30889, 30943, 31055, 31201, 32615, 32669, 32766, 32875, 33200, 33321, 33353, 33543, 33596, 34089, 34236, 34512, 34646, 34771, 35267, 35698, 36253, 36692, 36763, 36988, 37208, 37299, 37330, 37354, 37441, 37620, 37718, 38186, 38622, 39585, 39629, 40137, 40175, 41796, 42121, 42154, 42345, 42622, 42945, 42977, 43411, 43490, 44393, 44489, 44538, 44651, 44722, 44786, 44914, 44988, 45151, 45566, 45828, 46311, 46830, 47026, 47467, 47694, 47719, 47760, 47800, 48018, 48020, 48094, 48256, 48438, 48512, 48626, 48811, 48900, 48993, 49326, 49437, 49821, 50031, 50482, 50621, 50670, 50931, 51006, 51092, 51166, 51337, 53419, 53453, 53867, 54558, 54594, 54749, 54825, 54954, 55128, 55310, 55424, 55447, 55458, 55501, 55537, 55680, 55894, 56650, 57083, 57162, 57199, 57320, 57451, 57505, 57542, 57835, 57970, 58043, 58057, 58112, 58802, 59347, 59352, 59734, 59870, 59888, 60402, 60434, 60649, 60722, 61419, 62150, 62446, 62890, 63344, 63778, 63955, 64192, 65135, 65267, 65328, 65378, 65449, 66236, 66384, 66422, 66525, 66606, 66862, 66923, 67439, 67755, 68014, 68754, 68871, 68983, 69522, 70531, 70567, 70916, 70919, 71088, 71172, 71457, 71511, 71581, 71602, 71677, 72302, 72340, 72509, 72541, 73055, 73182, 73202, 73367, 73552, 73558, 73591, 73697, 73774, 74030, 74368, 75246, 75411, 75497, 75945, 75963, 76288, 76376, 76477, 76860, 78084, 78146, 78158, 78383, 78562, 78753, 78861, 78898, 79280, 79529, 79792, 80000, 80004, 80352, 80537, 80592, 80722, 80884, 80907, 81629, 81896, 82017, 82320, 82393, 82766, 82840, 82951, 83122, 84278, 84310, 84734, 84990, 85231, 85277, 85353, 86004, 86467, 86576, 87723, 88918, 89104, 89277, 89363, 89377, 89415, 89487, 89583, 89599, 90032, 90194, 90207, 90976, 91480, 91606, 91793, 91902, 91977, 92071, 92087, 92158, 92176, 92435, 92713, 92718, 92903, 93097, 93449, 93458, 93576, 93636, 93675, 93857, 93897, 94017, 94242, 94424, 94559, 94590, 94615, 95058, 95090, 96454, 96461, 96545, 96695, 96708, 96841, 96991, 97023, 97213, 97245, 97759, 97870, 98128, 98287, 98350, 98404, 98850, 98948, 100297, 100335, 100670, 100818, 100880, 101074, 101449, 101967, 102020, 102411, 102417, 102660, 102735, 103155, 103474, 103527, 104043, 104048, 105010, 105088, 105565, 105575, 105643, 105723, 105968, 106292, 107678, 107895, 107986, 108450, 108591, 109312, 109719, 109981, 110166, 110369, 110611, 110846, 110921, 110955, 111031, 111309, 111879, 112000, 112370, 112481, 112626, 112766, 113028, 113412, 113778, 113858, 113954, 113969, 114414, 114451, 114578, 114670, 114857, 114953, 115604, 115776, 115785, 116478, 116612, 117070, 117089, 117163, 117422, 117533, 117956, 118194, 118495, 118784, 118798, 118896, 118916, 118930, 118984, 119096, 119248, 119284, 119343, 119355, 119538, 119762, 119794, 120553, 121121, 121139, 121165, 121322, 121422, 121433, 121582, 121838, 121856, 121904, 122137, 122731, 123438, 123471, 123478, 123481, 123922, 124239, 124270, 124738, 125586, 125965, 125966, 126370, 126671, 126689, 127217, 127448, 127899, 128275, 128400, 128530, 128553, 128747, 128827, 128978, 128985, 129119, 129502, 130276, 130350, 130560, 130759, 130999, 131561, 131758, 132097, 132193, 132553, 132562, 132946, 133154, 133691, 133802, 133938, 134570, 134660, 134832, 135127, 135753, 136029, 136368, 137065, 137127, 137506, 138482, 138995, 139027, 139247, 139451, 139615, 139707, 140080, 140526, 140637, 140711, 141483, 141566, 142232, 142446, 142482, 142493, 142534, 142665, 142898, 142977, 143199, 143634, 143635, 143872, 144091, 144114, 144541, 144609, 145790, 146158, 146323, 146535, 146619, 146977, 148175, 148464, 148478, 148515, 148919, 149474, 149828, 149849, 150542, 150972, 151393, 151536, 151726, 151773, 152254, 152587, 153220, 153257, 153451, 153490, 153530, 153673, 153678, 153776, 153975, 154631, 154852, 154973, 155150, 155262, 155306, 155462, 155574, 155606, 155645, 155647, 155741, 155745, 156015, 156068, 156074, 156365, 156383, 156573, 156767, 157134, 157912, 158080, 158334, 158395, 158506, 159394, 159465, 160009, 160289, 160439, 160511, 160717, 160809, 161220, 161359, 161771, 162397, 162404, 162520, 162834, 163150, 163186, 163371, 163593, 164441, 164562, 164656, 164883, 165119, 165328, 166724, 166903, 167038, 167186, 167611, 168004, 168014, 168125, 168575, 168786, 168893, 169168, 169202, 169295, 169762, 169860, 170826, 171055, 171076, 171124, 171195, 171246, 171542, 171547, 171579, 171584, 171730, 172879, 173091, 173341, 173552, 173808, 174196, 174591, 174941, 175470, 176039, 176114, 176139, 176430, 176436, 176555, 176925, 177522, 177624, 177633, 178158, 178195, 178305, 178527, 178738, 179154, 179234, 179293, 179455, 179508, 179630, 179798, 180010, 180127, 180303, 180310, 180350, 180353, 180720, 180944, 181277, 182616, 182640, 184098, 184759, 184865, 184942, 184993, 185142, 185180, 185501, 185769, 186141, 186473, 187113, 187515, 187817, 188001, 188014, 189149, 189473, 189513, 189629, 189661, 189786, 189858, 190151, 190397, 190652, 191449, 191599, 192223, 192235, 192385, 192829, 192861, 193092, 193194, 193744, 194558, 194812, 195055, 195120, 195444, 195641, 195655, 196306, 196718, 196736, 196824, 196843, 197026, 197052, 197103, 197199, 197473, 197490, 197598, 198247, 198290, 198351, 198808, 198849, 198921, 199017, 199423, 199442, 199849, 199881, 200192, 200349, 200410, 200855, 200914, 201028, 201040, 201130, 201176, 201181, 201276, 201584, 202337, 202607, 202670, 203195, 203993, 204265, 204656, 204714, 205296, 205486, 205902, 206278, 206335, 206443, 206642, 206647, 207268, 207419, 207721, 208062, 208097, 208207, 208689, 208802, 208914, 209486, 209769, 210030, 210125, 210291, 210312, 210323, 210363, 211618, 211851, 211947, 211962, 212138, 212962, 213223, 213778, 214333, 214439, 214659, 215086, 215265, 215663, 215664, 216048, 216617, 216927, 216976, 217010, 217343, 217570, 217719, 217731, 217787, 218018, 218159, 219094, 219248, 219276, 219350, 219396, 219831, 220201, 220594, 221313, 221552, 221602, 221903, 221955, 221986, 221991, 222194, 222276, 222731, 222852, 222898, 223471, 224238, 224363, 224479, 224553, 225210, 225327, 225394, 225501, 225570, 225892, 226259, 226262, 226281, 227041, 227316, 227517, 228253, 228528, 228701, 228752, 228777, 229034, 229417, 229529, 229857, 230090, 230109, 230186, 230546, 230639, 231074, 231147, 231906, 232905, 232912, 233060, 233168, 233214, 233432, 233577, 234515, 234727, 234733, 234939, 235027, 235030, 235101, 235184, 235453, 235499, 235567, 235631, 236216, 236257, 236670, 237296, 237321, 238063, 238482, 238553, 238608, 238708, 239037, 239547, 239548, 239710, 239747, 239841, 239859, 240042, 240080, 240193, 240225, 240336, 241552, 241742, 242198, 242620, 242816, 242904, 243625, 243809, 244020, 244212, 244463, 244503, 244635, 244685, 244726, 244873, 245058, 245405, 245492, 245721, 246012, 246461, 246607, 246656, 246727, 247467, 247655, 247768, 248434, 248564, 248681, 249313, 249439, 249566, 249757, 250838, 251003, 251250, 251487, 251666, 251874, 252078, 252189, 252957, 253104, 253183, 253405, 253571, 253738, 255250, 255856, 255961, 256198, 257202, 257387, 257636, 257826, 258171, 258358, 258432, 258704, 259024, 260199, 260388, 260796, 260850, 261031, 261166, 261294 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 38, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1051/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from
mali's largest paid row-14 class `n = 5 (mod 16)`; the
108 further depth-18 minimal classes n = 1557, 3605, 5973, 6949, 8053, 9109, 12213, 19061, 22165, 24661, 26613, 29637, 29973, 32117, 33989, 34613, 36805, 37141, 38965, 39509, 41605, 41781, 42133, 44565, 47045, 50965, 52021, 52085, 52309, 54341, 56645, 63061, 63621, 64213, 66485, 71573, 71925, 72629, 77893, 79941, 81525, 90693, 92821, 94869, 96277, 99317, 102565, 102773, 103749, 104821, 108821, 116421, 118341, 118677, 118853, 121333, 121397, 125845, 128629, 132341, 133781, 135797, 136085, 143733, 146037, 150725, 152005, 153877, 155701, 156981, 158229, 159061, 160965, 165941, 166933, 168437, 168981, 169685, 171733, 174661, 180565, 182213, 187189, 192965, 195509, 197941, 198101, 202837, 207893, 212693, 224661, 229973, 230741, 232517, 233669, 234613, 238645, 244677, 247893, 249541, 249653, 251477, 254293, 254517, 255221, 255685, 260245, 260661 (mod 262144)
are largest subclasses and were excluded. Ternary overlap not
computed, no net coverage claimed. Rest of row, both callbacks,
Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 411 (mod 262144): B = 3880546066 (mod 2473901162496), clock 38, endpoint 16408046 + 10460353203 z. -/
def route0 : Chain :=
  ⟨⟨3880546066, 2473901162496⟩, 38, [], 38⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880546066 2473901162496 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 750 (mod 262144): B = 7079751442 (mod 2473901162496), clock 38, endpoint 269416712 + 94143178827 z. -/
def route1 : Chain :=
  ⟨⟨7079751442, 2473901162496⟩, 38, [], 38⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7079751442 2473901162496 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1213 (mod 262144): B = 11449167634 (mod 2473901162496), clock 38, endpoint 48410318 + 10460353203 z. -/
def route2 : Chain :=
  ⟨⟨11449167634, 2473901162496⟩, 38, [], 38⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11449167634 2473901162496 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1225 (mod 262144): B = 11562413842 (mod 2473901162496), clock 38, endpoint 48889154 + 10460353203 z. -/
def route3 : Chain :=
  ⟨⟨11562413842, 2473901162496⟩, 38, [], 38⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11562413842 2473901162496 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1375 (mod 262144): B = 12977991442 (mod 2473901162496), clock 38, endpoint 18291539 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨12977991442, 2473901162496⟩, 38, [], 38⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12977991442 2473901162496 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1412 (mod 262144): B = 13327167250 (mod 2473901162496), clock 38, endpoint 18783677 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨13327167250, 2473901162496⟩, 38, [], 38⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13327167250 2473901162496 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1724 (mod 262144): B = 16271568658 (mod 2473901162496), clock 38, endpoint 206402372 + 31381059609 z. -/
def route6 : Chain :=
  ⟨⟨16271568658, 2473901162496⟩, 38, [], 38⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16271568658 2473901162496 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1921 (mod 262144): B = 18130693906 (mod 2473901162496), clock 38, endpoint 25553900 + 3486784401 z. -/
def route7 : Chain :=
  ⟨⟨18130693906, 2473901162496⟩, 38, [], 38⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18130693906 2473901162496 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2142 (mod 262144): B = 20216311570 (mod 2473901162496), clock 38, endpoint 256440836 + 31381059609 z. -/
def route8 : Chain :=
  ⟨⟨20216311570, 2473901162496⟩, 38, [], 38⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20216311570 2473901162496 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2179 (mod 262144): B = 20565487378 (mod 2473901162496), clock 38, endpoint 260870078 + 31381059609 z. -/
def route9 : Chain :=
  ⟨⟨20565487378, 2473901162496⟩, 38, [], 38⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20565487378 2473901162496 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2365 (mod 262144): B = 22320803602 (mod 2473901162496), clock 38, endpoint 31459556 + 3486784401 z. -/
def route10 : Chain :=
  ⟨⟨22320803602, 2473901162496⟩, 38, [], 38⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22320803602 2473901162496 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2492 (mod 262144): B = 23519325970 (mod 2473901162496), clock 38, endpoint 99446357 + 10460353203 z. -/
def route11 : Chain :=
  ⟨⟨23519325970, 2473901162496⟩, 38, [], 38⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23519325970 2473901162496 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2512 (mod 262144): B = 23708069650 (mod 2473901162496), clock 38, endpoint 300733256 + 31381059609 z. -/
def route12 : Chain :=
  ⟨⟨23708069650, 2473901162496⟩, 38, [], 38⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23708069650 2473901162496 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2862 (mod 262144): B = 27011084050 (mod 2473901162496), clock 38, endpoint 114210497 + 10460353203 z. -/
def route13 : Chain :=
  ⟨⟨27011084050, 2473901162496⟩, 38, [], 38⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27011084050 2473901162496 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2896 (mod 262144): B = 27331948306 (mod 2473901162496), clock 38, endpoint 115567202 + 10460353203 z. -/
def route14 : Chain :=
  ⟨⟨27331948306, 2473901162496⟩, 38, [], 38⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27331948306 2473901162496 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2927 (mod 262144): B = 27624501010 (mod 2473901162496), clock 38, endpoint 12978245 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨27624501010, 2473901162496⟩, 38, [], 38⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27624501010 2473901162496 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3332 (mod 262144): B = 31446560530 (mod 2473901162496), clock 38, endpoint 398894834 + 31381059609 z. -/
def route16 : Chain :=
  ⟨⟨31446560530, 2473901162496⟩, 38, [], 38⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31446560530 2473901162496 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3358 (mod 262144): B = 31691927314 (mod 2473901162496), clock 38, endpoint 402007274 + 31381059609 z. -/
def route17 : Chain :=
  ⟨⟨31691927314, 2473901162496⟩, 38, [], 38⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31691927314 2473901162496 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3396 (mod 262144): B = 32050540306 (mod 2473901162496), clock 38, endpoint 406556225 + 31381059609 z. -/
def route18 : Chain :=
  ⟨⟨32050540306, 2473901162496⟩, 38, [], 38⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32050540306 2473901162496 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4146 (mod 262144): B = 39128428306 (mod 2473901162496), clock 38, endpoint 496338158 + 31381059609 z. -/
def route19 : Chain :=
  ⟨⟨39128428306, 2473901162496⟩, 38, [], 38⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39128428306 2473901162496 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4206 (mod 262144): B = 39694659346 (mod 2473901162496), clock 38, endpoint 1510562135 + 94143178827 z. -/
def route20 : Chain :=
  ⟨⟨39694659346, 2473901162496⟩, 38, [], 38⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39694659346 2473901162496 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4418 (mod 262144): B = 41695342354 (mod 2473901162496), clock 38, endpoint 58766564 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨41695342354, 2473901162496⟩, 38, [], 38⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41695342354 2473901162496 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4461 (mod 262144): B = 42101141266 (mod 2473901162496), clock 38, endpoint 6593168 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨42101141266, 2473901162496⟩, 38, [], 38⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42101141266 2473901162496 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4630 (mod 262144): B = 43696025362 (mod 2473901162496), clock 38, endpoint 554277431 + 31381059609 z. -/
def route23 : Chain :=
  ⟨⟨43696025362, 2473901162496⟩, 38, [], 38⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43696025362 2473901162496 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5213 (mod 262144): B = 49197903634 (mod 2473901162496), clock 38, endpoint 624067922 + 31381059609 z. -/
def route24 : Chain :=
  ⟨⟨49197903634, 2473901162496⟩, 38, [], 38⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49197903634 2473901162496 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5495 (mod 262144): B = 51859189522 (mod 2473901162496), clock 38, endpoint 219275309 + 10460353203 z. -/
def route25 : Chain :=
  ⟨⟨51859189522, 2473901162496⟩, 38, [], 38⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51859189522 2473901162496 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5519 (mod 262144): B = 52085681938 (mod 2473901162496), clock 38, endpoint 73410995 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨52085681938, 2473901162496⟩, 38, [], 38⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52085681938 2473901162496 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5598 (mod 262144): B = 52831219474 (mod 2473901162496), clock 38, endpoint 670155977 + 31381059609 z. -/
def route27 : Chain :=
  ⟨⟨52831219474, 2473901162496⟩, 38, [], 38⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52831219474 2473901162496 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5611 (mod 262144): B = 52953902866 (mod 2473901162496), clock 38, endpoint 74634689 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨52953902866, 2473901162496⟩, 38, [], 38⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52953902866 2473901162496 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5810 (mod 262144): B = 54831902482 (mod 2473901162496), clock 38, endpoint 231844781 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨54831902482, 2473901162496⟩, 38, [], 38⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54831902482 2473901162496 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5833 (mod 262144): B = 55048957714 (mod 2473901162496), clock 38, endpoint 77587517 + 3486784401 z. -/
def route30 : Chain :=
  ⟨⟨55048957714, 2473901162496⟩, 38, [], 38⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55048957714 2473901162496 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6050 (mod 262144): B = 57096826642 (mod 2473901162496), clock 38, endpoint 241421519 + 10460353203 z. -/
def route31 : Chain :=
  ⟨⟨57096826642, 2473901162496⟩, 38, [], 38⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57096826642 2473901162496 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6144 (mod 262144): B = 57983921938 (mod 2473901162496), clock 38, endpoint 735517223 + 31381059609 z. -/
def route32 : Chain :=
  ⟨⟨57983921938, 2473901162496⟩, 38, [], 38⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57983921938 2473901162496 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6351 (mod 262144): B = 59937419026 (mod 2473901162496), clock 38, endpoint 84477449 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨59937419026, 2473901162496⟩, 38, [], 38⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59937419026 2473901162496 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6759 (mod 262144): B = 63787790098 (mod 2473901162496), clock 38, endpoint 89904269 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨63787790098, 2473901162496⟩, 38, [], 38⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63787790098 2473901162496 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6787 (mod 262144): B = 64052031250 (mod 2473901162496), clock 38, endpoint 812490266 + 31381059609 z. -/
def route35 : Chain :=
  ⟨⟨64052031250, 2473901162496⟩, 38, [], 38⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64052031250 2473901162496 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6876 (mod 262144): B = 64891940626 (mod 2473901162496), clock 38, endpoint 274381463 + 10460353203 z. -/
def route36 : Chain :=
  ⟨⟨64891940626, 2473901162496⟩, 38, [], 38⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64891940626 2473901162496 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7650 (mod 262144): B = 72196321042 (mod 2473901162496), clock 38, endpoint 305266448 + 10460353203 z. -/
def route37 : Chain :=
  ⟨⟨72196321042, 2473901162496⟩, 38, [], 38⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72196321042 2473901162496 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7986 (mod 262144): B = 75367214866 (mod 2473901162496), clock 38, endpoint 318673883 + 10460353203 z. -/
def route38 : Chain :=
  ⟨⟨75367214866, 2473901162496⟩, 38, [], 38⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75367214866 2473901162496 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8436 (mod 262144): B = 79613947666 (mod 2473901162496), clock 38, endpoint 336630269 + 10460353203 z. -/
def route39 : Chain :=
  ⟨⟨79613947666, 2473901162496⟩, 38, [], 38⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79613947666 2473901162496 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8516 (mod 262144): B = 80368922386 (mod 2473901162496), clock 38, endpoint 3058402637 + 94143178827 z. -/
def route40 : Chain :=
  ⟨⟨80368922386, 2473901162496⟩, 38, [], 38⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80368922386 2473901162496 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 8807 (mod 262144): B = 83115142930 (mod 2473901162496), clock 38, endpoint 351434315 + 10460353203 z. -/
def route41 : Chain :=
  ⟨⟨83115142930, 2473901162496⟩, 38, [], 38⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83115142930 2473901162496 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9088 (mod 262144): B = 85766991634 (mod 2473901162496), clock 38, endpoint 1087941233 + 31381059609 z. -/
def route42 : Chain :=
  ⟨⟨85766991634, 2473901162496⟩, 38, [], 38⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85766991634 2473901162496 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9238 (mod 262144): B = 87182569234 (mod 2473901162496), clock 38, endpoint 1105897619 + 31381059609 z. -/
def route43 : Chain :=
  ⟨⟨87182569234, 2473901162496⟩, 38, [], 38⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87182569234 2473901162496 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9276 (mod 262144): B = 87541182226 (mod 2473901162496), clock 38, endpoint 1110446570 + 31381059609 z. -/
def route44 : Chain :=
  ⟨⟨87541182226, 2473901162496⟩, 38, [], 38⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87541182226 2473901162496 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9385 (mod 262144): B = 88569835282 (mod 2473901162496), clock 38, endpoint 124832765 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨88569835282, 2473901162496⟩, 38, [], 38⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88569835282 2473901162496 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9394 (mod 262144): B = 88654769938 (mod 2473901162496), clock 38, endpoint 124952474 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨88654769938, 2473901162496⟩, 38, [], 38⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88654769938 2473901162496 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 9475 (mod 262144): B = 89419181842 (mod 2473901162496), clock 38, endpoint 378089570 + 10460353203 z. -/
def route47 : Chain :=
  ⟨⟨89419181842, 2473901162496⟩, 38, [], 38⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89419181842 2473901162496 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 9660 (mod 262144): B = 91165060882 (mod 2473901162496), clock 38, endpoint 385471640 + 10460353203 z. -/
def route48 : Chain :=
  ⟨⟨91165060882, 2473901162496⟩, 38, [], 38⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91165060882 2473901162496 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10319 (mod 262144): B = 97384165138 (mod 2473901162496), clock 38, endpoint 137255924 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨97384165138, 2473901162496⟩, 38, [], 38⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97384165138 2473901162496 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 10352 (mod 262144): B = 97695592210 (mod 2473901162496), clock 38, endpoint 1239253715 + 31381059609 z. -/
def route50 : Chain :=
  ⟨⟨97695592210, 2473901162496⟩, 38, [], 38⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97695592210 2473901162496 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 10550 (mod 262144): B = 99564154642 (mod 2473901162496), clock 38, endpoint 140328461 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨99564154642, 2473901162496⟩, 38, [], 38⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99564154642 2473901162496 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 10717 (mod 262144): B = 101140164370 (mod 2473901162496), clock 38, endpoint 142549733 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨101140164370, 2473901162496⟩, 38, [], 38⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101140164370 2473901162496 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 11241 (mod 262144): B = 106085248786 (mod 2473901162496), clock 38, endpoint 49839824 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨106085248786, 2473901162496⟩, 38, [], 38⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106085248786 2473901162496 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 11549 (mod 262144): B = 108991901458 (mod 2473901162496), clock 38, endpoint 153616187 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨108991901458, 2473901162496⟩, 38, [], 38⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108991901458 2473901162496 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 11666 (mod 262144): B = 110096051986 (mod 2473901162496), clock 38, endpoint 51724136 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨110096051986, 2473901162496⟩, 38, [], 38⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110096051986 2473901162496 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 11667 (mod 262144): B = 110105489170 (mod 2473901162496), clock 38, endpoint 465557123 + 10460353203 z. -/
def route56 : Chain :=
  ⟨⟨110105489170, 2473901162496⟩, 38, [], 38⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110105489170 2473901162496 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 11923 (mod 262144): B = 112521408274 (mod 2473901162496), clock 38, endpoint 475772312 + 10460353203 z. -/
def route57 : Chain :=
  ⟨⟨112521408274, 2473901162496⟩, 38, [], 38⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112521408274 2473901162496 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 12116 (mod 262144): B = 114342784786 (mod 2473901162496), clock 38, endpoint 4351262453 + 94143178827 z. -/
def route58 : Chain :=
  ⟨⟨114342784786, 2473901162496⟩, 38, [], 38⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114342784786 2473901162496 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 12206 (mod 262144): B = 115192131346 (mod 2473901162496), clock 38, endpoint 162354962 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨115192131346, 2473901162496⟩, 38, [], 38⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115192131346 2473901162496 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 12221 (mod 262144): B = 115333689106 (mod 2473901162496), clock 38, endpoint 54184826 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨115333689106, 2473901162496⟩, 38, [], 38⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115333689106 2473901162496 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 12348 (mod 262144): B = 116532211474 (mod 2473901162496), clock 38, endpoint 1478193362 + 31381059609 z. -/
def route61 : Chain :=
  ⟨⟨116532211474, 2473901162496⟩, 38, [], 38⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116532211474 2473901162496 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 12703 (mod 262144): B = 119882411794 (mod 2473901162496), clock 38, endpoint 56321858 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨119882411794, 2473901162496⟩, 38, [], 38⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119882411794 2473901162496 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 12962 (mod 262144): B = 122326642450 (mod 2473901162496), clock 38, endpoint 517231613 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨122326642450, 2473901162496⟩, 38, [], 38⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122326642450 2473901162496 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 13921 (mod 262144): B = 131376901906 (mod 2473901162496), clock 38, endpoint 555498668 + 10460353203 z. -/
def route64 : Chain :=
  ⟨⟨131376901906, 2473901162496⟩, 38, [], 38⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131376901906 2473901162496 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 14154 (mod 262144): B = 133575765778 (mod 2473901162496), clock 38, endpoint 62755121 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨133575765778, 2473901162496⟩, 38, [], 38⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133575765778 2473901162496 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 14528 (mod 262144): B = 137105272594 (mod 2473901162496), clock 38, endpoint 579719837 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨137105272594, 2473901162496⟩, 38, [], 38⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137105272594 2473901162496 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 14638 (mod 262144): B = 138143362834 (mod 2473901162496), clock 38, endpoint 194703059 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨138143362834, 2473901162496⟩, 38, [], 38⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138143362834 2473901162496 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 14670 (mod 262144): B = 138445352722 (mod 2473901162496), clock 38, endpoint 585386075 + 10460353203 z. -/
def route68 : Chain :=
  ⟨⟨138445352722, 2473901162496⟩, 38, [], 38⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138445352722 2473901162496 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 15083 (mod 262144): B = 142342909714 (mod 2473901162496), clock 38, endpoint 601866047 + 10460353203 z. -/
def route69 : Chain :=
  ⟨⟨142342909714, 2473901162496⟩, 38, [], 38⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142342909714 2473901162496 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 15961 (mod 262144): B = 150628757266 (mod 2473901162496), clock 38, endpoint 212300318 + 3486784401 z. -/
def route70 : Chain :=
  ⟨⟨150628757266, 2473901162496⟩, 38, [], 38⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150628757266 2473901162496 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 16202 (mod 262144): B = 152903118610 (mod 2473901162496), clock 38, endpoint 215505866 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨152903118610, 2473901162496⟩, 38, [], 38⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152903118610 2473901162496 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 16260 (mod 262144): B = 153450475282 (mod 2473901162496), clock 38, endpoint 1946495918 + 31381059609 z. -/
def route72 : Chain :=
  ⟨⟨153450475282, 2473901162496⟩, 38, [], 38⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153450475282 2473901162496 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 16298 (mod 262144): B = 153809088274 (mod 2473901162496), clock 38, endpoint 650348291 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨153809088274, 2473901162496⟩, 38, [], 38⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153809088274 2473901162496 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 16372 (mod 262144): B = 154507439890 (mod 2473901162496), clock 38, endpoint 1959903353 + 31381059609 z. -/
def route74 : Chain :=
  ⟨⟨154507439890, 2473901162496⟩, 38, [], 38⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154507439890 2473901162496 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 17150 (mod 262144): B = 161849569042 (mod 2473901162496), clock 38, endpoint 2053037144 + 31381059609 z. -/
def route75 : Chain :=
  ⟨⟨161849569042, 2473901162496⟩, 38, [], 38⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161849569042 2473901162496 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 17641 (mod 262144): B = 166483226386 (mod 2473901162496), clock 38, endpoint 78215348 + 1162261467 z. -/
def route76 : Chain :=
  ⟨⟨166483226386, 2473901162496⟩, 38, [], 38⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166483226386 2473901162496 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 18143 (mod 262144): B = 171220692754 (mod 2473901162496), clock 38, endpoint 2171908424 + 31381059609 z. -/
def route77 : Chain :=
  ⟨⟨171220692754, 2473901162496⟩, 38, [], 38⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171220692754 2473901162496 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 18391 (mod 262144): B = 173561114386 (mod 2473901162496), clock 38, endpoint 733865438 + 10460353203 z. -/
def route78 : Chain :=
  ⟨⟨173561114386, 2473901162496⟩, 38, [], 38⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173561114386 2473901162496 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 18832 (mod 262144): B = 177722912530 (mod 2473901162496), clock 38, endpoint 751462697 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨177722912530, 2473901162496⟩, 38, [], 38⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177722912530 2473901162496 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 18835 (mod 262144): B = 177751224082 (mod 2473901162496), clock 38, endpoint 751582406 + 10460353203 z. -/
def route80 : Chain :=
  ⟨⟨177751224082, 2473901162496⟩, 38, [], 38⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177751224082 2473901162496 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 19170 (mod 262144): B = 180912680722 (mod 2473901162496), clock 38, endpoint 254983313 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨180912680722, 2473901162496⟩, 38, [], 38⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180912680722 2473901162496 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 19239 (mod 262144): B = 181563846418 (mod 2473901162496), clock 38, endpoint 767703251 + 10460353203 z. -/
def route82 : Chain :=
  ⟨⟨181563846418, 2473901162496⟩, 38, [], 38⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181563846418 2473901162496 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 19331 (mod 262144): B = 182432067346 (mod 2473901162496), clock 38, endpoint 2314123001 + 31381059609 z. -/
def route83 : Chain :=
  ⟨⟨182432067346, 2473901162496⟩, 38, [], 38⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182432067346 2473901162496 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 19410 (mod 262144): B = 183177604882 (mod 2473901162496), clock 38, endpoint 2323580033 + 31381059609 z. -/
def route84 : Chain :=
  ⟨⟨183177604882, 2473901162496⟩, 38, [], 38⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183177604882 2473901162496 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 19689 (mod 262144): B = 185810579218 (mod 2473901162496), clock 38, endpoint 261886547 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨185810579218, 2473901162496⟩, 38, [], 38⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185810579218 2473901162496 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 19947 (mod 262144): B = 188245372690 (mod 2473901162496), clock 38, endpoint 265318211 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨188245372690, 2473901162496⟩, 38, [], 38⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188245372690 2473901162496 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 20169 (mod 262144): B = 190340427538 (mod 2473901162496), clock 38, endpoint 268271039 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨190340427538, 2473901162496⟩, 38, [], 38⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190340427538 2473901162496 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 20603 (mod 262144): B = 194436165394 (mod 2473901162496), clock 38, endpoint 2466393158 + 31381059609 z. -/
def route88 : Chain :=
  ⟨⟨194436165394, 2473901162496⟩, 38, [], 38⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194436165394 2473901162496 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 20620 (mod 262144): B = 194596597522 (mod 2473901162496), clock 38, endpoint 822809405 + 10460353203 z. -/
def route89 : Chain :=
  ⟨⟨194596597522, 2473901162496⟩, 38, [], 38⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194596597522 2473901162496 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 20694 (mod 262144): B = 195294949138 (mod 2473901162496), clock 38, endpoint 825762233 + 10460353203 z. -/
def route90 : Chain :=
  ⟨⟨195294949138, 2473901162496⟩, 38, [], 38⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195294949138 2473901162496 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 20937 (mod 262144): B = 197588184850 (mod 2473901162496), clock 38, endpoint 278486228 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨197588184850, 2473901162496⟩, 38, [], 38⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197588184850 2473901162496 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 20990 (mod 262144): B = 198088355602 (mod 2473901162496), clock 38, endpoint 837573545 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨198088355602, 2473901162496⟩, 38, [], 38⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198088355602 2473901162496 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 21659 (mod 262144): B = 204401831698 (mod 2473901162496), clock 38, endpoint 864268706 + 10460353203 z. -/
def route93 : Chain :=
  ⟨⟨204401831698, 2473901162496⟩, 38, [], 38⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204401831698 2473901162496 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 21727 (mod 262144): B = 205043560210 (mod 2473901162496), clock 38, endpoint 866982116 + 10460353203 z. -/
def route94 : Chain :=
  ⟨⟨205043560210, 2473901162496⟩, 38, [], 38⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205043560210 2473901162496 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 21769 (mod 262144): B = 205439921938 (mod 2473901162496), clock 38, endpoint 289552682 + 3486784401 z. -/
def route95 : Chain :=
  ⟨⟨205439921938, 2473901162496⟩, 38, [], 38⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205439921938 2473901162496 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 22173 (mod 262144): B = 209252544274 (mod 2473901162496), clock 38, endpoint 98308766 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨209252544274, 2473901162496⟩, 38, [], 38⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209252544274 2473901162496 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 22663 (mod 262144): B = 213876764434 (mod 2473901162496), clock 38, endpoint 100481267 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨213876764434, 2473901162496⟩, 38, [], 38⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213876764434 2473901162496 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 22759 (mod 262144): B = 214782734098 (mod 2473901162496), clock 38, endpoint 302720699 + 3486784401 z. -/
def route98 : Chain :=
  ⟨⟨214782734098, 2473901162496⟩, 38, [], 38⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214782734098 2473901162496 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 23119 (mod 262144): B = 218180120338 (mod 2473901162496), clock 38, endpoint 2767581614 + 31381059609 z. -/
def route99 : Chain :=
  ⟨⟨218180120338, 2473901162496⟩, 38, [], 38⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218180120338 2473901162496 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 23512 (mod 262144): B = 221888933650 (mod 2473901162496), clock 38, endpoint 938209115 + 10460353203 z. -/
def route100 : Chain :=
  ⟨⟨221888933650, 2473901162496⟩, 38, [], 38⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221888933650 2473901162496 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 24175 (mod 262144): B = 228145786642 (mod 2473901162496), clock 38, endpoint 321554954 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨228145786642, 2473901162496⟩, 38, [], 38⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228145786642 2473901162496 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 24289 (mod 262144): B = 229221625618 (mod 2473901162496), clock 38, endpoint 969213809 + 10460353203 z. -/
def route102 : Chain :=
  ⟨⟨229221625618, 2473901162496⟩, 38, [], 38⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229221625618 2473901162496 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 24738 (mod 262144): B = 233458921234 (mod 2473901162496), clock 38, endpoint 329043431 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨233458921234, 2473901162496⟩, 38, [], 38⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233458921234 2473901162496 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 25211 (mod 262144): B = 237922709266 (mod 2473901162496), clock 38, endpoint 3018013346 + 31381059609 z. -/
def route104 : Chain :=
  ⟨⟨237922709266, 2473901162496⟩, 38, [], 38⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237922709266 2473901162496 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 25362 (mod 262144): B = 239347724050 (mod 2473901162496), clock 38, endpoint 1012029815 + 10460353203 z. -/
def route105 : Chain :=
  ⟨⟨239347724050, 2473901162496⟩, 38, [], 38⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239347724050 2473901162496 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 25394 (mod 262144): B = 239649713938 (mod 2473901162496), clock 38, endpoint 3039920138 + 31381059609 z. -/
def route106 : Chain :=
  ⟨⟨239649713938, 2473901162496⟩, 38, [], 38⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239649713938 2473901162496 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 25707 (mod 262144): B = 242603552530 (mod 2473901162496), clock 38, endpoint 1025796377 + 10460353203 z. -/
def route107 : Chain :=
  ⟨⟨242603552530, 2473901162496⟩, 38, [], 38⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242603552530 2473901162496 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 25817 (mod 262144): B = 243641642770 (mod 2473901162496), clock 38, endpoint 114465080 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨243641642770, 2473901162496⟩, 38, [], 38⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243641642770 2473901162496 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 25889 (mod 262144): B = 244321120018 (mod 2473901162496), clock 38, endpoint 1033058738 + 10460353203 z. -/
def route109 : Chain :=
  ⟨⟨244321120018, 2473901162496⟩, 38, [], 38⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244321120018 2473901162496 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 25917 (mod 262144): B = 244585361170 (mod 2473901162496), clock 38, endpoint 1034176025 + 10460353203 z. -/
def route110 : Chain :=
  ⟨⟨244585361170, 2473901162496⟩, 38, [], 38⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244585361170 2473901162496 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 25929 (mod 262144): B = 244698607378 (mod 2473901162496), clock 38, endpoint 1034654861 + 10460353203 z. -/
def route111 : Chain :=
  ⟨⟨244698607378, 2473901162496⟩, 38, [], 38⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244698607378 2473901162496 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 26000 (mod 262144): B = 245368647442 (mod 2473901162496), clock 38, endpoint 1037487980 + 10460353203 z. -/
def route112 : Chain :=
  ⟨⟨245368647442, 2473901162496⟩, 38, [], 38⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245368647442 2473901162496 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 26079 (mod 262144): B = 246114184978 (mod 2473901162496), clock 38, endpoint 346880108 + 3486784401 z. -/
def route113 : Chain :=
  ⟨⟨246114184978, 2473901162496⟩, 38, [], 38⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246114184978 2473901162496 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 26223 (mod 262144): B = 247473139474 (mod 2473901162496), clock 38, endpoint 1046386370 + 10460353203 z. -/
def route114 : Chain :=
  ⟨⟨247473139474, 2473901162496⟩, 38, [], 38⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247473139474 2473901162496 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 26288 (mod 262144): B = 248086556434 (mod 2473901162496), clock 38, endpoint 3146940200 + 31381059609 z. -/
def route115 : Chain :=
  ⟨⟨248086556434, 2473901162496⟩, 38, [], 38⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248086556434 2473901162496 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 26537 (mod 262144): B = 250436415250 (mod 2473901162496), clock 38, endpoint 1058915936 + 10460353203 z. -/
def route116 : Chain :=
  ⟨⟨250436415250, 2473901162496⟩, 38, [], 38⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250436415250 2473901162496 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 27096 (mod 262144): B = 255711801106 (mod 2473901162496), clock 38, endpoint 3243665270 + 31381059609 z. -/
def route117 : Chain :=
  ⟨⟨255711801106, 2473901162496⟩, 38, [], 38⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255711801106 2473901162496 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 27417 (mod 262144): B = 258741137170 (mod 2473901162496), clock 38, endpoint 121558961 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨258741137170, 2473901162496⟩, 38, [], 38⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258741137170 2473901162496 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 27438 (mod 262144): B = 258939318034 (mod 2473901162496), clock 38, endpoint 3284605829 + 31381059609 z. -/
def route119 : Chain :=
  ⟨⟨258939318034, 2473901162496⟩, 38, [], 38⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258939318034 2473901162496 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 27593 (mod 262144): B = 260402081554 (mod 2473901162496), clock 38, endpoint 122339288 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨260402081554, 2473901162496⟩, 38, [], 38⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260402081554 2473901162496 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 27600 (mod 262144): B = 260468141842 (mod 2473901162496), clock 38, endpoint 1101332909 + 10460353203 z. -/
def route121 : Chain :=
  ⟨⟨260468141842, 2473901162496⟩, 38, [], 38⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260468141842 2473901162496 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 27603 (mod 262144): B = 260496453394 (mod 2473901162496), clock 38, endpoint 1101452618 + 10460353203 z. -/
def route122 : Chain :=
  ⟨⟨260496453394, 2473901162496⟩, 38, [], 38⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260496453394 2473901162496 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 27631 (mod 262144): B = 260760694546 (mod 2473901162496), clock 38, endpoint 122507768 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨260760694546, 2473901162496⟩, 38, [], 38⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260760694546 2473901162496 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 28455 (mod 262144): B = 268536934162 (mod 2473901162496), clock 38, endpoint 1135450043 + 10460353203 z. -/
def route124 : Chain :=
  ⟨⟨268536934162, 2473901162496⟩, 38, [], 38⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268536934162 2473901162496 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 28599 (mod 262144): B = 269895888658 (mod 2473901162496), clock 38, endpoint 1141196087 + 10460353203 z. -/
def route125 : Chain :=
  ⟨⟨269895888658, 2473901162496⟩, 38, [], 38⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269895888658 2473901162496 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 30303 (mod 262144): B = 285976850194 (mod 2473901162496), clock 38, endpoint 134354549 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨285976850194, 2473901162496⟩, 38, [], 38⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285976850194 2473901162496 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 30754 (mod 262144): B = 290233020178 (mod 2473901162496), clock 38, endpoint 1227187226 + 10460353203 z. -/
def route127 : Chain :=
  ⟨⟨290233020178, 2473901162496⟩, 38, [], 38⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290233020178 2473901162496 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 30889 (mod 262144): B = 291507040018 (mod 2473901162496), clock 38, endpoint 410858048 + 3486784401 z. -/
def route128 : Chain :=
  ⟨⟨291507040018, 2473901162496⟩, 38, [], 38⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291507040018 2473901162496 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 30943 (mod 262144): B = 292016647954 (mod 2473901162496), clock 38, endpoint 1234728908 + 10460353203 z. -/
def route129 : Chain :=
  ⟨⟨292016647954, 2473901162496⟩, 38, [], 38⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292016647954 2473901162496 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 31055 (mod 262144): B = 293073612562 (mod 2473901162496), clock 38, endpoint 413066018 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨293073612562, 2473901162496⟩, 38, [], 38⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293073612562 2473901162496 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 31201 (mod 262144): B = 294451441426 (mod 2473901162496), clock 38, endpoint 1245023903 + 10460353203 z. -/
def route131 : Chain :=
  ⟨⟨294451441426, 2473901162496⟩, 38, [], 38⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294451441426 2473901162496 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 32615 (mod 262144): B = 307795619602 (mod 2473901162496), clock 38, endpoint 144605207 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨307795619602, 2473901162496⟩, 38, [], 38⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307795619602 2473901162496 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 32669 (mod 262144): B = 308305227538 (mod 2473901162496), clock 38, endpoint 1303601627 + 10460353203 z. -/
def route133 : Chain :=
  ⟨⟨308305227538, 2473901162496⟩, 38, [], 38⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308305227538 2473901162496 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 32766 (mod 262144): B = 309220634386 (mod 2473901162496), clock 38, endpoint 435824075 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨309220634386, 2473901162496⟩, 38, [], 38⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309220634386 2473901162496 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 32875 (mod 262144): B = 310249287442 (mod 2473901162496), clock 38, endpoint 1311821660 + 10460353203 z. -/
def route135 : Chain :=
  ⟨⟨310249287442, 2473901162496⟩, 38, [], 38⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310249287442 2473901162496 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 33200 (mod 262144): B = 313316372242 (mod 2473901162496), clock 38, endpoint 35769334340 + 282429536481 z. -/
def route136 : Chain :=
  ⟨⟨313316372242, 2473901162496⟩, 38, [], 38⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313316372242 2473901162496 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 33321 (mod 262144): B = 314458271506 (mod 2473901162496), clock 38, endpoint 443206145 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨314458271506, 2473901162496⟩, 38, [], 38⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314458271506 2473901162496 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 33353 (mod 262144): B = 314760261394 (mod 2473901162496), clock 38, endpoint 1330895333 + 10460353203 z. -/
def route138 : Chain :=
  ⟨⟨314760261394, 2473901162496⟩, 38, [], 38⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314760261394 2473901162496 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 33543 (mod 262144): B = 316553326354 (mod 2473901162496), clock 38, endpoint 446158973 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨316553326354, 2473901162496⟩, 38, [], 38⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316553326354 2473901162496 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 33596 (mod 262144): B = 317053497106 (mod 2473901162496), clock 38, endpoint 4021775342 + 31381059609 z. -/
def route140 : Chain :=
  ⟨⟨317053497106, 2473901162496⟩, 38, [], 38⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317053497106 2473901162496 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 34089 (mod 262144): B = 321706028818 (mod 2473901162496), clock 38, endpoint 453421334 + 3486784401 z. -/
def route141 : Chain :=
  ⟨⟨321706028818, 2473901162496⟩, 38, [], 38⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321706028818 2473901162496 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 34236 (mod 262144): B = 323093294866 (mod 2473901162496), clock 38, endpoint 4098389258 + 31381059609 z. -/
def route142 : Chain :=
  ⟨⟨323093294866, 2473901162496⟩, 38, [], 38⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323093294866 2473901162496 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 34512 (mod 262144): B = 325697957650 (mod 2473901162496), clock 38, endpoint 1377143003 + 10460353203 z. -/
def route143 : Chain :=
  ⟨⟨325697957650, 2473901162496⟩, 38, [], 38⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325697957650 2473901162496 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 34646 (mod 262144): B = 326962540306 (mod 2473901162496), clock 38, endpoint 4147470047 + 31381059609 z. -/
def route144 : Chain :=
  ⟨⟨326962540306, 2473901162496⟩, 38, [], 38⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326962540306 2473901162496 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 34771 (mod 262144): B = 328142188306 (mod 2473901162496), clock 38, endpoint 1387477901 + 10460353203 z. -/
def route145 : Chain :=
  ⟨⟨328142188306, 2473901162496⟩, 38, [], 38⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328142188306 2473901162496 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 35267 (mod 262144): B = 332823031570 (mod 2473901162496), clock 38, endpoint 4221809486 + 31381059609 z. -/
def route146 : Chain :=
  ⟨⟨332823031570, 2473901162496⟩, 38, [], 38⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332823031570 2473901162496 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 35698 (mod 262144): B = 336890457874 (mod 2473901162496), clock 38, endpoint 474822686 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨336890457874, 2473901162496⟩, 38, [], 38⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336890457874 2473901162496 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 36253 (mod 262144): B = 342128094994 (mod 2473901162496), clock 38, endpoint 482204756 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨342128094994, 2473901162496⟩, 38, [], 38⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342128094994 2473901162496 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 36692 (mod 262144): B = 346271018770 (mod 2473901162496), clock 38, endpoint 4392395156 + 31381059609 z. -/
def route149 : Chain :=
  ⟨⟨346271018770, 2473901162496⟩, 38, [], 38⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346271018770 2473901162496 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 36763 (mod 262144): B = 346941058834 (mod 2473901162496), clock 38, endpoint 4400894513 + 31381059609 z. -/
def route150 : Chain :=
  ⟨⟨346941058834, 2473901162496⟩, 38, [], 38⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346941058834 2473901162496 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 36988 (mod 262144): B = 349064425234 (mod 2473901162496), clock 38, endpoint 4427829092 + 31381059609 z. -/
def route151 : Chain :=
  ⟨⟨349064425234, 2473901162496⟩, 38, [], 38⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349064425234 2473901162496 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 37208 (mod 262144): B = 351140605714 (mod 2473901162496), clock 38, endpoint 4454165126 + 31381059609 z. -/
def route152 : Chain :=
  ⟨⟨351140605714, 2473901162496⟩, 38, [], 38⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351140605714 2473901162496 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 37299 (mod 262144): B = 351999389458 (mod 2473901162496), clock 38, endpoint 1488352889 + 10460353203 z. -/
def route153 : Chain :=
  ⟨⟨351999389458, 2473901162496⟩, 38, [], 38⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351999389458 2473901162496 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 37330 (mod 262144): B = 352291942162 (mod 2473901162496), clock 38, endpoint 1489589885 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨352291942162, 2473901162496⟩, 38, [], 38⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352291942162 2473901162496 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 37354 (mod 262144): B = 352518434578 (mod 2473901162496), clock 38, endpoint 496849187 + 3486784401 z. -/
def route155 : Chain :=
  ⟨⟨352518434578, 2473901162496⟩, 38, [], 38⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352518434578 2473901162496 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 37441 (mod 262144): B = 353339469586 (mod 2473901162496), clock 38, endpoint 1494019127 + 10460353203 z. -/
def route156 : Chain :=
  ⟨⟨353339469586, 2473901162496⟩, 38, [], 38⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353339469586 2473901162496 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 37620 (mod 262144): B = 355028725522 (mod 2473901162496), clock 38, endpoint 4503485333 + 31381059609 z. -/
def route157 : Chain :=
  ⟨⟨355028725522, 2473901162496⟩, 38, [], 38⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355028725522 2473901162496 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 37718 (mod 262144): B = 355953569554 (mod 2473901162496), clock 38, endpoint 4515216839 + 31381059609 z. -/
def route158 : Chain :=
  ⟨⟨355953569554, 2473901162496⟩, 38, [], 38⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355953569554 2473901162496 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 38186 (mod 262144): B = 360370171666 (mod 2473901162496), clock 38, endpoint 507915641 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨360370171666, 2473901162496⟩, 38, [], 38⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360370171666 2473901162496 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 38622 (mod 262144): B = 364484783890 (mod 2473901162496), clock 38, endpoint 4623433994 + 31381059609 z. -/
def route160 : Chain :=
  ⟨⟨364484783890, 2473901162496⟩, 38, [], 38⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364484783890 2473901162496 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 39585 (mod 262144): B = 373572792082 (mod 2473901162496), clock 38, endpoint 4738713995 + 31381059609 z. -/
def route161 : Chain :=
  ⟨⟨373572792082, 2473901162496⟩, 38, [], 38⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373572792082 2473901162496 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 39629 (mod 262144): B = 373988028178 (mod 2473901162496), clock 38, endpoint 527109023 + 3486784401 z. -/
def route162 : Chain :=
  ⟨⟨373988028178, 2473901162496⟩, 38, [], 38⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373988028178 2473901162496 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 40137 (mod 262144): B = 378782117650 (mod 2473901162496), clock 38, endpoint 4804793498 + 31381059609 z. -/
def route163 : Chain :=
  ⟨⟨378782117650, 2473901162496⟩, 38, [], 38⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378782117650 2473901162496 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 40175 (mod 262144): B = 379140730642 (mod 2473901162496), clock 38, endpoint 534371384 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨379140730642, 2473901162496⟩, 38, [], 38⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379140730642 2473901162496 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 41796 (mod 262144): B = 394438405906 (mod 2473901162496), clock 38, endpoint 15010173386 + 94143178827 z. -/
def route165 : Chain :=
  ⟨⟨394438405906, 2473901162496⟩, 38, [], 38⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394438405906 2473901162496 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 42121 (mod 262144): B = 397505490706 (mod 2473901162496), clock 38, endpoint 1680765545 + 10460353203 z. -/
def route166 : Chain :=
  ⟨⟨397505490706, 2473901162496⟩, 38, [], 38⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397505490706 2473901162496 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 42154 (mod 262144): B = 397816917778 (mod 2473901162496), clock 38, endpoint 560694116 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨397816917778, 2473901162496⟩, 38, [], 38⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397816917778 2473901162496 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 42345 (mod 262144): B = 399619419922 (mod 2473901162496), clock 38, endpoint 187744871 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨399619419922, 2473901162496⟩, 38, [], 38⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399619419922 2473901162496 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 42622 (mod 262144): B = 402233519890 (mod 2473901162496), clock 38, endpoint 5102270963 + 31381059609 z. -/
def route169 : Chain :=
  ⟨⟨402233519890, 2473901162496⟩, 38, [], 38⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402233519890 2473901162496 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 42945 (mod 262144): B = 405281730322 (mod 2473901162496), clock 38, endpoint 1713645683 + 10460353203 z. -/
def route170 : Chain :=
  ⟨⟨405281730322, 2473901162496⟩, 38, [], 38⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405281730322 2473901162496 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 42977 (mod 262144): B = 405583720210 (mod 2473901162496), clock 38, endpoint 571640861 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨405583720210, 2473901162496⟩, 38, [], 38⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405583720210 2473901162496 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 43411 (mod 262144): B = 409679458066 (mod 2473901162496), clock 38, endpoint 5196721556 + 31381059609 z. -/
def route172 : Chain :=
  ⟨⟨409679458066, 2473901162496⟩, 38, [], 38⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409679458066 2473901162496 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 43490 (mod 262144): B = 410424995602 (mod 2473901162496), clock 38, endpoint 1735392863 + 10460353203 z. -/
def route173 : Chain :=
  ⟨⟨410424995602, 2473901162496⟩, 38, [], 38⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410424995602 2473901162496 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 44393 (mod 262144): B = 418946772754 (mod 2473901162496), clock 38, endpoint 590475116 + 3486784401 z. -/
def route174 : Chain :=
  ⟨⟨418946772754, 2473901162496⟩, 38, [], 38⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418946772754 2473901162496 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 44489 (mod 262144): B = 419852742418 (mod 2473901162496), clock 38, endpoint 1775256041 + 10460353203 z. -/
def route175 : Chain :=
  ⟨⟨419852742418, 2473901162496⟩, 38, [], 38⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419852742418 2473901162496 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 44538 (mod 262144): B = 420315164434 (mod 2473901162496), clock 38, endpoint 197467922 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨420315164434, 2473901162496⟩, 38, [], 38⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420315164434 2473901162496 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 44651 (mod 262144): B = 421381566226 (mod 2473901162496), clock 38, endpoint 593906780 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨421381566226, 2473901162496⟩, 38, [], 38⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421381566226 2473901162496 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 44722 (mod 262144): B = 422051606290 (mod 2473901162496), clock 38, endpoint 198283718 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨422051606290, 2473901162496⟩, 38, [], 38⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422051606290 2473901162496 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 44786 (mod 262144): B = 422655586066 (mod 2473901162496), clock 38, endpoint 5361321764 + 31381059609 z. -/
def route179 : Chain :=
  ⟨⟨422655586066, 2473901162496⟩, 38, [], 38⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422655586066 2473901162496 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 44914 (mod 262144): B = 423863545618 (mod 2473901162496), clock 38, endpoint 16129933643 + 94143178827 z. -/
def route180 : Chain :=
  ⟨⟨423863545618, 2473901162496⟩, 38, [], 38⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423863545618 2473901162496 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 44988 (mod 262144): B = 424561897234 (mod 2473901162496), clock 38, endpoint 1795167677 + 10460353203 z. -/
def route181 : Chain :=
  ⟨⟨424561897234, 2473901162496⟩, 38, [], 38⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424561897234 2473901162496 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 45151 (mod 262144): B = 426100158226 (mod 2473901162496), clock 38, endpoint 600557294 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨426100158226, 2473901162496⟩, 38, [], 38⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426100158226 2473901162496 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 45566 (mod 262144): B = 430016589586 (mod 2473901162496), clock 38, endpoint 5454694973 + 31381059609 z. -/
def route183 : Chain :=
  ⟨⟨430016589586, 2473901162496⟩, 38, [], 38⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430016589586 2473901162496 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 45828 (mod 262144): B = 432489131794 (mod 2473901162496), clock 38, endpoint 5486058794 + 31381059609 z. -/
def route184 : Chain :=
  ⟨⟨432489131794, 2473901162496⟩, 38, [], 38⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432489131794 2473901162496 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 46311 (mod 262144): B = 437047291666 (mod 2473901162496), clock 38, endpoint 1847959454 + 10460353203 z. -/
def route185 : Chain :=
  ⟨⟨437047291666, 2473901162496⟩, 38, [], 38⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437047291666 2473901162496 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 46830 (mod 262144): B = 441945190162 (mod 2473901162496), clock 38, endpoint 5606007455 + 31381059609 z. -/
def route186 : Chain :=
  ⟨⟨441945190162, 2473901162496⟩, 38, [], 38⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441945190162 2473901162496 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 47026 (mod 262144): B = 443794878226 (mod 2473901162496), clock 38, endpoint 1876490156 + 10460353203 z. -/
def route187 : Chain :=
  ⟨⟨443794878226, 2473901162496⟩, 38, [], 38⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443794878226 2473901162496 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 47467 (mod 262144): B = 447956676370 (mod 2473901162496), clock 38, endpoint 1894087415 + 10460353203 z. -/
def route188 : Chain :=
  ⟨⟨447956676370, 2473901162496⟩, 38, [], 38⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447956676370 2473901162496 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 47694 (mod 262144): B = 450098917138 (mod 2473901162496), clock 38, endpoint 634381805 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨450098917138, 2473901162496⟩, 38, [], 38⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450098917138 2473901162496 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 47719 (mod 262144): B = 450334846738 (mod 2473901162496), clock 38, endpoint 211571444 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨450334846738, 2473901162496⟩, 38, [], 38⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450334846738 2473901162496 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 47760 (mod 262144): B = 450721771282 (mod 2473901162496), clock 38, endpoint 5717337050 + 31381059609 z. -/
def route191 : Chain :=
  ⟨⟨450721771282, 2473901162496⟩, 38, [], 38⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450721771282 2473901162496 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 47800 (mod 262144): B = 451099258642 (mod 2473901162496), clock 38, endpoint 1907375141 + 10460353203 z. -/
def route192 : Chain :=
  ⟨⟨451099258642, 2473901162496⟩, 38, [], 38⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451099258642 2473901162496 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 48018 (mod 262144): B = 453156564754 (mod 2473901162496), clock 38, endpoint 638691338 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨453156564754, 2473901162496⟩, 38, [], 38⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453156564754 2473901162496 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 48020 (mod 262144): B = 453175439122 (mod 2473901162496), clock 38, endpoint 5748461453 + 31381059609 z. -/
def route194 : Chain :=
  ⟨⟨453175439122, 2473901162496⟩, 38, [], 38⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453175439122 2473901162496 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 48094 (mod 262144): B = 453873790738 (mod 2473901162496), clock 38, endpoint 5757319937 + 31381059609 z. -/
def route195 : Chain :=
  ⟨⟨453873790738, 2473901162496⟩, 38, [], 38⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453873790738 2473901162496 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 48256 (mod 262144): B = 455402614546 (mod 2473901162496), clock 38, endpoint 1925570945 + 10460353203 z. -/
def route196 : Chain :=
  ⟨⟨455402614546, 2473901162496⟩, 38, [], 38⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455402614546 2473901162496 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 48438 (mod 262144): B = 457120182034 (mod 2473901162496), clock 38, endpoint 1932833306 + 10460353203 z. -/
def route197 : Chain :=
  ⟨⟨457120182034, 2473901162496⟩, 38, [], 38⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457120182034 2473901162496 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 48512 (mod 262144): B = 457818533650 (mod 2473901162496), clock 38, endpoint 1935786134 + 10460353203 z. -/
def route198 : Chain :=
  ⟨⟨457818533650, 2473901162496⟩, 38, [], 38⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457818533650 2473901162496 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 48626 (mod 262144): B = 458894372626 (mod 2473901162496), clock 38, endpoint 1940335085 + 10460353203 z. -/
def route199 : Chain :=
  ⟨⟨458894372626, 2473901162496⟩, 38, [], 38⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458894372626 2473901162496 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 48811 (mod 262144): B = 460640251666 (mod 2473901162496), clock 38, endpoint 1947717155 + 10460353203 z. -/
def route200 : Chain :=
  ⟨⟨460640251666, 2473901162496⟩, 38, [], 38⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460640251666 2473901162496 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 48900 (mod 262144): B = 461480161042 (mod 2473901162496), clock 38, endpoint 5853805586 + 31381059609 z. -/
def route201 : Chain :=
  ⟨⟨461480161042, 2473901162496⟩, 38, [], 38⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461480161042 2473901162496 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 48993 (mod 262144): B = 462357819154 (mod 2473901162496), clock 38, endpoint 1954979516 + 10460353203 z. -/
def route202 : Chain :=
  ⟨⟨462357819154, 2473901162496⟩, 38, [], 38⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462357819154 2473901162496 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 49326 (mod 262144): B = 465500401426 (mod 2473901162496), clock 38, endpoint 1968267242 + 10460353203 z. -/
def route203 : Chain :=
  ⟨⟨465500401426, 2473901162496⟩, 38, [], 38⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465500401426 2473901162496 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 49437 (mod 262144): B = 466547928850 (mod 2473901162496), clock 38, endpoint 1972696484 + 10460353203 z. -/
def route204 : Chain :=
  ⟨⟨466547928850, 2473901162496⟩, 38, [], 38⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466547928850 2473901162496 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 49821 (mod 262144): B = 470171807506 (mod 2473901162496), clock 38, endpoint 5964057803 + 31381059609 z. -/
def route205 : Chain :=
  ⟨⟨470171807506, 2473901162496⟩, 38, [], 38⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470171807506 2473901162496 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 50031 (mod 262144): B = 472153616146 (mod 2473901162496), clock 38, endpoint 221822102 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨472153616146, 2473901162496⟩, 38, [], 38⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472153616146 2473901162496 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 50482 (mod 262144): B = 476409786130 (mod 2473901162496), clock 38, endpoint 2014395203 + 10460353203 z. -/
def route207 : Chain :=
  ⟨⟨476409786130, 2473901162496⟩, 38, [], 38⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476409786130 2473901162496 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 50621 (mod 262144): B = 477721554706 (mod 2473901162496), clock 38, endpoint 2019941732 + 10460353203 z. -/
def route208 : Chain :=
  ⟨⟨477721554706, 2473901162496⟩, 38, [], 38⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477721554706 2473901162496 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 50670 (mod 262144): B = 478183976722 (mod 2473901162496), clock 38, endpoint 2021896982 + 10460353203 z. -/
def route209 : Chain :=
  ⟨⟨478183976722, 2473901162496⟩, 38, [], 38⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478183976722 2473901162496 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 50931 (mod 262144): B = 480647081746 (mod 2473901162496), clock 38, endpoint 677437229 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨480647081746, 2473901162496⟩, 38, [], 38⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480647081746 2473901162496 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 51006 (mod 262144): B = 481354870546 (mod 2473901162496), clock 38, endpoint 2035304417 + 10460353203 z. -/
def route211 : Chain :=
  ⟨⟨481354870546, 2473901162496⟩, 38, [], 38⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481354870546 2473901162496 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 51092 (mod 262144): B = 482166468370 (mod 2473901162496), clock 38, endpoint 6116208245 + 31381059609 z. -/
def route212 : Chain :=
  ⟨⟨482166468370, 2473901162496⟩, 38, [], 38⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482166468370 2473901162496 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 51166 (mod 262144): B = 482864819986 (mod 2473901162496), clock 38, endpoint 6125066729 + 31381059609 z. -/
def route213 : Chain :=
  ⟨⟨482864819986, 2473901162496⟩, 38, [], 38⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482864819986 2473901162496 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 51337 (mod 262144): B = 484478578450 (mod 2473901162496), clock 38, endpoint 2048512337 + 10460353203 z. -/
def route214 : Chain :=
  ⟨⟨484478578450, 2473901162496⟩, 38, [], 38⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484478578450 2473901162496 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 53419 (mod 262144): B = 504126795538 (mod 2473901162496), clock 38, endpoint 710530184 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨504126795538, 2473901162496⟩, 38, [], 38⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504126795538 2473901162496 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 53453 (mod 262144): B = 504447659794 (mod 2473901162496), clock 38, endpoint 236994140 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨504447659794, 2473901162496⟩, 38, [], 38⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504447659794 2473901162496 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 53867 (mod 262144): B = 508354653970 (mod 2473901162496), clock 38, endpoint 19345204181 + 94143178827 z. -/
def route217 : Chain :=
  ⟨⟨508354653970, 2473901162496⟩, 38, [], 38⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508354653970 2473901162496 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 54558 (mod 262144): B = 514875748114 (mod 2473901162496), clock 38, endpoint 6531120479 + 31381059609 z. -/
def route218 : Chain :=
  ⟨⟨514875748114, 2473901162496⟩, 38, [], 38⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514875748114 2473901162496 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 54594 (mod 262144): B = 515215486738 (mod 2473901162496), clock 38, endpoint 726158891 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨515215486738, 2473901162496⟩, 38, [], 38⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515215486738 2473901162496 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 54749 (mod 262144): B = 516678250258 (mod 2473901162496), clock 38, endpoint 2184661649 + 10460353203 z. -/
def route220 : Chain :=
  ⟨⟨516678250258, 2473901162496⟩, 38, [], 38⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516678250258 2473901162496 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 54825 (mod 262144): B = 517395476242 (mod 2473901162496), clock 38, endpoint 729231428 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨517395476242, 2473901162496⟩, 38, [], 38⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517395476242 2473901162496 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 54954 (mod 262144): B = 518612872978 (mod 2473901162496), clock 38, endpoint 6578525342 + 31381059609 z. -/
def route222 : Chain :=
  ⟨⟨518612872978, 2473901162496⟩, 38, [], 38⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518612872978 2473901162496 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 55128 (mod 262144): B = 520254942994 (mod 2473901162496), clock 38, endpoint 2199784916 + 10460353203 z. -/
def route223 : Chain :=
  ⟨⟨520254942994, 2473901162496⟩, 38, [], 38⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520254942994 2473901162496 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 55310 (mod 262144): B = 521972510482 (mod 2473901162496), clock 38, endpoint 2207047277 + 10460353203 z. -/
def route224 : Chain :=
  ⟨⟨521972510482, 2473901162496⟩, 38, [], 38⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521972510482 2473901162496 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 55424 (mod 262144): B = 523048349458 (mod 2473901162496), clock 38, endpoint 2211596228 + 10460353203 z. -/
def route225 : Chain :=
  ⟨⟨523048349458, 2473901162496⟩, 38, [], 38⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523048349458 2473901162496 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 55447 (mod 262144): B = 523265404690 (mod 2473901162496), clock 38, endpoint 6637541996 + 31381059609 z. -/
def route226 : Chain :=
  ⟨⟨523265404690, 2473901162496⟩, 38, [], 38⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523265404690 2473901162496 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 55458 (mod 262144): B = 523369213714 (mod 2473901162496), clock 38, endpoint 2212952933 + 10460353203 z. -/
def route227 : Chain :=
  ⟨⟨523369213714, 2473901162496⟩, 38, [], 38⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523369213714 2473901162496 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 55501 (mod 262144): B = 523775012626 (mod 2473901162496), clock 38, endpoint 738222923 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨523775012626, 2473901162496⟩, 38, [], 38⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523775012626 2473901162496 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 55537 (mod 262144): B = 524114751250 (mod 2473901162496), clock 38, endpoint 738701759 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨524114751250, 2473901162496⟩, 38, [], 38⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524114751250 2473901162496 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 55680 (mod 262144): B = 525464268562 (mod 2473901162496), clock 38, endpoint 2221811417 + 10460353203 z. -/
def route230 : Chain :=
  ⟨⟨525464268562, 2473901162496⟩, 38, [], 38⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525464268562 2473901162496 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 55894 (mod 262144): B = 527483825938 (mod 2473901162496), clock 38, endpoint 6691052027 + 31381059609 z. -/
def route231 : Chain :=
  ⟨⟨527483825938, 2473901162496⟩, 38, [], 38⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527483825938 2473901162496 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 56650 (mod 262144): B = 534618337042 (mod 2473901162496), clock 38, endpoint 753505802 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨534618337042, 2473901162496⟩, 38, [], 38⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534618337042 2473901162496 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 57083 (mod 262144): B = 538704637714 (mod 2473901162496), clock 38, endpoint 6833386316 + 31381059609 z. -/
def route233 : Chain :=
  ⟨⟨538704637714, 2473901162496⟩, 38, [], 38⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538704637714 2473901162496 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 57162 (mod 262144): B = 539450175250 (mod 2473901162496), clock 38, endpoint 253438643 + 1162261467 z. -/
def route234 : Chain :=
  ⟨⟨539450175250, 2473901162496⟩, 38, [], 38⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539450175250 2473901162496 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 57199 (mod 262144): B = 539799351058 (mod 2473901162496), clock 38, endpoint 84534230 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨539799351058, 2473901162496⟩, 38, [], 38⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539799351058 2473901162496 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 57320 (mod 262144): B = 540941250322 (mod 2473901162496), clock 38, endpoint 2287252469 + 10460353203 z. -/
def route236 : Chain :=
  ⟨⟨540941250322, 2473901162496⟩, 38, [], 38⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540941250322 2473901162496 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 57451 (mod 262144): B = 542177521426 (mod 2473901162496), clock 38, endpoint 6877439318 + 31381059609 z. -/
def route237 : Chain :=
  ⟨⟨542177521426, 2473901162496⟩, 38, [], 38⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542177521426 2473901162496 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 57505 (mod 262144): B = 542687129362 (mod 2473901162496), clock 38, endpoint 2294634539 + 10460353203 z. -/
def route238 : Chain :=
  ⟨⟨542687129362, 2473901162496⟩, 38, [], 38⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542687129362 2473901162496 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 57542 (mod 262144): B = 543036305170 (mod 2473901162496), clock 38, endpoint 2296110953 + 10460353203 z. -/
def route239 : Chain :=
  ⟨⟨543036305170, 2473901162496⟩, 38, [], 38⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543036305170 2473901162496 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 57835 (mod 262144): B = 545801400082 (mod 2473901162496), clock 38, endpoint 2307802556 + 10460353203 z. -/
def route240 : Chain :=
  ⟨⟨545801400082, 2473901162496⟩, 38, [], 38⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545801400082 2473901162496 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 57970 (mod 262144): B = 547075419922 (mod 2473901162496), clock 38, endpoint 771063158 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨547075419922, 2473901162496⟩, 38, [], 38⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547075419922 2473901162496 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 58043 (mod 262144): B = 547764334354 (mod 2473901162496), clock 38, endpoint 6948307190 + 31381059609 z. -/
def route242 : Chain :=
  ⟨⟨547764334354, 2473901162496⟩, 38, [], 38⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547764334354 2473901162496 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 58057 (mod 262144): B = 547896454930 (mod 2473901162496), clock 38, endpoint 2316661040 + 10460353203 z. -/
def route243 : Chain :=
  ⟨⟨547896454930, 2473901162496⟩, 38, [], 38⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547896454930 2473901162496 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 58112 (mod 262144): B = 548415500050 (mod 2473901162496), clock 38, endpoint 6956567126 + 31381059609 z. -/
def route244 : Chain :=
  ⟨⟨548415500050, 2473901162496⟩, 38, [], 38⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548415500050 2473901162496 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 58802 (mod 262144): B = 554927157010 (mod 2473901162496), clock 38, endpoint 782129612 + 3486784401 z. -/
def route245 : Chain :=
  ⟨⟨554927157010, 2473901162496⟩, 38, [], 38⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554927157010 2473901162496 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 59347 (mod 262144): B = 560070422290 (mod 2473901162496), clock 38, endpoint 7104408041 + 31381059609 z. -/
def route246 : Chain :=
  ⟨⟨560070422290, 2473901162496⟩, 38, [], 38⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560070422290 2473901162496 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 59352 (mod 262144): B = 560117608210 (mod 2473901162496), clock 38, endpoint 2368335530 + 10460353203 z. -/
def route247 : Chain :=
  ⟨⟨560117608210, 2473901162496⟩, 38, [], 38⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560117608210 2473901162496 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 59734 (mod 262144): B = 563722612498 (mod 2473901162496), clock 38, endpoint 2383578506 + 10460353203 z. -/
def route248 : Chain :=
  ⟨⟨563722612498, 2473901162496⟩, 38, [], 38⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563722612498 2473901162496 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 59870 (mod 262144): B = 565006069522 (mod 2473901162496), clock 38, endpoint 7167015974 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨565006069522, 2473901162496⟩, 38, [], 38⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565006069522 2473901162496 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 59888 (mod 262144): B = 565175938834 (mod 2473901162496), clock 38, endpoint 21507512222 + 94143178827 z. -/
def route250 : Chain :=
  ⟨⟨565175938834, 2473901162496⟩, 38, [], 38⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565175938834 2473901162496 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 60402 (mod 262144): B = 570026651410 (mod 2473901162496), clock 38, endpoint 803411255 + 3486784401 z. -/
def route251 : Chain :=
  ⟨⟨570026651410, 2473901162496⟩, 38, [], 38⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570026651410 2473901162496 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 60434 (mod 262144): B = 570328641298 (mod 2473901162496), clock 38, endpoint 2411510663 + 10460353203 z. -/
def route252 : Chain :=
  ⟨⟨570328641298, 2473901162496⟩, 38, [], 38⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570328641298 2473901162496 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 60649 (mod 262144): B = 572357635858 (mod 2473901162496), clock 38, endpoint 268898870 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨572357635858, 2473901162496⟩, 38, [], 38⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572357635858 2473901162496 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 60722 (mod 262144): B = 573046550290 (mod 2473901162496), clock 38, endpoint 7269008249 + 31381059609 z. -/
def route254 : Chain :=
  ⟨⟨573046550290, 2473901162496⟩, 38, [], 38⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573046550290 2473901162496 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 61419 (mod 262144): B = 579624267538 (mod 2473901162496), clock 38, endpoint 7352445593 + 31381059609 z. -/
def route255 : Chain :=
  ⟨⟨579624267538, 2473901162496⟩, 38, [], 38⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579624267538 2473901162496 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 62150 (mod 262144): B = 586522849042 (mod 2473901162496), clock 38, endpoint 826661450 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨586522849042, 2473901162496⟩, 38, [], 38⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586522849042 2473901162496 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 62446 (mod 262144): B = 589316255506 (mod 2473901162496), clock 38, endpoint 830598554 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨589316255506, 2473901162496⟩, 38, [], 38⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589316255506 2473901162496 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 62890 (mod 262144): B = 593506365202 (mod 2473901162496), clock 38, endpoint 836504210 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨593506365202, 2473901162496⟩, 38, [], 38⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593506365202 2473901162496 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 63344 (mod 262144): B = 597790846738 (mod 2473901162496), clock 38, endpoint 22748657645 + 94143178827 z. -/
def route259 : Chain :=
  ⟨⟨597790846738, 2473901162496⟩, 38, [], 38⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597790846738 2473901162496 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 63778 (mod 262144): B = 601886584594 (mod 2473901162496), clock 38, endpoint 848315522 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨601886584594, 2473901162496⟩, 38, [], 38⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601886584594 2473901162496 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 63955 (mod 262144): B = 603556966162 (mod 2473901162496), clock 38, endpoint 7656028229 + 31381059609 z. -/
def route261 : Chain :=
  ⟨⟨603556966162, 2473901162496⟩, 38, [], 38⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603556966162 2473901162496 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 64192 (mod 262144): B = 605793578770 (mod 2473901162496), clock 38, endpoint 2561466440 + 10460353203 z. -/
def route262 : Chain :=
  ⟨⟨605793578770, 2473901162496⟩, 38, [], 38⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605793578770 2473901162496 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 65135 (mod 262144): B = 614692843282 (mod 2473901162496), clock 38, endpoint 288788339 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨614692843282, 2473901162496⟩, 38, [], 38⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614692843282 2473901162496 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 65267 (mod 262144): B = 615938551570 (mod 2473901162496), clock 38, endpoint 868120751 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨615938551570, 2473901162496⟩, 38, [], 38⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615938551570 2473901162496 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 65328 (mod 262144): B = 616514219794 (mod 2473901162496), clock 38, endpoint 7820389019 + 31381059609 z. -/
def route265 : Chain :=
  ⟨⟨616514219794, 2473901162496⟩, 38, [], 38⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616514219794 2473901162496 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 65378 (mod 262144): B = 616986078994 (mod 2473901162496), clock 38, endpoint 869597165 + 3486784401 z. -/
def route266 : Chain :=
  ⟨⟨616986078994, 2473901162496⟩, 38, [], 38⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616986078994 2473901162496 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 65449 (mod 262144): B = 617656119058 (mod 2473901162496), clock 38, endpoint 290180513 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨617656119058, 2473901162496⟩, 38, [], 38⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617656119058 2473901162496 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 66236 (mod 262144): B = 625083182866 (mod 2473901162496), clock 38, endpoint 2643028337 + 10460353203 z. -/
def route268 : Chain :=
  ⟨⟨625083182866, 2473901162496⟩, 38, [], 38⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625083182866 2473901162496 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 66384 (mod 262144): B = 626479886098 (mod 2473901162496), clock 38, endpoint 2648933993 + 10460353203 z. -/
def route269 : Chain :=
  ⟨⟨626479886098, 2473901162496⟩, 38, [], 38⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626479886098 2473901162496 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 66422 (mod 262144): B = 626838499090 (mod 2473901162496), clock 38, endpoint 2650450310 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨626838499090, 2473901162496⟩, 38, [], 38⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626838499090 2473901162496 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 66525 (mod 262144): B = 627810529042 (mod 2473901162496), clock 38, endpoint 884853443 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨627810529042, 2473901162496⟩, 38, [], 38⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627810529042 2473901162496 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 66606 (mod 262144): B = 628574940946 (mod 2473901162496), clock 38, endpoint 2657792477 + 10460353203 z. -/
def route272 : Chain :=
  ⟨⟨628574940946, 2473901162496⟩, 38, [], 38⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 628574940946 2473901162496 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 66862 (mod 262144): B = 630990860050 (mod 2473901162496), clock 38, endpoint 2668007666 + 10460353203 z. -/
def route273 : Chain :=
  ⟨⟨630990860050, 2473901162496⟩, 38, [], 38⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630990860050 2473901162496 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 66923 (mod 262144): B = 631566528274 (mod 2473901162496), clock 38, endpoint 890147252 + 3486784401 z. -/
def route274 : Chain :=
  ⟨⟨631566528274, 2473901162496⟩, 38, [], 38⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631566528274 2473901162496 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 67439 (mod 262144): B = 636436115218 (mod 2473901162496), clock 38, endpoint 299003528 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨636436115218, 2473901162496⟩, 38, [], 38⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636436115218 2473901162496 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 67755 (mod 262144): B = 639418265362 (mod 2473901162496), clock 38, endpoint 901213706 + 3486784401 z. -/
def route276 : Chain :=
  ⟨⟨639418265362, 2473901162496⟩, 38, [], 38⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639418265362 2473901162496 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 68014 (mod 262144): B = 641862496018 (mod 2473901162496), clock 38, endpoint 904658672 + 3486784401 z. -/
def route277 : Chain :=
  ⟨⟨641862496018, 2473901162496⟩, 38, [], 38⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641862496018 2473901162496 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 68754 (mod 262144): B = 648846012178 (mod 2473901162496), clock 38, endpoint 914501432 + 3486784401 z. -/
def route278 : Chain :=
  ⟨⟨648846012178, 2473901162496⟩, 38, [], 38⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 648846012178 2473901162496 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 68871 (mod 262144): B = 649950162706 (mod 2473901162496), clock 38, endpoint 305352551 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨649950162706, 2473901162496⟩, 38, [], 38⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649950162706 2473901162496 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 68983 (mod 262144): B = 651007127314 (mod 2473901162496), clock 38, endpoint 2752642100 + 10460353203 z. -/
def route280 : Chain :=
  ⟨⟨651007127314, 2473901162496⟩, 38, [], 38⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 651007127314 2473901162496 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 69522 (mod 262144): B = 656093769490 (mod 2473901162496), clock 38, endpoint 924716621 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨656093769490, 2473901162496⟩, 38, [], 38⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 656093769490 2473901162496 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 70531 (mod 262144): B = 665615888146 (mod 2473901162496), clock 38, endpoint 8443236206 + 31381059609 z. -/
def route282 : Chain :=
  ⟨⟨665615888146, 2473901162496⟩, 38, [], 38⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665615888146 2473901162496 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 70567 (mod 262144): B = 665955626770 (mod 2473901162496), clock 38, endpoint 938616194 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨665955626770, 2473901162496⟩, 38, [], 38⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665955626770 2473901162496 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 70916 (mod 262144): B = 669249203986 (mod 2473901162496), clock 38, endpoint 2829774755 + 10460353203 z. -/
def route284 : Chain :=
  ⟨⟨669249203986, 2473901162496⟩, 38, [], 38⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669249203986 2473901162496 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 70919 (mod 262144): B = 669277515538 (mod 2473901162496), clock 38, endpoint 943298156 + 3486784401 z. -/
def route285 : Chain :=
  ⟨⟨669277515538, 2473901162496⟩, 38, [], 38⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669277515538 2473901162496 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 71088 (mod 262144): B = 670872399634 (mod 2473901162496), clock 38, endpoint 8509914254 + 31381059609 z. -/
def route286 : Chain :=
  ⟨⟨670872399634, 2473901162496⟩, 38, [], 38⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 670872399634 2473901162496 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 71172 (mod 262144): B = 671665123090 (mod 2473901162496), clock 38, endpoint 2839989944 + 10460353203 z. -/
def route287 : Chain :=
  ⟨⟨671665123090, 2473901162496⟩, 38, [], 38⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671665123090 2473901162496 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 71457 (mod 262144): B = 674354720530 (mod 2473901162496), clock 38, endpoint 8554086965 + 31381059609 z. -/
def route288 : Chain :=
  ⟨⟨674354720530, 2473901162496⟩, 38, [], 38⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674354720530 2473901162496 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 71511 (mod 262144): B = 674864328466 (mod 2473901162496), clock 38, endpoint 2853517088 + 10460353203 z. -/
def route289 : Chain :=
  ⟨⟨674864328466, 2473901162496⟩, 38, [], 38⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674864328466 2473901162496 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 71581 (mod 262144): B = 675524931346 (mod 2473901162496), clock 38, endpoint 317367812 + 1162261467 z. -/
def route290 : Chain :=
  ⟨⟨675524931346, 2473901162496⟩, 38, [], 38⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675524931346 2473901162496 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 71602 (mod 262144): B = 675723112210 (mod 2473901162496), clock 38, endpoint 8571444806 + 31381059609 z. -/
def route291 : Chain :=
  ⟨⟨675723112210, 2473901162496⟩, 38, [], 38⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675723112210 2473901162496 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 71677 (mod 262144): B = 676430901010 (mod 2473901162496), clock 38, endpoint 953380334 + 3486784401 z. -/
def route292 : Chain :=
  ⟨⟨676430901010, 2473901162496⟩, 38, [], 38⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676430901010 2473901162496 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 72302 (mod 262144): B = 682329141010 (mod 2473901162496), clock 38, endpoint 8655241274 + 31381059609 z. -/
def route293 : Chain :=
  ⟨⟨682329141010, 2473901162496⟩, 38, [], 38⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682329141010 2473901162496 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 72340 (mod 262144): B = 682687754002 (mod 2473901162496), clock 38, endpoint 8659790225 + 31381059609 z. -/
def route294 : Chain :=
  ⟨⟨682687754002, 2473901162496⟩, 38, [], 38⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682687754002 2473901162496 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 72509 (mod 262144): B = 684282638098 (mod 2473901162496), clock 38, endpoint 964446788 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨684282638098, 2473901162496⟩, 38, [], 38⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684282638098 2473901162496 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 72541 (mod 262144): B = 684584627986 (mod 2473901162496), clock 38, endpoint 2894617262 + 10460353203 z. -/
def route296 : Chain :=
  ⟨⟨684584627986, 2473901162496⟩, 38, [], 38⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684584627986 2473901162496 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 73055 (mod 262144): B = 689435340562 (mod 2473901162496), clock 38, endpoint 971709149 + 3486784401 z. -/
def route297 : Chain :=
  ⟨⟨689435340562, 2473901162496⟩, 38, [], 38⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689435340562 2473901162496 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 73182 (mod 262144): B = 690633862930 (mod 2473901162496), clock 38, endpoint 2920195136 + 10460353203 z. -/
def route298 : Chain :=
  ⟨⟨690633862930, 2473901162496⟩, 38, [], 38⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690633862930 2473901162496 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 73202 (mod 262144): B = 690822606610 (mod 2473901162496), clock 38, endpoint 8762979593 + 31381059609 z. -/
def route299 : Chain :=
  ⟨⟨690822606610, 2473901162496⟩, 38, [], 38⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690822606610 2473901162496 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 73367 (mod 262144): B = 692379741970 (mod 2473901162496), clock 38, endpoint 2927577206 + 10460353203 z. -/
def route300 : Chain :=
  ⟨⟨692379741970, 2473901162496⟩, 38, [], 38⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692379741970 2473901162496 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 73552 (mod 262144): B = 694125621010 (mod 2473901162496), clock 38, endpoint 2934959276 + 10460353203 z. -/
def route301 : Chain :=
  ⟨⟨694125621010, 2473901162496⟩, 38, [], 38⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694125621010 2473901162496 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 73558 (mod 262144): B = 694182244114 (mod 2473901162496), clock 38, endpoint 26416788248 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨694182244114, 2473901162496⟩, 38, [], 38⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694182244114 2473901162496 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 73591 (mod 262144): B = 694493671186 (mod 2473901162496), clock 38, endpoint 978838499 + 3486784401 z. -/
def route303 : Chain :=
  ⟨⟨694493671186, 2473901162496⟩, 38, [], 38⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694493671186 2473901162496 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 73697 (mod 262144): B = 695494012690 (mod 2473901162496), clock 38, endpoint 2940745223 + 10460353203 z. -/
def route304 : Chain :=
  ⟨⟨695494012690, 2473901162496⟩, 38, [], 38⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695494012690 2473901162496 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 73774 (mod 262144): B = 696220675858 (mod 2473901162496), clock 38, endpoint 2943817760 + 10460353203 z. -/
def route305 : Chain :=
  ⟨⟨696220675858, 2473901162496⟩, 38, [], 38⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696220675858 2473901162496 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 74030 (mod 262144): B = 698636594962 (mod 2473901162496), clock 38, endpoint 2954032949 + 10460353203 z. -/
def route306 : Chain :=
  ⟨⟨698636594962, 2473901162496⟩, 38, [], 38⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698636594962 2473901162496 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 74368 (mod 262144): B = 701826363154 (mod 2473901162496), clock 38, endpoint 989173397 + 3486784401 z. -/
def route307 : Chain :=
  ⟨⟨701826363154, 2473901162496⟩, 38, [], 38⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701826363154 2473901162496 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 75246 (mod 262144): B = 710112210706 (mod 2473901162496), clock 38, endpoint 9007665284 + 31381059609 z. -/
def route308 : Chain :=
  ⟨⟨710112210706, 2473901162496⟩, 38, [], 38⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 710112210706 2473901162496 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 75411 (mod 262144): B = 711669346066 (mod 2473901162496), clock 38, endpoint 3009139103 + 10460353203 z. -/
def route309 : Chain :=
  ⟨⟨711669346066, 2473901162496⟩, 38, [], 38⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711669346066 2473901162496 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 75497 (mod 262144): B = 712480943890 (mod 2473901162496), clock 38, endpoint 1004190257 + 3486784401 z. -/
def route310 : Chain :=
  ⟨⟨712480943890, 2473901162496⟩, 38, [], 38⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 712480943890 2473901162496 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 75945 (mod 262144): B = 716708802322 (mod 2473901162496), clock 38, endpoint 3030447350 + 10460353203 z. -/
def route311 : Chain :=
  ⟨⟨716708802322, 2473901162496⟩, 38, [], 38⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716708802322 2473901162496 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 75963 (mod 262144): B = 716878671634 (mod 2473901162496), clock 38, endpoint 3031165604 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨716878671634, 2473901162496⟩, 38, [], 38⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716878671634 2473901162496 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 76288 (mod 262144): B = 719945756434 (mod 2473901162496), clock 38, endpoint 9132402314 + 31381059609 z. -/
def route313 : Chain :=
  ⟨⟨719945756434, 2473901162496⟩, 38, [], 38⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719945756434 2473901162496 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 76376 (mod 262144): B = 720776228626 (mod 2473901162496), clock 38, endpoint 3047645576 + 10460353203 z. -/
def route314 : Chain :=
  ⟨⟨720776228626, 2473901162496⟩, 38, [], 38⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720776228626 2473901162496 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 76477 (mod 262144): B = 721729384210 (mod 2473901162496), clock 38, endpoint 1017225263 + 3486784401 z. -/
def route315 : Chain :=
  ⟨⟨721729384210, 2473901162496⟩, 38, [], 38⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 721729384210 2473901162496 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 76860 (mod 262144): B = 725343825682 (mod 2473901162496), clock 38, endpoint 3066958667 + 10460353203 z. -/
def route316 : Chain :=
  ⟨⟨725343825682, 2473901162496⟩, 38, [], 38⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725343825682 2473901162496 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 78084 (mod 262144): B = 736894938898 (mod 2473901162496), clock 38, endpoint 3115800038 + 10460353203 z. -/
def route317 : Chain :=
  ⟨⟨736894938898, 2473901162496⟩, 38, [], 38⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736894938898 2473901162496 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 78146 (mod 262144): B = 737480044306 (mod 2473901162496), clock 38, endpoint 3118274030 + 10460353203 z. -/
def route318 : Chain :=
  ⟨⟨737480044306, 2473901162496⟩, 38, [], 38⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737480044306 2473901162496 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 78158 (mod 262144): B = 737593290514 (mod 2473901162496), clock 38, endpoint 3118752866 + 10460353203 z. -/
def route319 : Chain :=
  ⟨⟨737593290514, 2473901162496⟩, 38, [], 38⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 737593290514 2473901162496 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 78383 (mod 262144): B = 739716656914 (mod 2473901162496), clock 38, endpoint 1042577021 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨739716656914, 2473901162496⟩, 38, [], 38⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739716656914 2473901162496 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 78562 (mod 262144): B = 741405912850 (mod 2473901162496), clock 38, endpoint 3134873711 + 10460353203 z. -/
def route321 : Chain :=
  ⟨⟨741405912850, 2473901162496⟩, 38, [], 38⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741405912850 2473901162496 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 78753 (mod 262144): B = 743208414994 (mod 2473901162496), clock 38, endpoint 3142495199 + 10460353203 z. -/
def route322 : Chain :=
  ⟨⟨743208414994, 2473901162496⟩, 38, [], 38⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 743208414994 2473901162496 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 78861 (mod 262144): B = 744227630866 (mod 2473901162496), clock 38, endpoint 349644971 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨744227630866, 2473901162496⟩, 38, [], 38⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744227630866 2473901162496 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 78898 (mod 262144): B = 744576806674 (mod 2473901162496), clock 38, endpoint 3148281146 + 10460353203 z. -/
def route324 : Chain :=
  ⟨⟨744576806674, 2473901162496⟩, 38, [], 38⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744576806674 2473901162496 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 79280 (mod 262144): B = 748181810962 (mod 2473901162496), clock 38, endpoint 28471717100 + 94143178827 z. -/
def route325 : Chain :=
  ⟨⟨748181810962, 2473901162496⟩, 38, [], 38⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 748181810962 2473901162496 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 79529 (mod 262144): B = 750531669778 (mod 2473901162496), clock 38, endpoint 1057819997 + 3486784401 z. -/
def route326 : Chain :=
  ⟨⟨750531669778, 2473901162496⟩, 38, [], 38⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750531669778 2473901162496 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 79792 (mod 262144): B = 753013649170 (mod 2473901162496), clock 38, endpoint 3183954500 + 10460353203 z. -/
def route327 : Chain :=
  ⟨⟨753013649170, 2473901162496⟩, 38, [], 38⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 753013649170 2473901162496 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 80000 (mod 262144): B = 754976583442 (mod 2473901162496), clock 38, endpoint 9576763022 + 31381059609 z. -/
def route328 : Chain :=
  ⟨⟨754976583442, 2473901162496⟩, 38, [], 38⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754976583442 2473901162496 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 80004 (mod 262144): B = 755014332178 (mod 2473901162496), clock 38, endpoint 9577241858 + 31381059609 z. -/
def route329 : Chain :=
  ⟨⟨755014332178, 2473901162496⟩, 38, [], 38⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 755014332178 2473901162496 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 80352 (mod 262144): B = 758298472210 (mod 2473901162496), clock 38, endpoint 1068766742 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨758298472210, 2473901162496⟩, 38, [], 38⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758298472210 2473901162496 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 80537 (mod 262144): B = 760044351250 (mod 2473901162496), clock 38, endpoint 1071227432 + 3486784401 z. -/
def route331 : Chain :=
  ⟨⟨760044351250, 2473901162496⟩, 38, [], 38⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 760044351250 2473901162496 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 80592 (mod 262144): B = 760563396370 (mod 2473901162496), clock 38, endpoint 9647630894 + 31381059609 z. -/
def route332 : Chain :=
  ⟨⟨760563396370, 2473901162496⟩, 38, [], 38⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 760563396370 2473901162496 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 80722 (mod 262144): B = 761790230290 (mod 2473901162496), clock 38, endpoint 1073688122 + 3486784401 z. -/
def route333 : Chain :=
  ⟨⟨761790230290, 2473901162496⟩, 38, [], 38⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761790230290 2473901162496 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 80884 (mod 262144): B = 763319054098 (mod 2473901162496), clock 38, endpoint 9682585991 + 31381059609 z. -/
def route334 : Chain :=
  ⟨⟨763319054098, 2473901162496⟩, 38, [], 38⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763319054098 2473901162496 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 80907 (mod 262144): B = 763536109330 (mod 2473901162496), clock 38, endpoint 1076148812 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨763536109330, 2473901162496⟩, 38, [], 38⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763536109330 2473901162496 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 81629 (mod 262144): B = 770349756178 (mod 2473901162496), clock 38, endpoint 1085752154 + 3486784401 z. -/
def route336 : Chain :=
  ⟨⟨770349756178, 2473901162496⟩, 38, [], 38⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770349756178 2473901162496 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 81896 (mod 262144): B = 772869484306 (mod 2473901162496), clock 38, endpoint 9803731745 + 31381059609 z. -/
def route337 : Chain :=
  ⟨⟨772869484306, 2473901162496⟩, 38, [], 38⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772869484306 2473901162496 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 82017 (mod 262144): B = 774011383570 (mod 2473901162496), clock 38, endpoint 1090912952 + 3486784401 z. -/
def route338 : Chain :=
  ⟨⟨774011383570, 2473901162496⟩, 38, [], 38⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 774011383570 2473901162496 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 82320 (mod 262144): B = 776870850322 (mod 2473901162496), clock 38, endpoint 3284829488 + 10460353203 z. -/
def route339 : Chain :=
  ⟨⟨776870850322, 2473901162496⟩, 38, [], 38⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 776870850322 2473901162496 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 82393 (mod 262144): B = 777559764754 (mod 2473901162496), clock 38, endpoint 121768238 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨777559764754, 2473901162496⟩, 38, [], 38⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 777559764754 2473901162496 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 82766 (mod 262144): B = 781079834386 (mod 2473901162496), clock 38, endpoint 1100875421 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨781079834386, 2473901162496⟩, 38, [], 38⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781079834386 2473901162496 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 82840 (mod 262144): B = 781778186002 (mod 2473901162496), clock 38, endpoint 1101859697 + 3486784401 z. -/
def route342 : Chain :=
  ⟨⟨781778186002, 2473901162496⟩, 38, [], 38⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781778186002 2473901162496 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 82951 (mod 262144): B = 782825713426 (mod 2473901162496), clock 38, endpoint 1103336111 + 3486784401 z. -/
def route343 : Chain :=
  ⟨⟨782825713426, 2473901162496⟩, 38, [], 38⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782825713426 2473901162496 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 83122 (mod 262144): B = 784439471890 (mod 2473901162496), clock 38, endpoint 3316831760 + 10460353203 z. -/
def route344 : Chain :=
  ⟨⟨784439471890, 2473901162496⟩, 38, [], 38⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784439471890 2473901162496 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 84278 (mod 262144): B = 795348856594 (mod 2473901162496), clock 38, endpoint 3362959721 + 10460353203 z. -/
def route345 : Chain :=
  ⟨⟨795348856594, 2473901162496⟩, 38, [], 38⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795348856594 2473901162496 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 84310 (mod 262144): B = 795650846482 (mod 2473901162496), clock 38, endpoint 10092709856 + 31381059609 z. -/
def route346 : Chain :=
  ⟨⟨795650846482, 2473901162496⟩, 38, [], 38⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 795650846482 2473901162496 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 84734 (mod 262144): B = 799652212498 (mod 2473901162496), clock 38, endpoint 3381155525 + 10460353203 z. -/
def route347 : Chain :=
  ⟨⟨799652212498, 2473901162496⟩, 38, [], 38⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799652212498 2473901162496 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 84990 (mod 262144): B = 802068131602 (mod 2473901162496), clock 38, endpoint 3391370714 + 10460353203 z. -/
def route348 : Chain :=
  ⟨⟨802068131602, 2473901162496⟩, 38, [], 38⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 802068131602 2473901162496 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 85231 (mod 262144): B = 804342492946 (mod 2473901162496), clock 38, endpoint 3400987358 + 10460353203 z. -/
def route349 : Chain :=
  ⟨⟨804342492946, 2473901162496⟩, 38, [], 38⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 804342492946 2473901162496 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 85277 (mod 262144): B = 804776603410 (mod 2473901162496), clock 38, endpoint 3402822899 + 10460353203 z. -/
def route350 : Chain :=
  ⟨⟨804776603410, 2473901162496⟩, 38, [], 38⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 804776603410 2473901162496 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 85353 (mod 262144): B = 805493829394 (mod 2473901162496), clock 38, endpoint 378428393 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨805493829394, 2473901162496⟩, 38, [], 38⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805493829394 2473901162496 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 86004 (mod 262144): B = 811637436178 (mod 2473901162496), clock 38, endpoint 30886491935 + 94143178827 z. -/
def route352 : Chain :=
  ⟨⟨811637436178, 2473901162496⟩, 38, [], 38⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811637436178 2473901162496 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 86467 (mod 262144): B = 816006852370 (mod 2473901162496), clock 38, endpoint 10350922691 + 31381059609 z. -/
def route353 : Chain :=
  ⟨⟨816006852370, 2473901162496⟩, 38, [], 38⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816006852370 2473901162496 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 86576 (mod 262144): B = 817035505426 (mod 2473901162496), clock 38, endpoint 10363970999 + 31381059609 z. -/
def route354 : Chain :=
  ⟨⟨817035505426, 2473901162496⟩, 38, [], 38⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817035505426 2473901162496 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 87723 (mod 262144): B = 827859955474 (mod 2473901162496), clock 38, endpoint 10501277501 + 31381059609 z. -/
def route355 : Chain :=
  ⟨⟨827859955474, 2473901162496⟩, 38, [], 38⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827859955474 2473901162496 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 88918 (mod 262144): B = 839137390354 (mod 2473901162496), clock 38, endpoint 10644330044 + 31381059609 z. -/
def route356 : Chain :=
  ⟨⟨839137390354, 2473901162496⟩, 38, [], 38⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 839137390354 2473901162496 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 89104 (mod 262144): B = 840892706578 (mod 2473901162496), clock 38, endpoint 10666595963 + 31381059609 z. -/
def route357 : Chain :=
  ⟨⟨840892706578, 2473901162496⟩, 38, [], 38⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840892706578 2473901162496 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 89277 (mod 262144): B = 842525339410 (mod 2473901162496), clock 38, endpoint 10687305665 + 31381059609 z. -/
def route358 : Chain :=
  ⟨⟨842525339410, 2473901162496⟩, 38, [], 38⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842525339410 2473901162496 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 89363 (mod 262144): B = 843336937234 (mod 2473901162496), clock 38, endpoint 10697600657 + 31381059609 z. -/
def route359 : Chain :=
  ⟨⟨843336937234, 2473901162496⟩, 38, [], 38⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843336937234 2473901162496 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 89377 (mod 262144): B = 843469057810 (mod 2473901162496), clock 38, endpoint 3566425529 + 10460353203 z. -/
def route360 : Chain :=
  ⟨⟨843469057810, 2473901162496⟩, 38, [], 38⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843469057810 2473901162496 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 89415 (mod 262144): B = 843827670802 (mod 2473901162496), clock 38, endpoint 3567941846 + 10460353203 z. -/
def route361 : Chain :=
  ⟨⟨843827670802, 2473901162496⟩, 38, [], 38⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843827670802 2473901162496 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 89487 (mod 262144): B = 844507148050 (mod 2473901162496), clock 38, endpoint 396757208 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨844507148050, 2473901162496⟩, 38, [], 38⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844507148050 2473901162496 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 89583 (mod 262144): B = 845413117714 (mod 2473901162496), clock 38, endpoint 1191548522 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨845413117714, 2473901162496⟩, 38, [], 38⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845413117714 2473901162496 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 89599 (mod 262144): B = 845564112658 (mod 2473901162496), clock 38, endpoint 3575284013 + 10460353203 z. -/
def route364 : Chain :=
  ⟨⟨845564112658, 2473901162496⟩, 38, [], 38⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845564112658 2473901162496 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 90032 (mod 262144): B = 849650413330 (mod 2473901162496), clock 38, endpoint 10777686140 + 31381059609 z. -/
def route365 : Chain :=
  ⟨⟨849650413330, 2473901162496⟩, 38, [], 38⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 849650413330 2473901162496 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 90194 (mod 262144): B = 851179237138 (mod 2473901162496), clock 38, endpoint 3599026346 + 10460353203 z. -/
def route366 : Chain :=
  ⟨⟨851179237138, 2473901162496⟩, 38, [], 38⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851179237138 2473901162496 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 90207 (mod 262144): B = 851301920530 (mod 2473901162496), clock 38, endpoint 3599545088 + 10460353203 z. -/
def route367 : Chain :=
  ⟨⟨851301920530, 2473901162496⟩, 38, [], 38⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851301920530 2473901162496 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 90976 (mod 262144): B = 858559115026 (mod 2473901162496), clock 38, endpoint 403358951 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨858559115026, 2473901162496⟩, 38, [], 38⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858559115026 2473901162496 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 91480 (mod 262144): B = 863315455762 (mod 2473901162496), clock 38, endpoint 10951025123 + 31381059609 z. -/
def route369 : Chain :=
  ⟨⟨863315455762, 2473901162496⟩, 38, [], 38⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863315455762 2473901162496 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 91606 (mod 262144): B = 864504540946 (mod 2473901162496), clock 38, endpoint 3655369496 + 10460353203 z. -/
def route370 : Chain :=
  ⟨⟨864504540946, 2473901162496⟩, 38, [], 38⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864504540946 2473901162496 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 91793 (mod 262144): B = 866269294354 (mod 2473901162496), clock 38, endpoint 1220943791 + 3486784401 z. -/
def route371 : Chain :=
  ⟨⟨866269294354, 2473901162496⟩, 38, [], 38⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866269294354 2473901162496 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 91902 (mod 262144): B = 867297947410 (mod 2473901162496), clock 38, endpoint 3667180808 + 10460353203 z. -/
def route372 : Chain :=
  ⟨⟨867297947410, 2473901162496⟩, 38, [], 38⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867297947410 2473901162496 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 91977 (mod 262144): B = 868005736210 (mod 2473901162496), clock 38, endpoint 3670173539 + 10460353203 z. -/
def route373 : Chain :=
  ⟨⟨868005736210, 2473901162496⟩, 38, [], 38⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868005736210 2473901162496 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 92071 (mod 262144): B = 868892831506 (mod 2473901162496), clock 38, endpoint 1224641477 + 3486784401 z. -/
def route374 : Chain :=
  ⟨⟨868892831506, 2473901162496⟩, 38, [], 38⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868892831506 2473901162496 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 92087 (mod 262144): B = 869043826450 (mod 2473901162496), clock 38, endpoint 3674562878 + 10460353203 z. -/
def route375 : Chain :=
  ⟨⟨869043826450, 2473901162496⟩, 38, [], 38⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869043826450 2473901162496 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 92158 (mod 262144): B = 869713866514 (mod 2473901162496), clock 38, endpoint 3677395997 + 10460353203 z. -/
def route376 : Chain :=
  ⟨⟨869713866514, 2473901162496⟩, 38, [], 38⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869713866514 2473901162496 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 92176 (mod 262144): B = 869883735826 (mod 2473901162496), clock 38, endpoint 11034342755 + 31381059609 z. -/
def route377 : Chain :=
  ⟨⟨869883735826, 2473901162496⟩, 38, [], 38⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869883735826 2473901162496 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 92435 (mod 262144): B = 872327966482 (mod 2473901162496), clock 38, endpoint 11065347449 + 31381059609 z. -/
def route378 : Chain :=
  ⟨⟨872327966482, 2473901162496⟩, 38, [], 38⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872327966482 2473901162496 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 92713 (mod 262144): B = 874951503634 (mod 2473901162496), clock 38, endpoint 3699542207 + 10460353203 z. -/
def route379 : Chain :=
  ⟨⟨874951503634, 2473901162496⟩, 38, [], 38⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874951503634 2473901162496 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 92718 (mod 262144): B = 874998689554 (mod 2473901162496), clock 38, endpoint 1233247241 + 3486784401 z. -/
def route380 : Chain :=
  ⟨⟨874998689554, 2473901162496⟩, 38, [], 38⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 874998689554 2473901162496 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 92903 (mod 262144): B = 876744568594 (mod 2473901162496), clock 38, endpoint 1235707931 + 3486784401 z. -/
def route381 : Chain :=
  ⟨⟨876744568594, 2473901162496⟩, 38, [], 38⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 876744568594 2473901162496 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 93097 (mod 262144): B = 878575382290 (mod 2473901162496), clock 38, endpoint 11144594972 + 31381059609 z. -/
def route382 : Chain :=
  ⟨⟨878575382290, 2473901162496⟩, 38, [], 38⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878575382290 2473901162496 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 93449 (mod 262144): B = 881897271058 (mod 2473901162496), clock 38, endpoint 1242970292 + 3486784401 z. -/
def route383 : Chain :=
  ⟨⟨881897271058, 2473901162496⟩, 38, [], 38⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881897271058 2473901162496 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 93458 (mod 262144): B = 881982205714 (mod 2473901162496), clock 38, endpoint 1243090001 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨881982205714, 2473901162496⟩, 38, [], 38⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881982205714 2473901162496 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 93576 (mod 262144): B = 883095793426 (mod 2473901162496), clock 38, endpoint 3733978565 + 10460353203 z. -/
def route385 : Chain :=
  ⟨⟨883095793426, 2473901162496⟩, 38, [], 38⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883095793426 2473901162496 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 93636 (mod 262144): B = 883662024466 (mod 2473901162496), clock 38, endpoint 11209118249 + 31381059609 z. -/
def route386 : Chain :=
  ⟨⟨883662024466, 2473901162496⟩, 38, [], 38⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883662024466 2473901162496 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 93675 (mod 262144): B = 884030074642 (mod 2473901162496), clock 38, endpoint 3737928971 + 10460353203 z. -/
def route387 : Chain :=
  ⟨⟨884030074642, 2473901162496⟩, 38, [], 38⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884030074642 2473901162496 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 93857 (mod 262144): B = 885747642130 (mod 2473901162496), clock 38, endpoint 11235573992 + 31381059609 z. -/
def route388 : Chain :=
  ⟨⟨885747642130, 2473901162496⟩, 38, [], 38⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 885747642130 2473901162496 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 93897 (mod 262144): B = 886125129490 (mod 2473901162496), clock 38, endpoint 3746787455 + 10460353203 z. -/
def route389 : Chain :=
  ⟨⟨886125129490, 2473901162496⟩, 38, [], 38⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886125129490 2473901162496 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 94017 (mod 262144): B = 887257591570 (mod 2473901162496), clock 38, endpoint 3751575824 + 10460353203 z. -/
def route390 : Chain :=
  ⟨⟨887257591570, 2473901162496⟩, 38, [], 38⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887257591570 2473901162496 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 94242 (mod 262144): B = 889380957970 (mod 2473901162496), clock 38, endpoint 3760554017 + 10460353203 z. -/
def route391 : Chain :=
  ⟨⟨889380957970, 2473901162496⟩, 38, [], 38⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889380957970 2473901162496 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 94424 (mod 262144): B = 891098525458 (mod 2473901162496), clock 38, endpoint 3767816378 + 10460353203 z. -/
def route392 : Chain :=
  ⟨⟨891098525458, 2473901162496⟩, 38, [], 38⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891098525458 2473901162496 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 94559 (mod 262144): B = 892372545298 (mod 2473901162496), clock 38, endpoint 1257734432 + 3486784401 z. -/
def route393 : Chain :=
  ⟨⟨892372545298, 2473901162496⟩, 38, [], 38⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892372545298 2473901162496 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 94590 (mod 262144): B = 892665098002 (mod 2473901162496), clock 38, endpoint 11323320866 + 31381059609 z. -/
def route394 : Chain :=
  ⟨⟨892665098002, 2473901162496⟩, 38, [], 38⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892665098002 2473901162496 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 94615 (mod 262144): B = 892901027602 (mod 2473901162496), clock 38, endpoint 3775437866 + 10460353203 z. -/
def route395 : Chain :=
  ⟨⟨892901027602, 2473901162496⟩, 38, [], 38⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892901027602 2473901162496 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 95058 (mod 262144): B = 897081700114 (mod 2473901162496), clock 38, endpoint 1264371644 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨897081700114, 2473901162496⟩, 38, [], 38⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897081700114 2473901162496 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 95090 (mod 262144): B = 897383690002 (mod 2473901162496), clock 38, endpoint 3794391830 + 10460353203 z. -/
def route397 : Chain :=
  ⟨⟨897383690002, 2473901162496⟩, 38, [], 38⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897383690002 2473901162496 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 96454 (mod 262144): B = 910256008978 (mod 2473901162496), clock 38, endpoint 11546458895 + 31381059609 z. -/
def route398 : Chain :=
  ⟨⟨910256008978, 2473901162496⟩, 38, [], 38⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910256008978 2473901162496 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 96461 (mod 262144): B = 910322069266 (mod 2473901162496), clock 38, endpoint 427677662 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨910322069266, 2473901162496⟩, 38, [], 38⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910322069266 2473901162496 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 96545 (mod 262144): B = 911114792722 (mod 2473901162496), clock 38, endpoint 3852450812 + 10460353203 z. -/
def route400 : Chain :=
  ⟨⟨911114792722, 2473901162496⟩, 38, [], 38⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 911114792722 2473901162496 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 96695 (mod 262144): B = 912530370322 (mod 2473901162496), clock 38, endpoint 1286145425 + 3486784401 z. -/
def route401 : Chain :=
  ⟨⟨912530370322, 2473901162496⟩, 38, [], 38⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912530370322 2473901162496 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 96708 (mod 262144): B = 912653053714 (mod 2473901162496), clock 38, endpoint 11576865041 + 31381059609 z. -/
def route402 : Chain :=
  ⟨⟨912653053714, 2473901162496⟩, 38, [], 38⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912653053714 2473901162496 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 96841 (mod 262144): B = 913908199186 (mod 2473901162496), clock 38, endpoint 3864262124 + 10460353203 z. -/
def route403 : Chain :=
  ⟨⟨913908199186, 2473901162496⟩, 38, [], 38⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913908199186 2473901162496 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 96991 (mod 262144): B = 915323776786 (mod 2473901162496), clock 38, endpoint 1290082529 + 3486784401 z. -/
def route404 : Chain :=
  ⟨⟨915323776786, 2473901162496⟩, 38, [], 38⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915323776786 2473901162496 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 97023 (mod 262144): B = 915625766674 (mod 2473901162496), clock 38, endpoint 3871524485 + 10460353203 z. -/
def route405 : Chain :=
  ⟨⟨915625766674, 2473901162496⟩, 38, [], 38⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915625766674 2473901162496 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 97213 (mod 262144): B = 917418831634 (mod 2473901162496), clock 38, endpoint 1293035357 + 3486784401 z. -/
def route406 : Chain :=
  ⟨⟨917418831634, 2473901162496⟩, 38, [], 38⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917418831634 2473901162496 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 97245 (mod 262144): B = 917720821522 (mod 2473901162496), clock 38, endpoint 3880382969 + 10460353203 z. -/
def route407 : Chain :=
  ⟨⟨917720821522, 2473901162496⟩, 38, [], 38⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917720821522 2473901162496 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 97759 (mod 262144): B = 922571534098 (mod 2473901162496), clock 38, endpoint 1300297718 + 3486784401 z. -/
def route408 : Chain :=
  ⟨⟨922571534098, 2473901162496⟩, 38, [], 38⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922571534098 2473901162496 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 97870 (mod 262144): B = 923619061522 (mod 2473901162496), clock 38, endpoint 1301774132 + 3486784401 z. -/
def route409 : Chain :=
  ⟨⟨923619061522, 2473901162496⟩, 38, [], 38⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 923619061522 2473901162496 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 98128 (mod 262144): B = 926053854994 (mod 2473901162496), clock 38, endpoint 11746852166 + 31381059609 z. -/
def route410 : Chain :=
  ⟨⟨926053854994, 2473901162496⟩, 38, [], 38⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926053854994 2473901162496 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 98287 (mod 262144): B = 927554367250 (mod 2473901162496), clock 38, endpoint 1307320661 + 3486784401 z. -/
def route411 : Chain :=
  ⟨⟨927554367250, 2473901162496⟩, 38, [], 38⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927554367250 2473901162496 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 98350 (mod 262144): B = 928148909842 (mod 2473901162496), clock 38, endpoint 11773427618 + 31381059609 z. -/
def route412 : Chain :=
  ⟨⟨928148909842, 2473901162496⟩, 38, [], 38⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928148909842 2473901162496 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 98404 (mod 262144): B = 928658517778 (mod 2473901162496), clock 38, endpoint 3926630639 + 10460353203 z. -/
def route413 : Chain :=
  ⟨⟨928658517778, 2473901162496⟩, 38, [], 38⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928658517778 2473901162496 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 98850 (mod 262144): B = 932867501842 (mod 2473901162496), clock 38, endpoint 1314809138 + 3486784401 z. -/
def route414 : Chain :=
  ⟨⟨932867501842, 2473901162496⟩, 38, [], 38⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932867501842 2473901162496 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 98948 (mod 262144): B = 933792345874 (mod 2473901162496), clock 38, endpoint 11845013744 + 31381059609 z. -/
def route415 : Chain :=
  ⟨⟨933792345874, 2473901162496⟩, 38, [], 38⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933792345874 2473901162496 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 100297 (mod 262144): B = 946523107090 (mod 2473901162496), clock 38, endpoint 36019504541 + 94143178827 z. -/
def route416 : Chain :=
  ⟨⟨946523107090, 2473901162496⟩, 38, [], 38⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946523107090 2473901162496 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 100335 (mod 262144): B = 946881720082 (mod 2473901162496), clock 38, endpoint 4003683491 + 10460353203 z. -/
def route417 : Chain :=
  ⟨⟨946881720082, 2473901162496⟩, 38, [], 38⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 946881720082 2473901162496 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 100670 (mod 262144): B = 950043176722 (mod 2473901162496), clock 38, endpoint 4017051020 + 10460353203 z. -/
def route418 : Chain :=
  ⟨⟨950043176722, 2473901162496⟩, 38, [], 38⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950043176722 2473901162496 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 100818 (mod 262144): B = 951439879954 (mod 2473901162496), clock 38, endpoint 4022956676 + 10460353203 z. -/
def route419 : Chain :=
  ⟨⟨951439879954, 2473901162496⟩, 38, [], 38⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 951439879954 2473901162496 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 100880 (mod 262144): B = 952024985362 (mod 2473901162496), clock 38, endpoint 12076292000 + 31381059609 z. -/
def route420 : Chain :=
  ⟨⟨952024985362, 2473901162496⟩, 38, [], 38⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952024985362 2473901162496 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 101074 (mod 262144): B = 953855799058 (mod 2473901162496), clock 38, endpoint 4033171865 + 10460353203 z. -/
def route421 : Chain :=
  ⟨⟨953855799058, 2473901162496⟩, 38, [], 38⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953855799058 2473901162496 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 101449 (mod 262144): B = 957394743058 (mod 2473901162496), clock 38, endpoint 1349378507 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨957394743058, 2473901162496⟩, 38, [], 38⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957394743058 2473901162496 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 101967 (mod 262144): B = 962283204370 (mod 2473901162496), clock 38, endpoint 1356268439 + 3486784401 z. -/
def route423 : Chain :=
  ⟨⟨962283204370, 2473901162496⟩, 38, [], 38⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962283204370 2473901162496 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 102020 (mod 262144): B = 962783375122 (mod 2473901162496), clock 38, endpoint 12212760536 + 31381059609 z. -/
def route424 : Chain :=
  ⟨⟨962783375122, 2473901162496⟩, 38, [], 38⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962783375122 2473901162496 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 102411 (mod 262144): B = 966473314066 (mod 2473901162496), clock 38, endpoint 1362174095 + 3486784401 z. -/
def route425 : Chain :=
  ⟨⟨966473314066, 2473901162496⟩, 38, [], 38⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966473314066 2473901162496 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 102417 (mod 262144): B = 966529937170 (mod 2473901162496), clock 38, endpoint 454084634 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨966529937170, 2473901162496⟩, 38, [], 38⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966529937170 2473901162496 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 102660 (mod 262144): B = 968823172882 (mod 2473901162496), clock 38, endpoint 12289374452 + 31381059609 z. -/
def route427 : Chain :=
  ⟨⟨968823172882, 2473901162496⟩, 38, [], 38⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968823172882 2473901162496 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 102735 (mod 262144): B = 969530961682 (mod 2473901162496), clock 38, endpoint 1366483628 + 3486784401 z. -/
def route428 : Chain :=
  ⟨⟨969530961682, 2473901162496⟩, 38, [], 38⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 969530961682 2473901162496 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 103155 (mod 262144): B = 973494578962 (mod 2473901162496), clock 38, endpoint 4116210176 + 10460353203 z. -/
def route429 : Chain :=
  ⟨⟨973494578962, 2473901162496⟩, 38, [], 38⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973494578962 2473901162496 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 103474 (mod 262144): B = 976505040658 (mod 2473901162496), clock 38, endpoint 12386817776 + 31381059609 z. -/
def route430 : Chain :=
  ⟨⟨976505040658, 2473901162496⟩, 38, [], 38⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976505040658 2473901162496 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 103527 (mod 262144): B = 977005211410 (mod 2473901162496), clock 38, endpoint 459006014 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨977005211410, 2473901162496⟩, 38, [], 38⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 977005211410 2473901162496 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 104043 (mod 262144): B = 981874798354 (mod 2473901162496), clock 38, endpoint 4151644112 + 10460353203 z. -/
def route432 : Chain :=
  ⟨⟨981874798354, 2473901162496⟩, 38, [], 38⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981874798354 2473901162496 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 104048 (mod 262144): B = 981921984274 (mod 2473901162496), clock 38, endpoint 1383947876 + 3486784401 z. -/
def route433 : Chain :=
  ⟨⟨981921984274, 2473901162496⟩, 38, [], 38⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 981921984274 2473901162496 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 105010 (mod 262144): B = 991000555282 (mod 2473901162496), clock 38, endpoint 1396743464 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨991000555282, 2473901162496⟩, 38, [], 38⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991000555282 2473901162496 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 105088 (mod 262144): B = 991736655634 (mod 2473901162496), clock 38, endpoint 4193342831 + 10460353203 z. -/
def route435 : Chain :=
  ⟨⟨991736655634, 2473901162496⟩, 38, [], 38⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991736655634 2473901162496 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 105565 (mod 262144): B = 996238192402 (mod 2473901162496), clock 38, endpoint 1404125534 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨996238192402, 2473901162496⟩, 38, [], 38⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996238192402 2473901162496 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 105575 (mod 262144): B = 996332564242 (mod 2473901162496), clock 38, endpoint 1404258545 + 3486784401 z. -/
def route437 : Chain :=
  ⟨⟨996332564242, 2473901162496⟩, 38, [], 38⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996332564242 2473901162496 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 105643 (mod 262144): B = 996974292754 (mod 2473901162496), clock 38, endpoint 4215489041 + 10460353203 z. -/
def route438 : Chain :=
  ⟨⟨996974292754, 2473901162496⟩, 38, [], 38⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 996974292754 2473901162496 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 105723 (mod 262144): B = 997729267474 (mod 2473901162496), clock 38, endpoint 4218681287 + 10460353203 z. -/
def route439 : Chain :=
  ⟨⟨997729267474, 2473901162496⟩, 38, [], 38⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997729267474 2473901162496 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 105968 (mod 262144): B = 1000041377554 (mod 2473901162496), clock 38, endpoint 12685372625 + 31381059609 z. -/
def route440 : Chain :=
  ⟨⟨1000041377554, 2473901162496⟩, 38, [], 38⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000041377554 2473901162496 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 106292 (mod 262144): B = 1003099025170 (mod 2473901162496), clock 38, endpoint 12724158419 + 31381059609 z. -/
def route441 : Chain :=
  ⟨⟨1003099025170, 2473901162496⟩, 38, [], 38⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1003099025170 2473901162496 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 107678 (mod 262144): B = 1016178962194 (mod 2473901162496), clock 38, endpoint 12890075429 + 31381059609 z. -/
def route442 : Chain :=
  ⟨⟨1016178962194, 2473901162496⟩, 38, [], 38⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016178962194 2473901162496 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 107895 (mod 262144): B = 1018226831122 (mod 2473901162496), clock 38, endpoint 12916052336 + 31381059609 z. -/
def route443 : Chain :=
  ⟨⟨1018226831122, 2473901162496⟩, 38, [], 38⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1018226831122 2473901162496 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 107986 (mod 262144): B = 1019085614866 (mod 2473901162496), clock 38, endpoint 4308981959 + 10460353203 z. -/
def route444 : Chain :=
  ⟨⟨1019085614866, 2473901162496⟩, 38, [], 38⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019085614866 2473901162496 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 108450 (mod 262144): B = 1023464468242 (mod 2473901162496), clock 38, endpoint 12982490966 + 31381059609 z. -/
def route445 : Chain :=
  ⟨⟨1023464468242, 2473901162496⟩, 38, [], 38⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023464468242 2473901162496 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 108591 (mod 262144): B = 1024795111186 (mod 2473901162496), clock 38, endpoint 1444374443 + 3486784401 z. -/
def route446 : Chain :=
  ⟨⟨1024795111186, 2473901162496⟩, 38, [], 38⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1024795111186 2473901162496 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 109312 (mod 262144): B = 1031599320850 (mod 2473901162496), clock 38, endpoint 13085680331 + 31381059609 z. -/
def route447 : Chain :=
  ⟨⟨1031599320850, 2473901162496⟩, 38, [], 38⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031599320850 2473901162496 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 109719 (mod 262144): B = 1035440254738 (mod 2473901162496), clock 38, endpoint 13134401993 + 31381059609 z. -/
def route448 : Chain :=
  ⟨⟨1035440254738, 2473901162496⟩, 38, [], 38⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1035440254738 2473901162496 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 109981 (mod 262144): B = 1037912796946 (mod 2473901162496), clock 38, endpoint 4388588606 + 10460353203 z. -/
def route449 : Chain :=
  ⟨⟨1037912796946, 2473901162496⟩, 38, [], 38⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037912796946 2473901162496 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 110166 (mod 262144): B = 1039658675986 (mod 2473901162496), clock 38, endpoint 13187912024 + 31381059609 z. -/
def route450 : Chain :=
  ⟨⟨1039658675986, 2473901162496⟩, 38, [], 38⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1039658675986 2473901162496 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 110369 (mod 262144): B = 1041574424338 (mod 2473901162496), clock 38, endpoint 39636639002 + 94143178827 z. -/
def route451 : Chain :=
  ⟨⟨1041574424338, 2473901162496⟩, 38, [], 38⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041574424338 2473901162496 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 110611 (mod 262144): B = 1043858222866 (mod 2473901162496), clock 38, endpoint 13241182637 + 31381059609 z. -/
def route452 : Chain :=
  ⟨⟨1043858222866, 2473901162496⟩, 38, [], 38⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043858222866 2473901162496 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 110846 (mod 262144): B = 1046075961106 (mod 2473901162496), clock 38, endpoint 1474368257 + 3486784401 z. -/
def route453 : Chain :=
  ⟨⟨1046075961106, 2473901162496⟩, 38, [], 38⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046075961106 2473901162496 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 110921 (mod 262144): B = 1046783749906 (mod 2473901162496), clock 38, endpoint 4426097501 + 10460353203 z. -/
def route454 : Chain :=
  ⟨⟨1046783749906, 2473901162496⟩, 38, [], 38⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046783749906 2473901162496 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 110955 (mod 262144): B = 1047104614162 (mod 2473901162496), clock 38, endpoint 4427454206 + 10460353203 z. -/
def route455 : Chain :=
  ⟨⟨1047104614162, 2473901162496⟩, 38, [], 38⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047104614162 2473901162496 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 111031 (mod 262144): B = 1047821840146 (mod 2473901162496), clock 38, endpoint 1476828947 + 3486784401 z. -/
def route456 : Chain :=
  ⟨⟨1047821840146, 2473901162496⟩, 38, [], 38⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047821840146 2473901162496 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 111309 (mod 262144): B = 1050445377298 (mod 2473901162496), clock 38, endpoint 1480526633 + 3486784401 z. -/
def route457 : Chain :=
  ⟨⟨1050445377298, 2473901162496⟩, 38, [], 38⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050445377298 2473901162496 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 111879 (mod 262144): B = 1055824572178 (mod 2473901162496), clock 38, endpoint 496036073 + 1162261467 z. -/
def route458 : Chain :=
  ⟨⟨1055824572178, 2473901162496⟩, 38, [], 38⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055824572178 2473901162496 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 112000 (mod 262144): B = 1056966471442 (mod 2473901162496), clock 38, endpoint 4469152925 + 10460353203 z. -/
def route459 : Chain :=
  ⟨⟨1056966471442, 2473901162496⟩, 38, [], 38⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056966471442 2473901162496 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 112370 (mod 262144): B = 1060458229522 (mod 2473901162496), clock 38, endpoint 4483917065 + 10460353203 z. -/
def route460 : Chain :=
  ⟨⟨1060458229522, 2473901162496⟩, 38, [], 38⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060458229522 2473901162496 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 112481 (mod 262144): B = 1061505756946 (mod 2473901162496), clock 38, endpoint 4488346307 + 10460353203 z. -/
def route461 : Chain :=
  ⟨⟨1061505756946, 2473901162496⟩, 38, [], 38⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061505756946 2473901162496 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 112626 (mod 262144): B = 1062874148626 (mod 2473901162496), clock 38, endpoint 4494132254 + 10460353203 z. -/
def route462 : Chain :=
  ⟨⟨1062874148626, 2473901162496⟩, 38, [], 38⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062874148626 2473901162496 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 112766 (mod 262144): B = 1064195354386 (mod 2473901162496), clock 38, endpoint 13499156054 + 31381059609 z. -/
def route463 : Chain :=
  ⟨⟨1064195354386, 2473901162496⟩, 38, [], 38⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064195354386 2473901162496 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 113028 (mod 262144): B = 1066667896594 (mod 2473901162496), clock 38, endpoint 121774678877 + 282429536481 z. -/
def route464 : Chain :=
  ⟨⟨1066667896594, 2473901162496⟩, 38, [], 38⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066667896594 2473901162496 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 113412 (mod 262144): B = 1070291775250 (mod 2473901162496), clock 38, endpoint 4525496075 + 10460353203 z. -/
def route465 : Chain :=
  ⟨⟨1070291775250, 2473901162496⟩, 38, [], 38⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1070291775250 2473901162496 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 113778 (mod 262144): B = 1073745784594 (mod 2473901162496), clock 38, endpoint 1513366868 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨1073745784594, 2473901162496⟩, 38, [], 38⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073745784594 2473901162496 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 113858 (mod 262144): B = 1074500759314 (mod 2473901162496), clock 38, endpoint 504810317 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨1074500759314, 2473901162496⟩, 38, [], 38⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074500759314 2473901162496 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 113954 (mod 262144): B = 1075406728978 (mod 2473901162496), clock 38, endpoint 1515707849 + 3486784401 z. -/
def route468 : Chain :=
  ⟨⟨1075406728978, 2473901162496⟩, 38, [], 38⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075406728978 2473901162496 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 113969 (mod 262144): B = 1075548286738 (mod 2473901162496), clock 38, endpoint 505302455 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨1075548286738, 2473901162496⟩, 38, [], 38⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075548286738 2473901162496 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 114414 (mod 262144): B = 1079747833618 (mod 2473901162496), clock 38, endpoint 4565478962 + 10460353203 z. -/
def route470 : Chain :=
  ⟨⟨1079747833618, 2473901162496⟩, 38, [], 38⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079747833618 2473901162496 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 114451 (mod 262144): B = 1080097009426 (mod 2473901162496), clock 38, endpoint 4566955376 + 10460353203 z. -/
def route471 : Chain :=
  ⟨⟨1080097009426, 2473901162496⟩, 38, [], 38⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080097009426 2473901162496 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 114578 (mod 262144): B = 1081295531794 (mod 2473901162496), clock 38, endpoint 4572023069 + 10460353203 z. -/
def route472 : Chain :=
  ⟨⟨1081295531794, 2473901162496⟩, 38, [], 38⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081295531794 2473901162496 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 114670 (mod 262144): B = 1082163752722 (mod 2473901162496), clock 38, endpoint 4575694151 + 10460353203 z. -/
def route473 : Chain :=
  ⟨⟨1082163752722, 2473901162496⟩, 38, [], 38⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082163752722 2473901162496 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 114857 (mod 262144): B = 1083928506130 (mod 2473901162496), clock 38, endpoint 509239559 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨1083928506130, 2473901162496⟩, 38, [], 38⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083928506130 2473901162496 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 114953 (mod 262144): B = 1084834475794 (mod 2473901162496), clock 38, endpoint 1528995575 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨1084834475794, 2473901162496⟩, 38, [], 38⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084834475794 2473901162496 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 115604 (mod 262144): B = 1090978082578 (mod 2473901162496), clock 38, endpoint 4612963628 + 10460353203 z. -/
def route476 : Chain :=
  ⟨⟨1090978082578, 2473901162496⟩, 38, [], 38⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090978082578 2473901162496 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 115776 (mod 262144): B = 1092601278226 (mod 2473901162496), clock 38, endpoint 1539942320 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨1092601278226, 2473901162496⟩, 38, [], 38⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092601278226 2473901162496 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 115785 (mod 262144): B = 1092686212882 (mod 2473901162496), clock 38, endpoint 1540062029 + 3486784401 z. -/
def route478 : Chain :=
  ⟨⟨1092686212882, 2473901162496⟩, 38, [], 38⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092686212882 2473901162496 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 116478 (mod 262144): B = 1099226181394 (mod 2473901162496), clock 38, endpoint 13943516762 + 31381059609 z. -/
def route479 : Chain :=
  ⟨⟨1099226181394, 2473901162496⟩, 38, [], 38⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099226181394 2473901162496 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 116612 (mod 262144): B = 1100490764050 (mod 2473901162496), clock 38, endpoint 41878673399 + 94143178827 z. -/
def route480 : Chain :=
  ⟨⟨1100490764050, 2473901162496⟩, 38, [], 38⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100490764050 2473901162496 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 117070 (mod 262144): B = 1104812994322 (mod 2473901162496), clock 38, endpoint 14014384634 + 31381059609 z. -/
def route481 : Chain :=
  ⟨⟨1104812994322, 2473901162496⟩, 38, [], 38⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104812994322 2473901162496 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 117089 (mod 262144): B = 1104992300818 (mod 2473901162496), clock 38, endpoint 1557406568 + 3486784401 z. -/
def route482 : Chain :=
  ⟨⟨1104992300818, 2473901162496⟩, 38, [], 38⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104992300818 2473901162496 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 117163 (mod 262144): B = 1105690652434 (mod 2473901162496), clock 38, endpoint 1558390844 + 3486784401 z. -/
def route483 : Chain :=
  ⟨⟨1105690652434, 2473901162496⟩, 38, [], 38⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105690652434 2473901162496 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 117422 (mod 262144): B = 1108134883090 (mod 2473901162496), clock 38, endpoint 1561835810 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨1108134883090, 2473901162496⟩, 38, [], 38⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108134883090 2473901162496 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 117533 (mod 262144): B = 1109182410514 (mod 2473901162496), clock 38, endpoint 1563312224 + 3486784401 z. -/
def route485 : Chain :=
  ⟨⟨1109182410514, 2473901162496⟩, 38, [], 38⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109182410514 2473901162496 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 117956 (mod 262144): B = 1113174339346 (mod 2473901162496), clock 38, endpoint 14120447021 + 31381059609 z. -/
def route486 : Chain :=
  ⟨⟨1113174339346, 2473901162496⟩, 38, [], 38⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113174339346 2473901162496 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 118194 (mod 262144): B = 1115420389138 (mod 2473901162496), clock 38, endpoint 4716312608 + 10460353203 z. -/
def route487 : Chain :=
  ⟨⟨1115420389138, 2473901162496⟩, 38, [], 38⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1115420389138 2473901162496 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 118495 (mod 262144): B = 1118260981522 (mod 2473901162496), clock 38, endpoint 1576107812 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨1118260981522, 2473901162496⟩, 38, [], 38⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118260981522 2473901162496 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 118784 (mod 262144): B = 1120988327698 (mod 2473901162496), clock 38, endpoint 14219566274 + 31381059609 z. -/
def route489 : Chain :=
  ⟨⟨1120988327698, 2473901162496⟩, 38, [], 38⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120988327698 2473901162496 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 118798 (mod 262144): B = 1121120448274 (mod 2473901162496), clock 38, endpoint 4740414068 + 10460353203 z. -/
def route490 : Chain :=
  ⟨⟨1121120448274, 2473901162496⟩, 38, [], 38⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121120448274 2473901162496 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 118896 (mod 262144): B = 1122045292306 (mod 2473901162496), clock 38, endpoint 14232973709 + 31381059609 z. -/
def route491 : Chain :=
  ⟨⟨1122045292306, 2473901162496⟩, 38, [], 38⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122045292306 2473901162496 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 118916 (mod 262144): B = 1122234035986 (mod 2473901162496), clock 38, endpoint 42706103681 + 94143178827 z. -/
def route492 : Chain :=
  ⟨⟨1122234035986, 2473901162496⟩, 38, [], 38⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122234035986 2473901162496 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 118930 (mod 262144): B = 1122366156562 (mod 2473901162496), clock 38, endpoint 1581893759 + 3486784401 z. -/
def route493 : Chain :=
  ⟨⟨1122366156562, 2473901162496⟩, 38, [], 38⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122366156562 2473901162496 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 118984 (mod 262144): B = 1122875764498 (mod 2473901162496), clock 38, endpoint 4747836041 + 10460353203 z. -/
def route494 : Chain :=
  ⟨⟨1122875764498, 2473901162496⟩, 38, [], 38⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122875764498 2473901162496 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 119096 (mod 262144): B = 1123932729106 (mod 2473901162496), clock 38, endpoint 1584101729 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨1123932729106, 2473901162496⟩, 38, [], 38⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123932729106 2473901162496 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 119248 (mod 262144): B = 1125367181074 (mod 2473901162496), clock 38, endpoint 42825334088 + 94143178827 z. -/
def route496 : Chain :=
  ⟨⟨1125367181074, 2473901162496⟩, 38, [], 38⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125367181074 2473901162496 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 119284 (mod 262144): B = 1125706919698 (mod 2473901162496), clock 38, endpoint 42838262684 + 94143178827 z. -/
def route497 : Chain :=
  ⟨⟨1125706919698, 2473901162496⟩, 38, [], 38⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125706919698 2473901162496 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 119343 (mod 262144): B = 1126263713554 (mod 2473901162496), clock 38, endpoint 529129028 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨1126263713554, 2473901162496⟩, 38, [], 38⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126263713554 2473901162496 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 119355 (mod 262144): B = 1126376959762 (mod 2473901162496), clock 38, endpoint 1587546695 + 3486784401 z. -/
def route499 : Chain :=
  ⟨⟨1126376959762, 2473901162496⟩, 38, [], 38⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1126376959762 2473901162496 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 119538 (mod 262144): B = 1128103964434 (mod 2473901162496), clock 38, endpoint 4769942348 + 10460353203 z. -/
def route500 : Chain :=
  ⟨⟨1128103964434, 2473901162496⟩, 38, [], 38⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128103964434 2473901162496 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 119762 (mod 262144): B = 1130217893650 (mod 2473901162496), clock 38, endpoint 1592960213 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨1130217893650, 2473901162496⟩, 38, [], 38⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130217893650 2473901162496 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 119794 (mod 262144): B = 1130519883538 (mod 2473901162496), clock 38, endpoint 4780157537 + 10460353203 z. -/
def route502 : Chain :=
  ⟨⟨1130519883538, 2473901162496⟩, 38, [], 38⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130519883538 2473901162496 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 120553 (mod 262144): B = 1137682706194 (mod 2473901162496), clock 38, endpoint 4810443977 + 10460353203 z. -/
def route503 : Chain :=
  ⟨⟨1137682706194, 2473901162496⟩, 38, [], 38⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137682706194 2473901162496 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 121121 (mod 262144): B = 1143043026706 (mod 2473901162496), clock 38, endpoint 14499326774 + 31381059609 z. -/
def route504 : Chain :=
  ⟨⟨1143043026706, 2473901162496⟩, 38, [], 38⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143043026706 2473901162496 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 121139 (mod 262144): B = 1143212896018 (mod 2473901162496), clock 38, endpoint 4833827180 + 10460353203 z. -/
def route505 : Chain :=
  ⟨⟨1143212896018, 2473901162496⟩, 38, [], 38⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143212896018 2473901162496 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 121165 (mod 262144): B = 1143458262802 (mod 2473901162496), clock 38, endpoint 537207185 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨1143458262802, 2473901162496⟩, 38, [], 38⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1143458262802 2473901162496 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 121322 (mod 262144): B = 1144939900690 (mod 2473901162496), clock 38, endpoint 537903272 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨1144939900690, 2473901162496⟩, 38, [], 38⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144939900690 2473901162496 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 121422 (mod 262144): B = 1145883619090 (mod 2473901162496), clock 38, endpoint 4845119753 + 10460353203 z. -/
def route508 : Chain :=
  ⟨⟨1145883619090, 2473901162496⟩, 38, [], 38⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145883619090 2473901162496 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 121433 (mod 262144): B = 1145987428114 (mod 2473901162496), clock 38, endpoint 538395410 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨1145987428114, 2473901162496⟩, 38, [], 38⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145987428114 2473901162496 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 121582 (mod 262144): B = 1147393568530 (mod 2473901162496), clock 38, endpoint 4851504245 + 10460353203 z. -/
def route510 : Chain :=
  ⟨⟨1147393568530, 2473901162496⟩, 38, [], 38⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147393568530 2473901162496 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 121838 (mod 262144): B = 1149809487634 (mod 2473901162496), clock 38, endpoint 4861719434 + 10460353203 z. -/
def route511 : Chain :=
  ⟨⟨1149809487634, 2473901162496⟩, 38, [], 38⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149809487634 2473901162496 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 121856 (mod 262144): B = 1149979356946 (mod 2473901162496), clock 38, endpoint 14587313066 + 31381059609 z. -/
def route512 : Chain :=
  ⟨⟨1149979356946, 2473901162496⟩, 38, [], 38⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149979356946 2473901162496 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 121904 (mod 262144): B = 1150432341778 (mod 2473901162496), clock 38, endpoint 14593059110 + 31381059609 z. -/
def route513 : Chain :=
  ⟨⟨1150432341778, 2473901162496⟩, 38, [], 38⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1150432341778 2473901162496 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 122137 (mod 262144): B = 1152631205650 (mod 2473901162496), clock 38, endpoint 541516718 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨1152631205650, 2473901162496⟩, 38, [], 38⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152631205650 2473901162496 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 122731 (mod 262144): B = 1158236892946 (mod 2473901162496), clock 38, endpoint 1632450962 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨1158236892946, 2473901162496⟩, 38, [], 38⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158236892946 2473901162496 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 123438 (mod 262144): B = 1164908982034 (mod 2473901162496), clock 38, endpoint 4925564363 + 10460353203 z. -/
def route516 : Chain :=
  ⟨⟨1164908982034, 2473901162496⟩, 38, [], 38⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164908982034 2473901162496 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 123471 (mod 262144): B = 1165220409106 (mod 2473901162496), clock 38, endpoint 1642293722 + 3486784401 z. -/
def route517 : Chain :=
  ⟨⟨1165220409106, 2473901162496⟩, 38, [], 38⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165220409106 2473901162496 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 123478 (mod 262144): B = 1165286469394 (mod 2473901162496), clock 38, endpoint 4927160486 + 10460353203 z. -/
def route518 : Chain :=
  ⟨⟨1165286469394, 2473901162496⟩, 38, [], 38⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165286469394 2473901162496 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 123481 (mod 262144): B = 1165314780946 (mod 2473901162496), clock 38, endpoint 1642426733 + 3486784401 z. -/
def route519 : Chain :=
  ⟨⟨1165314780946, 2473901162496⟩, 38, [], 38⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165314780946 2473901162496 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 123922 (mod 262144): B = 1169476579090 (mod 2473901162496), clock 38, endpoint 4944877454 + 10460353203 z. -/
def route520 : Chain :=
  ⟨⟨1169476579090, 2473901162496⟩, 38, [], 38⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169476579090 2473901162496 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 124239 (mod 262144): B = 1172468166418 (mod 2473901162496), clock 38, endpoint 1652508911 + 3486784401 z. -/
def route521 : Chain :=
  ⟨⟨1172468166418, 2473901162496⟩, 38, [], 38⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172468166418 2473901162496 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 124270 (mod 262144): B = 1172760719122 (mod 2473901162496), clock 38, endpoint 14876291177 + 31381059609 z. -/
def route522 : Chain :=
  ⟨⟨1172760719122, 2473901162496⟩, 38, [], 38⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172760719122 2473901162496 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 124738 (mod 262144): B = 1177177321234 (mod 2473901162496), clock 38, endpoint 1659146123 + 3486784401 z. -/
def route523 : Chain :=
  ⟨⟨1177177321234, 2473901162496⟩, 38, [], 38⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177177321234 2473901162496 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 125586 (mod 262144): B = 1185180053266 (mod 2473901162496), clock 38, endpoint 556808465 + 1162261467 z. -/
def route524 : Chain :=
  ⟨⟨1185180053266, 2473901162496⟩, 38, [], 38⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185180053266 2473901162496 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 125965 (mod 262144): B = 1188756746002 (mod 2473901162496), clock 38, endpoint 558488828 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨1188756746002, 2473901162496⟩, 38, [], 38⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188756746002 2473901162496 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 125966 (mod 262144): B = 1188766183186 (mod 2473901162496), clock 38, endpoint 5026439351 + 10460353203 z. -/
def route526 : Chain :=
  ⟨⟨1188766183186, 2473901162496⟩, 38, [], 38⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188766183186 2473901162496 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 126370 (mod 262144): B = 1192578805522 (mod 2473901162496), clock 38, endpoint 5042560196 + 10460353203 z. -/
def route527 : Chain :=
  ⟨⟨1192578805522, 2473901162496⟩, 38, [], 38⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192578805522 2473901162496 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 126671 (mod 262144): B = 1195419397906 (mod 2473901162496), clock 38, endpoint 1684857008 + 3486784401 z. -/
def route528 : Chain :=
  ⟨⟨1195419397906, 2473901162496⟩, 38, [], 38⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195419397906 2473901162496 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 126689 (mod 262144): B = 1195589267218 (mod 2473901162496), clock 38, endpoint 15165867836 + 31381059609 z. -/
def route529 : Chain :=
  ⟨⟨1195589267218, 2473901162496⟩, 38, [], 38⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195589267218 2473901162496 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 127217 (mod 262144): B = 1200572100370 (mod 2473901162496), clock 38, endpoint 1692119369 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨1200572100370, 2473901162496⟩, 38, [], 38⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200572100370 2473901162496 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 127448 (mod 262144): B = 1202752089874 (mod 2473901162496), clock 38, endpoint 1695191906 + 3486784401 z. -/
def route531 : Chain :=
  ⟨⟨1202752089874, 2473901162496⟩, 38, [], 38⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202752089874 2473901162496 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 127899 (mod 262144): B = 1207008259858 (mod 2473901162496), clock 38, endpoint 5103572006 + 10460353203 z. -/
def route532 : Chain :=
  ⟨⟨1207008259858, 2473901162496⟩, 38, [], 38⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207008259858 2473901162496 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 128275 (mod 262144): B = 1210556641042 (mod 2473901162496), clock 38, endpoint 46067180078 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨1210556641042, 2473901162496⟩, 38, [], 38⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210556641042 2473901162496 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 128400 (mod 262144): B = 1211736289042 (mod 2473901162496), clock 38, endpoint 15370690349 + 31381059609 z. -/
def route534 : Chain :=
  ⟨⟨1211736289042, 2473901162496⟩, 38, [], 38⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211736289042 2473901162496 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 128530 (mod 262144): B = 1212963122962 (mod 2473901162496), clock 38, endpoint 1709583617 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨1212963122962, 2473901162496⟩, 38, [], 38⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212963122962 2473901162496 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 128553 (mod 262144): B = 1213180178194 (mod 2473901162496), clock 38, endpoint 5129668622 + 10460353203 z. -/
def route536 : Chain :=
  ⟨⟨1213180178194, 2473901162496⟩, 38, [], 38⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1213180178194 2473901162496 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 128747 (mod 262144): B = 1215010991890 (mod 2473901162496), clock 38, endpoint 5137409819 + 10460353203 z. -/
def route537 : Chain :=
  ⟨⟨1215010991890, 2473901162496⟩, 38, [], 38⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1215010991890 2473901162496 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 128827 (mod 262144): B = 1215765966610 (mod 2473901162496), clock 38, endpoint 5140602065 + 10460353203 z. -/
def route538 : Chain :=
  ⟨⟨1215765966610, 2473901162496⟩, 38, [], 38⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1215765966610 2473901162496 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 128978 (mod 262144): B = 1217190981394 (mod 2473901162496), clock 38, endpoint 46319646872 + 94143178827 z. -/
def route539 : Chain :=
  ⟨⟨1217190981394, 2473901162496⟩, 38, [], 38⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217190981394 2473901162496 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 128985 (mod 262144): B = 1217257041682 (mod 2473901162496), clock 38, endpoint 1715635586 + 3486784401 z. -/
def route540 : Chain :=
  ⟨⟨1217257041682, 2473901162496⟩, 38, [], 38⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217257041682 2473901162496 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 129119 (mod 262144): B = 1218521624338 (mod 2473901162496), clock 38, endpoint 572472641 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨1218521624338, 2473901162496⟩, 38, [], 38⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218521624338 2473901162496 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 129502 (mod 262144): B = 1222136065810 (mod 2473901162496), clock 38, endpoint 46507829798 + 94143178827 z. -/
def route542 : Chain :=
  ⟨⟨1222136065810, 2473901162496⟩, 38, [], 38⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1222136065810 2473901162496 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 130276 (mod 262144): B = 1229440446226 (mod 2473901162496), clock 38, endpoint 5198421629 + 10460353203 z. -/
def route543 : Chain :=
  ⟨⟨1229440446226, 2473901162496⟩, 38, [], 38⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229440446226 2473901162496 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 130350 (mod 262144): B = 1230138797842 (mod 2473901162496), clock 38, endpoint 5201374457 + 10460353203 z. -/
def route544 : Chain :=
  ⟨⟨1230138797842, 2473901162496⟩, 38, [], 38⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230138797842 2473901162496 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 130560 (mod 262144): B = 1232120606482 (mod 2473901162496), clock 38, endpoint 15629262311 + 31381059609 z. -/
def route545 : Chain :=
  ⟨⟨1232120606482, 2473901162496⟩, 38, [], 38⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1232120606482 2473901162496 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 130759 (mod 262144): B = 1233998606098 (mod 2473901162496), clock 38, endpoint 1739231606 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨1233998606098, 2473901162496⟩, 38, [], 38⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233998606098 2473901162496 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 130999 (mod 262144): B = 1236263530258 (mod 2473901162496), clock 38, endpoint 15681814670 + 31381059609 z. -/
def route547 : Chain :=
  ⟨⟨1236263530258, 2473901162496⟩, 38, [], 38⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236263530258 2473901162496 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 131561 (mod 262144): B = 1241567227666 (mod 2473901162496), clock 38, endpoint 583299677 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨1241567227666, 2473901162496⟩, 38, [], 38⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1241567227666 2473901162496 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 131758 (mod 262144): B = 1243426352914 (mod 2473901162496), clock 38, endpoint 1752519332 + 3486784401 z. -/
def route549 : Chain :=
  ⟨⟨1243426352914, 2473901162496⟩, 38, [], 38⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1243426352914 2473901162496 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 132097 (mod 262144): B = 1246625558290 (mod 2473901162496), clock 38, endpoint 585676127 + 1162261467 z. -/
def route550 : Chain :=
  ⟨⟨1246625558290, 2473901162496⟩, 38, [], 38⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246625558290 2473901162496 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 132193 (mod 262144): B = 1247531527954 (mod 2473901162496), clock 38, endpoint 1758305279 + 3486784401 z. -/
def route551 : Chain :=
  ⟨⟨1247531527954, 2473901162496⟩, 38, [], 38⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247531527954 2473901162496 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 132553 (mod 262144): B = 1250928914194 (mod 2473901162496), clock 38, endpoint 15867842834 + 31381059609 z. -/
def route552 : Chain :=
  ⟨⟨1250928914194, 2473901162496⟩, 38, [], 38⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1250928914194 2473901162496 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 132562 (mod 262144): B = 1251013848850 (mod 2473901162496), clock 38, endpoint 15868920215 + 31381059609 z. -/
def route553 : Chain :=
  ⟨⟨1251013848850, 2473901162496⟩, 38, [], 38⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1251013848850 2473901162496 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 132946 (mod 262144): B = 1254637727506 (mod 2473901162496), clock 38, endpoint 5304962855 + 10460353203 z. -/
def route554 : Chain :=
  ⟨⟨1254637727506, 2473901162496⟩, 38, [], 38⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254637727506 2473901162496 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 133154 (mod 262144): B = 1256600661778 (mod 2473901162496), clock 38, endpoint 15939788087 + 31381059609 z. -/
def route555 : Chain :=
  ⟨⟨1256600661778, 2473901162496⟩, 38, [], 38⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256600661778 2473901162496 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 133691 (mod 262144): B = 1261668429586 (mod 2473901162496), clock 38, endpoint 1778230217 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨1261668429586, 2473901162496⟩, 38, [], 38⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1261668429586 2473901162496 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 133802 (mod 262144): B = 1262715957010 (mod 2473901162496), clock 38, endpoint 1779706631 + 3486784401 z. -/
def route557 : Chain :=
  ⟨⟨1262715957010, 2473901162496⟩, 38, [], 38⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262715957010 2473901162496 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 133938 (mod 262144): B = 1263999414034 (mod 2473901162496), clock 38, endpoint 16033640132 + 31381059609 z. -/
def route558 : Chain :=
  ⟨⟨1263999414034, 2473901162496⟩, 38, [], 38⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263999414034 2473901162496 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 134570 (mod 262144): B = 1269963714322 (mod 2473901162496), clock 38, endpoint 1789921820 + 3486784401 z. -/
def route559 : Chain :=
  ⟨⟨1269963714322, 2473901162496⟩, 38, [], 38⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1269963714322 2473901162496 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 134660 (mod 262144): B = 1270813060882 (mod 2473901162496), clock 38, endpoint 5373356735 + 10460353203 z. -/
def route560 : Chain :=
  ⟨⟨1270813060882, 2473901162496⟩, 38, [], 38⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270813060882 2473901162496 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 134832 (mod 262144): B = 1272436256530 (mod 2473901162496), clock 38, endpoint 16140660194 + 31381059609 z. -/
def route561 : Chain :=
  ⟨⟨1272436256530, 2473901162496⟩, 38, [], 38⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1272436256530 2473901162496 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 135127 (mod 262144): B = 1275220225810 (mod 2473901162496), clock 38, endpoint 16175974421 + 31381059609 z. -/
def route562 : Chain :=
  ⟨⟨1275220225810, 2473901162496⟩, 38, [], 38⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1275220225810 2473901162496 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 135753 (mod 262144): B = 1281127902994 (mod 2473901162496), clock 38, endpoint 16250912408 + 31381059609 z. -/
def route563 : Chain :=
  ⟨⟨1281127902994, 2473901162496⟩, 38, [], 38⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281127902994 2473901162496 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 136029 (mod 262144): B = 1283732565778 (mod 2473901162496), clock 38, endpoint 5427984053 + 10460353203 z. -/
def route564 : Chain :=
  ⟨⟨1283732565778, 2473901162496⟩, 38, [], 38⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283732565778 2473901162496 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 136368 (mod 262144): B = 1286931771154 (mod 2473901162496), clock 38, endpoint 5441511197 + 10460353203 z. -/
def route565 : Chain :=
  ⟨⟨1286931771154, 2473901162496⟩, 38, [], 38⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1286931771154 2473901162496 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 137065 (mod 262144): B = 1293509488402 (mod 2473901162496), clock 38, endpoint 607702628 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨1293509488402, 2473901162496⟩, 38, [], 38⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293509488402 2473901162496 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 137127 (mod 262144): B = 1294094593810 (mod 2473901162496), clock 38, endpoint 5471797637 + 10460353203 z. -/
def route567 : Chain :=
  ⟨⟨1294094593810, 2473901162496⟩, 38, [], 38⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294094593810 2473901162496 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 137506 (mod 262144): B = 1297671286546 (mod 2473901162496), clock 38, endpoint 5486920904 + 10460353203 z. -/
def route568 : Chain :=
  ⟨⟨1297671286546, 2473901162496⟩, 38, [], 38⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1297671286546 2473901162496 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 138482 (mod 262144): B = 1306881978130 (mod 2473901162496), clock 38, endpoint 1841955437 + 3486784401 z. -/
def route569 : Chain :=
  ⟨⟨1306881978130, 2473901162496⟩, 38, [], 38⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306881978130 2473901162496 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 138995 (mod 262144): B = 1311723253522 (mod 2473901162496), clock 38, endpoint 5546336591 + 10460353203 z. -/
def route570 : Chain :=
  ⟨⟨1311723253522, 2473901162496⟩, 38, [], 38⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1311723253522 2473901162496 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 139027 (mod 262144): B = 1312025243410 (mod 2473901162496), clock 38, endpoint 16642840466 + 31381059609 z. -/
def route571 : Chain :=
  ⟨⟨1312025243410, 2473901162496⟩, 38, [], 38⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312025243410 2473901162496 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 139247 (mod 262144): B = 1314101423890 (mod 2473901162496), clock 38, endpoint 617376908 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨1314101423890, 2473901162496⟩, 38, [], 38⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1314101423890 2473901162496 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 139451 (mod 262144): B = 1316026609426 (mod 2473901162496), clock 38, endpoint 5564532395 + 10460353203 z. -/
def route573 : Chain :=
  ⟨⟨1316026609426, 2473901162496⟩, 38, [], 38⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1316026609426 2473901162496 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 139615 (mod 262144): B = 1317574307602 (mod 2473901162496), clock 38, endpoint 5571076502 + 10460353203 z. -/
def route574 : Chain :=
  ⟨⟨1317574307602, 2473901162496⟩, 38, [], 38⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1317574307602 2473901162496 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 139707 (mod 262144): B = 1318442528530 (mod 2473901162496), clock 38, endpoint 5574747584 + 10460353203 z. -/
def route575 : Chain :=
  ⟨⟨1318442528530, 2473901162496⟩, 38, [], 38⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318442528530 2473901162496 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 140080 (mod 262144): B = 1321962598162 (mod 2473901162496), clock 38, endpoint 5589631433 + 10460353203 z. -/
def route576 : Chain :=
  ⟨⟨1321962598162, 2473901162496⟩, 38, [], 38⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321962598162 2473901162496 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 140526 (mod 262144): B = 1326171582226 (mod 2473901162496), clock 38, endpoint 1869142736 + 3486784401 z. -/
def route577 : Chain :=
  ⟨⟨1326171582226, 2473901162496⟩, 38, [], 38⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326171582226 2473901162496 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 140637 (mod 262144): B = 1327219109650 (mod 2473901162496), clock 38, endpoint 1870619150 + 3486784401 z. -/
def route578 : Chain :=
  ⟨⟨1327219109650, 2473901162496⟩, 38, [], 38⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1327219109650 2473901162496 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 140711 (mod 262144): B = 1327917461266 (mod 2473901162496), clock 38, endpoint 1871603426 + 3486784401 z. -/
def route579 : Chain :=
  ⟨⟨1327917461266, 2473901162496⟩, 38, [], 38⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1327917461266 2473901162496 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 141483 (mod 262144): B = 1335202967314 (mod 2473901162496), clock 38, endpoint 5645615456 + 10460353203 z. -/
def route580 : Chain :=
  ⟨⟨1335202967314, 2473901162496⟩, 38, [], 38⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335202967314 2473901162496 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 141566 (mod 262144): B = 1335986253586 (mod 2473901162496), clock 38, endpoint 5648927411 + 10460353203 z. -/
def route581 : Chain :=
  ⟨⟨1335986253586, 2473901162496⟩, 38, [], 38⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1335986253586 2473901162496 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 142232 (mod 262144): B = 1342271418130 (mod 2473901162496), clock 38, endpoint 5675502863 + 10460353203 z. -/
def route582 : Chain :=
  ⟨⟨1342271418130, 2473901162496⟩, 38, [], 38⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1342271418130 2473901162496 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 142446 (mod 262144): B = 1344290975506 (mod 2473901162496), clock 38, endpoint 17052126365 + 31381059609 z. -/
def route583 : Chain :=
  ⟨⟨1344290975506, 2473901162496⟩, 38, [], 38⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344290975506 2473901162496 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 142482 (mod 262144): B = 1344630714130 (mod 2473901162496), clock 38, endpoint 5685478634 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨1344630714130, 2473901162496⟩, 38, [], 38⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344630714130 2473901162496 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 142493 (mod 262144): B = 1344734523154 (mod 2473901162496), clock 38, endpoint 631768619 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨1344734523154, 2473901162496⟩, 38, [], 38⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344734523154 2473901162496 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 142534 (mod 262144): B = 1345121447698 (mod 2473901162496), clock 38, endpoint 5687553593 + 10460353203 z. -/
def route586 : Chain :=
  ⟨⟨1345121447698, 2473901162496⟩, 38, [], 38⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345121447698 2473901162496 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 142665 (mod 262144): B = 1346357718802 (mod 2473901162496), clock 38, endpoint 17078342690 + 31381059609 z. -/
def route587 : Chain :=
  ⟨⟨1346357718802, 2473901162496⟩, 38, [], 38⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346357718802 2473901162496 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 142898 (mod 262144): B = 1348556582674 (mod 2473901162496), clock 38, endpoint 5702078315 + 10460353203 z. -/
def route588 : Chain :=
  ⟨⟨1348556582674, 2473901162496⟩, 38, [], 38⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348556582674 2473901162496 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 142977 (mod 262144): B = 1349302120210 (mod 2473901162496), clock 38, endpoint 1901743553 + 3486784401 z. -/
def route589 : Chain :=
  ⟨⟨1349302120210, 2473901162496⟩, 38, [], 38⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1349302120210 2473901162496 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 143199 (mod 262144): B = 1351397175058 (mod 2473901162496), clock 38, endpoint 1904696381 + 3486784401 z. -/
def route590 : Chain :=
  ⟨⟨1351397175058, 2473901162496⟩, 38, [], 38⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1351397175058 2473901162496 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 143634 (mod 262144): B = 1355502350098 (mod 2473901162496), clock 38, endpoint 1910482328 + 3486784401 z. -/
def route591 : Chain :=
  ⟨⟨1355502350098, 2473901162496⟩, 38, [], 38⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355502350098 2473901162496 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 143635 (mod 262144): B = 1355511787282 (mod 2473901162496), clock 38, endpoint 17194460654 + 31381059609 z. -/
def route592 : Chain :=
  ⟨⟨1355511787282, 2473901162496⟩, 38, [], 38⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355511787282 2473901162496 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 143872 (mod 262144): B = 1357748399890 (mod 2473901162496), clock 38, endpoint 5740943915 + 10460353203 z. -/
def route593 : Chain :=
  ⟨⟨1357748399890, 2473901162496⟩, 38, [], 38⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357748399890 2473901162496 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 144091 (mod 262144): B = 1359815143186 (mod 2473901162496), clock 38, endpoint 5749682690 + 10460353203 z. -/
def route594 : Chain :=
  ⟨⟨1359815143186, 2473901162496⟩, 38, [], 38⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359815143186 2473901162496 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 144114 (mod 262144): B = 1360032198418 (mod 2473901162496), clock 38, endpoint 17251801382 + 31381059609 z. -/
def route595 : Chain :=
  ⟨⟨1360032198418, 2473901162496⟩, 38, [], 38⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360032198418 2473901162496 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 144541 (mod 262144): B = 1364061875986 (mod 2473901162496), clock 38, endpoint 1922546360 + 3486784401 z. -/
def route596 : Chain :=
  ⟨⟨1364061875986, 2473901162496⟩, 38, [], 38⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1364061875986 2473901162496 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 144609 (mod 262144): B = 1364703604498 (mod 2473901162496), clock 38, endpoint 5770352486 + 10460353203 z. -/
def route597 : Chain :=
  ⟨⟨1364703604498, 2473901162496⟩, 38, [], 38⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1364703604498 2473901162496 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 145790 (mod 262144): B = 1375848918802 (mod 2473901162496), clock 38, endpoint 17452434071 + 31381059609 z. -/
def route598 : Chain :=
  ⟨⟨1375848918802, 2473901162496⟩, 38, [], 38⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1375848918802 2473901162496 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 146158 (mod 262144): B = 1379321802514 (mod 2473901162496), clock 38, endpoint 17496487073 + 31381059609 z. -/
def route599 : Chain :=
  ⟨⟨1379321802514, 2473901162496⟩, 38, [], 38⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379321802514 2473901162496 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 146323 (mod 262144): B = 1380878937874 (mod 2473901162496), clock 38, endpoint 5838746366 + 10460353203 z. -/
def route600 : Chain :=
  ⟨⟨1380878937874, 2473901162496⟩, 38, [], 38⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380878937874 2473901162496 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 146535 (mod 262144): B = 1382879620882 (mod 2473901162496), clock 38, endpoint 649689536 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨1382879620882, 2473901162496⟩, 38, [], 38⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382879620882 2473901162496 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 146619 (mod 262144): B = 1383672344338 (mod 2473901162496), clock 38, endpoint 5850557678 + 10460353203 z. -/
def route602 : Chain :=
  ⟨⟨1383672344338, 2473901162496⟩, 38, [], 38⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1383672344338 2473901162496 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 146977 (mod 262144): B = 1387050856210 (mod 2473901162496), clock 38, endpoint 17594528942 + 31381059609 z. -/
def route603 : Chain :=
  ⟨⟨1387050856210, 2473901162496⟩, 38, [], 38⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1387050856210 2473901162496 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 148175 (mod 262144): B = 1398356602642 (mod 2473901162496), clock 38, endpoint 1970882291 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨1398356602642, 2473901162496⟩, 38, [], 38⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1398356602642 2473901162496 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 148464 (mod 262144): B = 1401083948818 (mod 2473901162496), clock 38, endpoint 17772536585 + 31381059609 z. -/
def route605 : Chain :=
  ⟨⟨1401083948818, 2473901162496⟩, 38, [], 38⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401083948818 2473901162496 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 148478 (mod 262144): B = 1401216069394 (mod 2473901162496), clock 38, endpoint 5924737505 + 10460353203 z. -/
def route606 : Chain :=
  ⟨⟨1401216069394, 2473901162496⟩, 38, [], 38⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401216069394 2473901162496 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 148515 (mod 262144): B = 1401565245202 (mod 2473901162496), clock 38, endpoint 5926213919 + 10460353203 z. -/
def route607 : Chain :=
  ⟨⟨1401565245202, 2473901162496⟩, 38, [], 38⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401565245202 2473901162496 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 148919 (mod 262144): B = 1405377867538 (mod 2473901162496), clock 38, endpoint 5942334764 + 10460353203 z. -/
def route608 : Chain :=
  ⟨⟨1405377867538, 2473901162496⟩, 38, [], 38⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405377867538 2473901162496 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 149474 (mod 262144): B = 1410615504658 (mod 2473901162496), clock 38, endpoint 5964480974 + 10460353203 z. -/
def route609 : Chain :=
  ⟨⟨1410615504658, 2473901162496⟩, 38, [], 38⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410615504658 2473901162496 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 149828 (mod 262144): B = 1413956267794 (mod 2473901162496), clock 38, endpoint 17935819991 + 31381059609 z. -/
def route610 : Chain :=
  ⟨⟨1413956267794, 2473901162496⟩, 38, [], 38⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413956267794 2473901162496 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 149849 (mod 262144): B = 1414154448658 (mod 2473901162496), clock 38, endpoint 1993148210 + 3486784401 z. -/
def route611 : Chain :=
  ⟨⟨1414154448658, 2473901162496⟩, 38, [], 38⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414154448658 2473901162496 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 150542 (mod 262144): B = 1420694417170 (mod 2473901162496), clock 38, endpoint 18021292391 + 31381059609 z. -/
def route612 : Chain :=
  ⟨⟨1420694417170, 2473901162496⟩, 38, [], 38⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1420694417170 2473901162496 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 150972 (mod 262144): B = 1424752406290 (mod 2473901162496), clock 38, endpoint 54218302094 + 94143178827 z. -/
def route613 : Chain :=
  ⟨⟨1424752406290, 2473901162496⟩, 38, [], 38⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424752406290 2473901162496 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 151393 (mod 262144): B = 1428725460754 (mod 2473901162496), clock 38, endpoint 18123164957 + 31381059609 z. -/
def route614 : Chain :=
  ⟨⟨1428725460754, 2473901162496⟩, 38, [], 38⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428725460754 2473901162496 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 151536 (mod 262144): B = 1430074978066 (mod 2473901162496), clock 38, endpoint 18140283377 + 31381059609 z. -/
def route615 : Chain :=
  ⟨⟨1430074978066, 2473901162496⟩, 38, [], 38⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430074978066 2473901162496 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 151726 (mod 262144): B = 1431868043026 (mod 2473901162496), clock 38, endpoint 18163028135 + 31381059609 z. -/
def route616 : Chain :=
  ⟨⟨1431868043026, 2473901162496⟩, 38, [], 38⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431868043026 2473901162496 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 151773 (mod 262144): B = 1432311590674 (mod 2473901162496), clock 38, endpoint 2018739386 + 3486784401 z. -/
def route617 : Chain :=
  ⟨⟨1432311590674, 2473901162496⟩, 38, [], 38⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1432311590674 2473901162496 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 152254 (mod 262144): B = 1436850876178 (mod 2473901162496), clock 38, endpoint 2025137180 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨1436850876178, 2473901162496⟩, 38, [], 38⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436850876178 2473901162496 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 152587 (mod 262144): B = 1439993458450 (mod 2473901162496), clock 38, endpoint 2029566422 + 3486784401 z. -/
def route619 : Chain :=
  ⟨⟨1439993458450, 2473901162496⟩, 38, [], 38⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1439993458450 2473901162496 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 153220 (mod 262144): B = 1445967195922 (mod 2473901162496), clock 38, endpoint 18341873741 + 31381059609 z. -/
def route620 : Chain :=
  ⟨⟨1445967195922, 2473901162496⟩, 38, [], 38⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1445967195922 2473901162496 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 153257 (mod 262144): B = 1446316371730 (mod 2473901162496), clock 38, endpoint 6115434329 + 10460353203 z. -/
def route621 : Chain :=
  ⟨⟨1446316371730, 2473901162496⟩, 38, [], 38⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446316371730 2473901162496 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 153451 (mod 262144): B = 1448147185426 (mod 2473901162496), clock 38, endpoint 6123175526 + 10460353203 z. -/
def route622 : Chain :=
  ⟨⟨1448147185426, 2473901162496⟩, 38, [], 38⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448147185426 2473901162496 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 153490 (mod 262144): B = 1448515235602 (mod 2473901162496), clock 38, endpoint 680525750 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨1448515235602, 2473901162496⟩, 38, [], 38⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448515235602 2473901162496 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 153530 (mod 262144): B = 1448892722962 (mod 2473901162496), clock 38, endpoint 2042109290 + 3486784401 z. -/
def route624 : Chain :=
  ⟨⟨1448892722962, 2473901162496⟩, 38, [], 38⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448892722962 2473901162496 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 153673 (mod 262144): B = 1450242240274 (mod 2473901162496), clock 38, endpoint 6132034010 + 10460353203 z. -/
def route625 : Chain :=
  ⟨⟨1450242240274, 2473901162496⟩, 38, [], 38⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450242240274 2473901162496 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 153678 (mod 262144): B = 1450289426194 (mod 2473901162496), clock 38, endpoint 2044077842 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨1450289426194, 2473901162496⟩, 38, [], 38⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450289426194 2473901162496 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 153776 (mod 262144): B = 1451214270226 (mod 2473901162496), clock 38, endpoint 18408432080 + 31381059609 z. -/
def route627 : Chain :=
  ⟨⟨1451214270226, 2473901162496⟩, 38, [], 38⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451214270226 2473901162496 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 153975 (mod 262144): B = 1453092269842 (mod 2473901162496), clock 38, endpoint 6144084740 + 10460353203 z. -/
def route628 : Chain :=
  ⟨⟨1453092269842, 2473901162496⟩, 38, [], 38⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1453092269842 2473901162496 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 154631 (mod 262144): B = 1459283062546 (mod 2473901162496), clock 38, endpoint 2056753721 + 3486784401 z. -/
def route629 : Chain :=
  ⟨⟨1459283062546, 2473901162496⟩, 38, [], 38⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459283062546 2473901162496 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 154852 (mod 262144): B = 1461368680210 (mod 2473901162496), clock 38, endpoint 18537239225 + 31381059609 z. -/
def route630 : Chain :=
  ⟨⟨1461368680210, 2473901162496⟩, 38, [], 38⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1461368680210 2473901162496 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 154973 (mod 262144): B = 1462510579474 (mod 2473901162496), clock 38, endpoint 2061302672 + 3486784401 z. -/
def route631 : Chain :=
  ⟨⟨1462510579474, 2473901162496⟩, 38, [], 38⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1462510579474 2473901162496 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 155150 (mod 262144): B = 1464180961042 (mod 2473901162496), clock 38, endpoint 18572912579 + 31381059609 z. -/
def route632 : Chain :=
  ⟨⟨1464180961042, 2473901162496⟩, 38, [], 38⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464180961042 2473901162496 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 155262 (mod 262144): B = 1465237925650 (mod 2473901162496), clock 38, endpoint 18586320014 + 31381059609 z. -/
def route633 : Chain :=
  ⟨⟨1465237925650, 2473901162496⟩, 38, [], 38⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465237925650 2473901162496 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 155306 (mod 262144): B = 1465653161746 (mod 2473901162496), clock 38, endpoint 2065731914 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨1465653161746, 2473901162496⟩, 38, [], 38⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465653161746 2473901162496 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 155462 (mod 262144): B = 1467125362450 (mod 2473901162496), clock 38, endpoint 6203420621 + 10460353203 z. -/
def route635 : Chain :=
  ⟨⟨1467125362450, 2473901162496⟩, 38, [], 38⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467125362450 2473901162496 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 155574 (mod 262144): B = 1468182327058 (mod 2473901162496), clock 38, endpoint 2069296589 + 3486784401 z. -/
def route636 : Chain :=
  ⟨⟨1468182327058, 2473901162496⟩, 38, [], 38⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468182327058 2473901162496 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 155606 (mod 262144): B = 1468484316946 (mod 2473901162496), clock 38, endpoint 6209166665 + 10460353203 z. -/
def route637 : Chain :=
  ⟨⟨1468484316946, 2473901162496⟩, 38, [], 38⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468484316946 2473901162496 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 155645 (mod 262144): B = 1468852367122 (mod 2473901162496), clock 38, endpoint 690080321 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨1468852367122, 2473901162496⟩, 38, [], 38⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468852367122 2473901162496 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 155647 (mod 262144): B = 1468871241490 (mod 2473901162496), clock 38, endpoint 6210802691 + 10460353203 z. -/
def route639 : Chain :=
  ⟨⟨1468871241490, 2473901162496⟩, 38, [], 38⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468871241490 2473901162496 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 155741 (mod 262144): B = 1469758336786 (mod 2473901162496), clock 38, endpoint 2071517861 + 3486784401 z. -/
def route640 : Chain :=
  ⟨⟨1469758336786, 2473901162496⟩, 38, [], 38⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1469758336786 2473901162496 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 155745 (mod 262144): B = 1469796085522 (mod 2473901162496), clock 38, endpoint 6214713194 + 10460353203 z. -/
def route641 : Chain :=
  ⟨⟨1469796085522, 2473901162496⟩, 38, [], 38⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1469796085522 2473901162496 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 156015 (mod 262144): B = 1472344125202 (mod 2473901162496), clock 38, endpoint 230573594 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨1472344125202, 2473901162496⟩, 38, [], 38⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472344125202 2473901162496 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 156068 (mod 262144): B = 1472844295954 (mod 2473901162496), clock 38, endpoint 18682805663 + 31381059609 z. -/
def route643 : Chain :=
  ⟨⟨1472844295954, 2473901162496⟩, 38, [], 38⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472844295954 2473901162496 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 156074 (mod 262144): B = 1472900919058 (mod 2473901162496), clock 38, endpoint 2075947103 + 3486784401 z. -/
def route644 : Chain :=
  ⟨⟨1472900919058, 2473901162496⟩, 38, [], 38⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472900919058 2473901162496 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 156365 (mod 262144): B = 1475647139602 (mod 2473901162496), clock 38, endpoint 6239453105 + 10460353203 z. -/
def route645 : Chain :=
  ⟨⟨1475647139602, 2473901162496⟩, 38, [], 38⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475647139602 2473901162496 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 156383 (mod 262144): B = 1475817008914 (mod 2473901162496), clock 38, endpoint 6240171359 + 10460353203 z. -/
def route646 : Chain :=
  ⟨⟨1475817008914, 2473901162496⟩, 38, [], 38⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475817008914 2473901162496 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 156573 (mod 262144): B = 1477610073874 (mod 2473901162496), clock 38, endpoint 2082584315 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨1477610073874, 2473901162496⟩, 38, [], 38⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477610073874 2473901162496 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 156767 (mod 262144): B = 1479440887570 (mod 2473901162496), clock 38, endpoint 18766482428 + 31381059609 z. -/
def route648 : Chain :=
  ⟨⟨1479440887570, 2473901162496⟩, 38, [], 38⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1479440887570 2473901162496 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 157134 (mod 262144): B = 1482904334098 (mod 2473901162496), clock 38, endpoint 696682064 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨1482904334098, 2473901162496⟩, 38, [], 38⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1482904334098 2473901162496 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 157912 (mod 262144): B = 1490246463250 (mod 2473901162496), clock 38, endpoint 6301183169 + 10460353203 z. -/
def route650 : Chain :=
  ⟨⟨1490246463250, 2473901162496⟩, 38, [], 38⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490246463250 2473901162496 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 158080 (mod 262144): B = 1491831910162 (mod 2473901162496), clock 38, endpoint 18923660660 + 31381059609 z. -/
def route651 : Chain :=
  ⟨⟨1491831910162, 2473901162496⟩, 38, [], 38⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1491831910162 2473901162496 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 158334 (mod 262144): B = 1494228954898 (mod 2473901162496), clock 38, endpoint 18954066806 + 31381059609 z. -/
def route652 : Chain :=
  ⟨⟨1494228954898, 2473901162496⟩, 38, [], 38⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494228954898 2473901162496 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 158395 (mod 262144): B = 1494804623122 (mod 2473901162496), clock 38, endpoint 2106818786 + 3486784401 z. -/
def route653 : Chain :=
  ⟨⟨1494804623122, 2473901162496⟩, 38, [], 38⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494804623122 2473901162496 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 158506 (mod 262144): B = 1495852150546 (mod 2473901162496), clock 38, endpoint 2108295200 + 3486784401 z. -/
def route654 : Chain :=
  ⟨⟨1495852150546, 2473901162496⟩, 38, [], 38⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1495852150546 2473901162496 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 159394 (mod 262144): B = 1504232369938 (mod 2473901162496), clock 38, endpoint 2120106512 + 3486784401 z. -/
def route655 : Chain :=
  ⟨⟨1504232369938, 2473901162496⟩, 38, [], 38⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504232369938 2473901162496 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 159465 (mod 262144): B = 1504902410002 (mod 2473901162496), clock 38, endpoint 707016962 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨1504902410002, 2473901162496⟩, 38, [], 38⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504902410002 2473901162496 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 160009 (mod 262144): B = 1510036238098 (mod 2473901162496), clock 38, endpoint 6384859931 + 10460353203 z. -/
def route657 : Chain :=
  ⟨⟨1510036238098, 2473901162496⟩, 38, [], 38⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1510036238098 2473901162496 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 160289 (mod 262144): B = 1512678649618 (mod 2473901162496), clock 38, endpoint 6396032792 + 10460353203 z. -/
def route658 : Chain :=
  ⟨⟨1512678649618, 2473901162496⟩, 38, [], 38⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512678649618 2473901162496 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 160439 (mod 262144): B = 1514094227218 (mod 2473901162496), clock 38, endpoint 2134006085 + 3486784401 z. -/
def route659 : Chain :=
  ⟨⟨1514094227218, 2473901162496⟩, 38, [], 38⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514094227218 2473901162496 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 160511 (mod 262144): B = 1514773704466 (mod 2473901162496), clock 38, endpoint 6404891276 + 10460353203 z. -/
def route660 : Chain :=
  ⟨⟨1514773704466, 2473901162496⟩, 38, [], 38⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514773704466 2473901162496 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 160717 (mod 262144): B = 1516717764370 (mod 2473901162496), clock 38, endpoint 2137703771 + 3486784401 z. -/
def route661 : Chain :=
  ⟨⟨1516717764370, 2473901162496⟩, 38, [], 38⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1516717764370 2473901162496 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 160809 (mod 262144): B = 1517585985298 (mod 2473901162496), clock 38, endpoint 2138927465 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨1517585985298, 2473901162496⟩, 38, [], 38⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1517585985298 2473901162496 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 161220 (mod 262144): B = 1521464667922 (mod 2473901162496), clock 38, endpoint 6433182560 + 10460353203 z. -/
def route663 : Chain :=
  ⟨⟨1521464667922, 2473901162496⟩, 38, [], 38⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521464667922 2473901162496 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 161359 (mod 262144): B = 1522776436498 (mod 2473901162496), clock 38, endpoint 6438729089 + 10460353203 z. -/
def route664 : Chain :=
  ⟨⟨1522776436498, 2473901162496⟩, 38, [], 38⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522776436498 2473901162496 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 161771 (mod 262144): B = 1526664556306 (mod 2473901162496), clock 38, endpoint 2151723053 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨1526664556306, 2473901162496⟩, 38, [], 38⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1526664556306 2473901162496 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 162397 (mod 262144): B = 1532572233490 (mod 2473901162496), clock 38, endpoint 720016499 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨1532572233490, 2473901162496⟩, 38, [], 38⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532572233490 2473901162496 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 162404 (mod 262144): B = 1532638293778 (mod 2473901162496), clock 38, endpoint 6480427808 + 10460353203 z. -/
def route667 : Chain :=
  ⟨⟨1532638293778, 2473901162496⟩, 38, [], 38⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532638293778 2473901162496 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 162520 (mod 262144): B = 1533733007122 (mod 2473901162496), clock 38, endpoint 2161685522 + 3486784401 z. -/
def route668 : Chain :=
  ⟨⟨1533733007122, 2473901162496⟩, 38, [], 38⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1533733007122 2473901162496 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 162834 (mod 262144): B = 1536696282898 (mod 2473901162496), clock 38, endpoint 19492758398 + 31381059609 z. -/
def route669 : Chain :=
  ⟨⟨1536696282898, 2473901162496⟩, 38, [], 38⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1536696282898 2473901162496 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 163150 (mod 262144): B = 1539678433042 (mod 2473901162496), clock 38, endpoint 6510195506 + 10460353203 z. -/
def route670 : Chain :=
  ⟨⟨1539678433042, 2473901162496⟩, 38, [], 38⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539678433042 2473901162496 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 163186 (mod 262144): B = 1540018171666 (mod 2473901162496), clock 38, endpoint 2170544006 + 3486784401 z. -/
def route671 : Chain :=
  ⟨⟨1540018171666, 2473901162496⟩, 38, [], 38⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540018171666 2473901162496 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 163371 (mod 262144): B = 1541764050706 (mod 2473901162496), clock 38, endpoint 2173004696 + 3486784401 z. -/
def route672 : Chain :=
  ⟨⟨1541764050706, 2473901162496⟩, 38, [], 38⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1541764050706 2473901162496 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 163593 (mod 262144): B = 1543859105554 (mod 2473901162496), clock 38, endpoint 2175957524 + 3486784401 z. -/
def route673 : Chain :=
  ⟨⟨1543859105554, 2473901162496⟩, 38, [], 38⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543859105554 2473901162496 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 164441 (mod 262144): B = 1551861837586 (mod 2473901162496), clock 38, endpoint 729078932 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨1551861837586, 2473901162496⟩, 38, [], 38⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551861837586 2473901162496 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 164562 (mod 262144): B = 1553003736850 (mod 2473901162496), clock 38, endpoint 6566538656 + 10460353203 z. -/
def route675 : Chain :=
  ⟨⟨1553003736850, 2473901162496⟩, 38, [], 38⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553003736850 2473901162496 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 164656 (mod 262144): B = 1553890832146 (mod 2473901162496), clock 38, endpoint 19710868637 + 31381059609 z. -/
def route676 : Chain :=
  ⟨⟨1553890832146, 2473901162496⟩, 38, [], 38⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553890832146 2473901162496 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 164883 (mod 262144): B = 1556033072914 (mod 2473901162496), clock 38, endpoint 19738042634 + 31381059609 z. -/
def route677 : Chain :=
  ⟨⟨1556033072914, 2473901162496⟩, 38, [], 38⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556033072914 2473901162496 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 165119 (mod 262144): B = 1558260248338 (mod 2473901162496), clock 38, endpoint 2196254891 + 3486784401 z. -/
def route678 : Chain :=
  ⟨⟨1558260248338, 2473901162496⟩, 38, [], 38⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1558260248338 2473901162496 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 165328 (mod 262144): B = 1560232619794 (mod 2473901162496), clock 38, endpoint 19791313247 + 31381059609 z. -/
def route679 : Chain :=
  ⟨⟨1560232619794, 2473901162496⟩, 38, [], 38⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1560232619794 2473901162496 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 166724 (mod 262144): B = 1573406928658 (mod 2473901162496), clock 38, endpoint 59875282046 + 94143178827 z. -/
def route680 : Chain :=
  ⟨⟨1573406928658, 2473901162496⟩, 38, [], 38⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573406928658 2473901162496 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 166903 (mod 262144): B = 1575096184594 (mod 2473901162496), clock 38, endpoint 6659951768 + 10460353203 z. -/
def route681 : Chain :=
  ⟨⟨1575096184594, 2473901162496⟩, 38, [], 38⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575096184594 2473901162496 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 167038 (mod 262144): B = 1576370204434 (mod 2473901162496), clock 38, endpoint 19996016051 + 31381059609 z. -/
def route682 : Chain :=
  ⟨⟨1576370204434, 2473901162496⟩, 38, [], 38⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576370204434 2473901162496 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 167186 (mod 262144): B = 1577766907666 (mod 2473901162496), clock 38, endpoint 6671244341 + 10460353203 z. -/
def route683 : Chain :=
  ⟨⟨1577766907666, 2473901162496⟩, 38, [], 38⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577766907666 2473901162496 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 167611 (mod 262144): B = 1581777710866 (mod 2473901162496), clock 38, endpoint 60193828343 + 94143178827 z. -/
def route684 : Chain :=
  ⟨⟨1581777710866, 2473901162496⟩, 38, [], 38⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581777710866 2473901162496 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 168004 (mod 262144): B = 1585486524178 (mod 2473901162496), clock 38, endpoint 20111655179 + 31381059609 z. -/
def route685 : Chain :=
  ⟨⟨1585486524178, 2473901162496⟩, 38, [], 38⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585486524178 2473901162496 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 168014 (mod 262144): B = 1585580896018 (mod 2473901162496), clock 38, endpoint 2234761364 + 3486784401 z. -/
def route686 : Chain :=
  ⟨⟨1585580896018, 2473901162496⟩, 38, [], 38⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1585580896018 2473901162496 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 168125 (mod 262144): B = 1586628423442 (mod 2473901162496), clock 38, endpoint 2236237778 + 3486784401 z. -/
def route687 : Chain :=
  ⟨⟨1586628423442, 2473901162496⟩, 38, [], 38⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586628423442 2473901162496 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 168575 (mod 262144): B = 1590875156242 (mod 2473901162496), clock 38, endpoint 747407747 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨1590875156242, 2473901162496⟩, 38, [], 38⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590875156242 2473901162496 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 168786 (mod 262144): B = 1592866402066 (mod 2473901162496), clock 38, endpoint 6735089270 + 10460353203 z. -/
def route689 : Chain :=
  ⟨⟨1592866402066, 2473901162496⟩, 38, [], 38⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1592866402066 2473901162496 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 168893 (mod 262144): B = 1593876180754 (mod 2473901162496), clock 38, endpoint 2246452967 + 3486784401 z. -/
def route690 : Chain :=
  ⟨⟨1593876180754, 2473901162496⟩, 38, [], 38⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593876180754 2473901162496 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 169168 (mod 262144): B = 1596471406354 (mod 2473901162496), clock 38, endpoint 6750332246 + 10460353203 z. -/
def route691 : Chain :=
  ⟨⟨1596471406354, 2473901162496⟩, 38, [], 38⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596471406354 2473901162496 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 169202 (mod 262144): B = 1596792270610 (mod 2473901162496), clock 38, endpoint 6751688951 + 10460353203 z. -/
def route692 : Chain :=
  ⟨⟨1596792270610, 2473901162496⟩, 38, [], 38⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596792270610 2473901162496 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 169295 (mod 262144): B = 1597669928722 (mod 2473901162496), clock 38, endpoint 6755399939 + 10460353203 z. -/
def route693 : Chain :=
  ⟨⟨1597669928722, 2473901162496⟩, 38, [], 38⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597669928722 2473901162496 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 169762 (mod 262144): B = 1602077093650 (mod 2473901162496), clock 38, endpoint 2258011559 + 3486784401 z. -/
def route694 : Chain :=
  ⟨⟨1602077093650, 2473901162496⟩, 38, [], 38⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602077093650 2473901162496 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 169860 (mod 262144): B = 1603001937682 (mod 2473901162496), clock 38, endpoint 20333835533 + 31381059609 z. -/
def route695 : Chain :=
  ⟨⟨1603001937682, 2473901162496⟩, 38, [], 38⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603001937682 2473901162496 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 170826 (mod 262144): B = 1612118257426 (mod 2473901162496), clock 38, endpoint 2272163852 + 3486784401 z. -/
def route696 : Chain :=
  ⟨⟨1612118257426, 2473901162496⟩, 38, [], 38⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612118257426 2473901162496 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 171055 (mod 262144): B = 1614279372562 (mod 2473901162496), clock 38, endpoint 758403263 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨1614279372562, 2473901162496⟩, 38, [], 38⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614279372562 2473901162496 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 171076 (mod 262144): B = 1614477553426 (mod 2473901162496), clock 38, endpoint 20479401971 + 31381059609 z. -/
def route698 : Chain :=
  ⟨⟨1614477553426, 2473901162496⟩, 38, [], 38⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614477553426 2473901162496 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 171124 (mod 262144): B = 1614930538258 (mod 2473901162496), clock 38, endpoint 20485148015 + 31381059609 z. -/
def route699 : Chain :=
  ⟨⟨1614930538258, 2473901162496⟩, 38, [], 38⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614930538258 2473901162496 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 171195 (mod 262144): B = 1615600578322 (mod 2473901162496), clock 38, endpoint 20493647372 + 31381059609 z. -/
def route700 : Chain :=
  ⟨⟨1615600578322, 2473901162496⟩, 38, [], 38⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615600578322 2473901162496 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 171246 (mod 262144): B = 1616081874706 (mod 2473901162496), clock 38, endpoint 6833250848 + 10460353203 z. -/
def route701 : Chain :=
  ⟨⟨1616081874706, 2473901162496⟩, 38, [], 38⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616081874706 2473901162496 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 171542 (mod 262144): B = 1618875281170 (mod 2473901162496), clock 38, endpoint 6845062160 + 10460353203 z. -/
def route702 : Chain :=
  ⟨⟨1618875281170, 2473901162496⟩, 38, [], 38⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618875281170 2473901162496 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 171547 (mod 262144): B = 1618922467090 (mod 2473901162496), clock 38, endpoint 2281753892 + 3486784401 z. -/
def route703 : Chain :=
  ⟨⟨1618922467090, 2473901162496⟩, 38, [], 38⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618922467090 2473901162496 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 171579 (mod 262144): B = 1619224456978 (mod 2473901162496), clock 38, endpoint 6846538574 + 10460353203 z. -/
def route704 : Chain :=
  ⟨⟨1619224456978, 2473901162496⟩, 38, [], 38⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619224456978 2473901162496 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 171584 (mod 262144): B = 1619271642898 (mod 2473901162496), clock 38, endpoint 2282246030 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨1619271642898, 2473901162496⟩, 38, [], 38⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619271642898 2473901162496 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 171730 (mod 262144): B = 1620649471762 (mod 2473901162496), clock 38, endpoint 6852563939 + 10460353203 z. -/
def route706 : Chain :=
  ⟨⟨1620649471762, 2473901162496⟩, 38, [], 38⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620649471762 2473901162496 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 172879 (mod 262144): B = 1631492796178 (mod 2473901162496), clock 38, endpoint 2299470860 + 3486784401 z. -/
def route707 : Chain :=
  ⟨⟨1631492796178, 2473901162496⟩, 38, [], 38⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1631492796178 2473901162496 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 173091 (mod 262144): B = 1633493479186 (mod 2473901162496), clock 38, endpoint 20720616095 + 31381059609 z. -/
def route708 : Chain :=
  ⟨⟨1633493479186, 2473901162496⟩, 38, [], 38⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633493479186 2473901162496 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 173341 (mod 262144): B = 1635852775186 (mod 2473901162496), clock 38, endpoint 20750543408 + 31381059609 z. -/
def route709 : Chain :=
  ⟨⟨1635852775186, 2473901162496⟩, 38, [], 38⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1635852775186 2473901162496 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 173552 (mod 262144): B = 1637844021010 (mod 2473901162496), clock 38, endpoint 6925267352 + 10460353203 z. -/
def route710 : Chain :=
  ⟨⟨1637844021010, 2473901162496⟩, 38, [], 38⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1637844021010 2473901162496 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 173808 (mod 262144): B = 1640259940114 (mod 2473901162496), clock 38, endpoint 6935482541 + 10460353203 z. -/
def route711 : Chain :=
  ⟨⟨1640259940114, 2473901162496⟩, 38, [], 38⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1640259940114 2473901162496 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 174196 (mod 262144): B = 1643921567506 (mod 2473901162496), clock 38, endpoint 20852894807 + 31381059609 z. -/
def route712 : Chain :=
  ⟨⟨1643921567506, 2473901162496⟩, 38, [], 38⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643921567506 2473901162496 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 174591 (mod 262144): B = 1647649255186 (mod 2473901162496), clock 38, endpoint 6966726653 + 10460353203 z. -/
def route713 : Chain :=
  ⟨⟨1647649255186, 2473901162496⟩, 38, [], 38⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1647649255186 2473901162496 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 174941 (mod 262144): B = 1650952269586 (mod 2473901162496), clock 38, endpoint 20942078195 + 31381059609 z. -/
def route714 : Chain :=
  ⟨⟨1650952269586, 2473901162496⟩, 38, [], 38⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650952269586 2473901162496 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 175470 (mod 262144): B = 1655944539922 (mod 2473901162496), clock 38, endpoint 21005404382 + 31381059609 z. -/
def route715 : Chain :=
  ⟨⟨1655944539922, 2473901162496⟩, 38, [], 38⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1655944539922 2473901162496 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 176039 (mod 262144): B = 1661314297618 (mod 2473901162496), clock 38, endpoint 780500702 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨1661314297618, 2473901162496⟩, 38, [], 38⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661314297618 2473901162496 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 176114 (mod 262144): B = 1662022086418 (mod 2473901162496), clock 38, endpoint 7027499045 + 10460353203 z. -/
def route717 : Chain :=
  ⟨⟨1662022086418, 2473901162496⟩, 38, [], 38⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662022086418 2473901162496 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 176139 (mod 262144): B = 1662258016018 (mod 2473901162496), clock 38, endpoint 7028496623 + 10460353203 z. -/
def route718 : Chain :=
  ⟨⟨1662258016018, 2473901162496⟩, 38, [], 38⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662258016018 2473901162496 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 176430 (mod 262144): B = 1665004236562 (mod 2473901162496), clock 38, endpoint 21120325256 + 31381059609 z. -/
def route719 : Chain :=
  ⟨⟨1665004236562, 2473901162496⟩, 38, [], 38⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665004236562 2473901162496 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 176436 (mod 262144): B = 1665060859666 (mod 2473901162496), clock 38, endpoint 21121043510 + 31381059609 z. -/
def route720 : Chain :=
  ⟨⟨1665060859666, 2473901162496⟩, 38, [], 38⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665060859666 2473901162496 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 176555 (mod 262144): B = 1666183884562 (mod 2473901162496), clock 38, endpoint 7045096304 + 10460353203 z. -/
def route721 : Chain :=
  ⟨⟨1666183884562, 2473901162496⟩, 38, [], 38⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1666183884562 2473901162496 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 176925 (mod 262144): B = 1669675642642 (mod 2473901162496), clock 38, endpoint 7059860444 + 10460353203 z. -/
def route722 : Chain :=
  ⟨⟨1669675642642, 2473901162496⟩, 38, [], 38⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669675642642 2473901162496 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 177522 (mod 262144): B = 1675309641490 (mod 2473901162496), clock 38, endpoint 2361227528 + 3486784401 z. -/
def route723 : Chain :=
  ⟨⟨1675309641490, 2473901162496⟩, 38, [], 38⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1675309641490 2473901162496 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 177624 (mod 262144): B = 1676272234258 (mod 2473901162496), clock 38, endpoint 2362584233 + 3486784401 z. -/
def route724 : Chain :=
  ⟨⟨1676272234258, 2473901162496⟩, 38, [], 38⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676272234258 2473901162496 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 177633 (mod 262144): B = 1676357168914 (mod 2473901162496), clock 38, endpoint 2362703942 + 3486784401 z. -/
def route725 : Chain :=
  ⟨⟨1676357168914, 2473901162496⟩, 38, [], 38⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676357168914 2473901162496 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 178158 (mod 262144): B = 1681311690514 (mod 2473901162496), clock 38, endpoint 7109060942 + 10460353203 z. -/
def route726 : Chain :=
  ⟨⟨1681311690514, 2473901162496⟩, 38, [], 38⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1681311690514 2473901162496 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 178195 (mod 262144): B = 1681660866322 (mod 2473901162496), clock 38, endpoint 7110537356 + 10460353203 z. -/
def route727 : Chain :=
  ⟨⟨1681660866322, 2473901162496⟩, 38, [], 38⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1681660866322 2473901162496 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 178305 (mod 262144): B = 1682698956562 (mod 2473901162496), clock 38, endpoint 790547411 + 1162261467 z. -/
def route728 : Chain :=
  ⟨⟨1682698956562, 2473901162496⟩, 38, [], 38⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1682698956562 2473901162496 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 178527 (mod 262144): B = 1684794011410 (mod 2473901162496), clock 38, endpoint 791531687 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨1684794011410, 2473901162496⟩, 38, [], 38⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684794011410 2473901162496 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 178738 (mod 262144): B = 1686785257234 (mod 2473901162496), clock 38, endpoint 7132204730 + 10460353203 z. -/
def route730 : Chain :=
  ⟨⟨1686785257234, 2473901162496⟩, 38, [], 38⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686785257234 2473901162496 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 179154 (mod 262144): B = 1690711125778 (mod 2473901162496), clock 38, endpoint 7148804411 + 10460353203 z. -/
def route731 : Chain :=
  ⟨⟨1690711125778, 2473901162496⟩, 38, [], 38⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1690711125778 2473901162496 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 179234 (mod 262144): B = 1691466100498 (mod 2473901162496), clock 38, endpoint 7151996657 + 10460353203 z. -/
def route732 : Chain :=
  ⟨⟨1691466100498, 2473901162496⟩, 38, [], 38⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1691466100498 2473901162496 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 179293 (mod 262144): B = 1692022894354 (mod 2473901162496), clock 38, endpoint 7154350940 + 10460353203 z. -/
def route733 : Chain :=
  ⟨⟨1692022894354, 2473901162496⟩, 38, [], 38⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1692022894354 2473901162496 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 179455 (mod 262144): B = 1693551718162 (mod 2473901162496), clock 38, endpoint 2386938413 + 3486784401 z. -/
def route734 : Chain :=
  ⟨⟨1693551718162, 2473901162496⟩, 38, [], 38⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693551718162 2473901162496 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 179508 (mod 262144): B = 1694051888914 (mod 2473901162496), clock 38, endpoint 21488790302 + 31381059609 z. -/
def route735 : Chain :=
  ⟨⟨1694051888914, 2473901162496⟩, 38, [], 38⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694051888914 2473901162496 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 179630 (mod 262144): B = 1695203225362 (mod 2473901162496), clock 38, endpoint 193530553472 + 282429536481 z. -/
def route736 : Chain :=
  ⟨⟨1695203225362, 2473901162496⟩, 38, [], 38⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695203225362 2473901162496 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 179798 (mod 262144): B = 1696788672274 (mod 2473901162496), clock 38, endpoint 64570517948 + 94143178827 z. -/
def route737 : Chain :=
  ⟨⟨1696788672274, 2473901162496⟩, 38, [], 38⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1696788672274 2473901162496 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 180010 (mod 262144): B = 1698789355282 (mod 2473901162496), clock 38, endpoint 2394320483 + 3486784401 z. -/
def route738 : Chain :=
  ⟨⟨1698789355282, 2473901162496⟩, 38, [], 38⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1698789355282 2473901162496 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 180127 (mod 262144): B = 1699893505810 (mod 2473901162496), clock 38, endpoint 798625568 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨1699893505810, 2473901162496⟩, 38, [], 38⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1699893505810 2473901162496 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 180303 (mod 262144): B = 1701554450194 (mod 2473901162496), clock 38, endpoint 799405895 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨1701554450194, 2473901162496⟩, 38, [], 38⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701554450194 2473901162496 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 180310 (mod 262144): B = 1701620510482 (mod 2473901162496), clock 38, endpoint 7194932372 + 10460353203 z. -/
def route741 : Chain :=
  ⟨⟨1701620510482, 2473901162496⟩, 38, [], 38⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701620510482 2473901162496 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 180350 (mod 262144): B = 1701997997842 (mod 2473901162496), clock 38, endpoint 7196528495 + 10460353203 z. -/
def route742 : Chain :=
  ⟨⟨1701997997842, 2473901162496⟩, 38, [], 38⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701997997842 2473901162496 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 180353 (mod 262144): B = 1702026309394 (mod 2473901162496), clock 38, endpoint 2398882736 + 3486784401 z. -/
def route743 : Chain :=
  ⟨⟨1702026309394, 2473901162496⟩, 38, [], 38⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1702026309394 2473901162496 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 180720 (mod 262144): B = 1705489755922 (mod 2473901162496), clock 38, endpoint 7211292635 + 10460353203 z. -/
def route744 : Chain :=
  ⟨⟨1705489755922, 2473901162496⟩, 38, [], 38⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1705489755922 2473901162496 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 180944 (mod 262144): B = 1707603685138 (mod 2473901162496), clock 38, endpoint 2406743642 + 3486784401 z. -/
def route745 : Chain :=
  ⟨⟨1707603685138, 2473901162496⟩, 38, [], 38⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1707603685138 2473901162496 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 181277 (mod 262144): B = 1710746267410 (mod 2473901162496), clock 38, endpoint 2411172884 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨1710746267410, 2473901162496⟩, 38, [], 38⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1710746267410 2473901162496 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 182616 (mod 262144): B = 1723382656786 (mod 2473901162496), clock 38, endpoint 7286948876 + 10460353203 z. -/
def route747 : Chain :=
  ⟨⟨1723382656786, 2473901162496⟩, 38, [], 38⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1723382656786 2473901162496 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 182640 (mod 262144): B = 1723609149202 (mod 2473901162496), clock 38, endpoint 21863719649 + 31381059609 z. -/
def route748 : Chain :=
  ⟨⟨1723609149202, 2473901162496⟩, 38, [], 38⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1723609149202 2473901162496 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 184098 (mod 262144): B = 1737368563474 (mod 2473901162496), clock 38, endpoint 2448695081 + 3486784401 z. -/
def route749 : Chain :=
  ⟨⟨1737368563474, 2473901162496⟩, 38, [], 38⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737368563474 2473901162496 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 184759 (mod 262144): B = 1743606542098 (mod 2473901162496), clock 38, endpoint 7372461179 + 10460353203 z. -/
def route750 : Chain :=
  ⟨⟨1743606542098, 2473901162496⟩, 38, [], 38⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743606542098 2473901162496 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 184865 (mod 262144): B = 1744606883602 (mod 2473901162496), clock 38, endpoint 22130072714 + 31381059609 z. -/
def route751 : Chain :=
  ⟨⟨1744606883602, 2473901162496⟩, 38, [], 38⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744606883602 2473901162496 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 184942 (mod 262144): B = 1745333546770 (mod 2473901162496), clock 38, endpoint 22139290325 + 31381059609 z. -/
def route752 : Chain :=
  ⟨⟨1745333546770, 2473901162496⟩, 38, [], 38⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745333546770 2473901162496 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 184993 (mod 262144): B = 1745814843154 (mod 2473901162496), clock 38, endpoint 7381798499 + 10460353203 z. -/
def route753 : Chain :=
  ⟨⟨1745814843154, 2473901162496⟩, 38, [], 38⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745814843154 2473901162496 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 185142 (mod 262144): B = 1747220983570 (mod 2473901162496), clock 38, endpoint 7387744058 + 10460353203 z. -/
def route754 : Chain :=
  ⟨⟨1747220983570, 2473901162496⟩, 38, [], 38⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747220983570 2473901162496 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 185180 (mod 262144): B = 1747579596562 (mod 2473901162496), clock 38, endpoint 2463086792 + 3486784401 z. -/
def route755 : Chain :=
  ⟨⟨1747579596562, 2473901162496⟩, 38, [], 38⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747579596562 2473901162496 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 185501 (mod 262144): B = 1750608932626 (mod 2473901162496), clock 38, endpoint 822452141 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨1750608932626, 2473901162496⟩, 38, [], 38⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750608932626 2473901162496 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 185769 (mod 262144): B = 1753138097938 (mod 2473901162496), clock 38, endpoint 823640366 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨1753138097938, 2473901162496⟩, 38, [], 38⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753138097938 2473901162496 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 186141 (mod 262144): B = 1756648730386 (mod 2473901162496), clock 38, endpoint 7427607236 + 10460353203 z. -/
def route758 : Chain :=
  ⟨⟨1756648730386, 2473901162496⟩, 38, [], 38⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1756648730386 2473901162496 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 186473 (mod 262144): B = 1759781875474 (mod 2473901162496), clock 38, endpoint 826761674 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨1759781875474, 2473901162496⟩, 38, [], 38⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759781875474 2473901162496 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 187113 (mod 262144): B = 1765821673234 (mod 2473901162496), clock 38, endpoint 22399179095 + 31381059609 z. -/
def route760 : Chain :=
  ⟨⟨1765821673234, 2473901162496⟩, 38, [], 38⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765821673234 2473901162496 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 187515 (mod 262144): B = 1769615421202 (mod 2473901162496), clock 38, endpoint 7482434069 + 10460353203 z. -/
def route761 : Chain :=
  ⟨⟨1769615421202, 2473901162496⟩, 38, [], 38⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769615421202 2473901162496 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 187817 (mod 262144): B = 1772465450770 (mod 2473901162496), clock 38, endpoint 2498161601 + 3486784401 z. -/
def route762 : Chain :=
  ⟨⟨1772465450770, 2473901162496⟩, 38, [], 38⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1772465450770 2473901162496 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 188001 (mod 262144): B = 1774201892626 (mod 2473901162496), clock 38, endpoint 2500608989 + 3486784401 z. -/
def route763 : Chain :=
  ⟨⟨1774201892626, 2473901162496⟩, 38, [], 38⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774201892626 2473901162496 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 188014 (mod 262144): B = 1774324576018 (mod 2473901162496), clock 38, endpoint 22507037117 + 31381059609 z. -/
def route764 : Chain :=
  ⟨⟨1774324576018, 2473901162496⟩, 38, [], 38⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774324576018 2473901162496 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 189149 (mod 262144): B = 1785035779858 (mod 2473901162496), clock 38, endpoint 2515878569 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨1785035779858, 2473901162496⟩, 38, [], 38⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1785035779858 2473901162496 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 189473 (mod 262144): B = 1788093427474 (mod 2473901162496), clock 38, endpoint 22681692902 + 31381059609 z. -/
def route766 : Chain :=
  ⟨⟨1788093427474, 2473901162496⟩, 38, [], 38⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788093427474 2473901162496 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 189513 (mod 262144): B = 1788470914834 (mod 2473901162496), clock 38, endpoint 7562160425 + 10460353203 z. -/
def route767 : Chain :=
  ⟨⟨1788470914834, 2473901162496⟩, 38, [], 38⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788470914834 2473901162496 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 189629 (mod 262144): B = 1789565628178 (mod 2473901162496), clock 38, endpoint 2522263061 + 3486784401 z. -/
def route768 : Chain :=
  ⟨⟨1789565628178, 2473901162496⟩, 38, [], 38⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789565628178 2473901162496 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 189661 (mod 262144): B = 1789867618066 (mod 2473901162496), clock 38, endpoint 7568066081 + 10460353203 z. -/
def route769 : Chain :=
  ⟨⟨1789867618066, 2473901162496⟩, 38, [], 38⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789867618066 2473901162496 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 189786 (mod 262144): B = 1791047266066 (mod 2473901162496), clock 38, endpoint 2524351322 + 3486784401 z. -/
def route770 : Chain :=
  ⟨⟨1791047266066, 2473901162496⟩, 38, [], 38⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791047266066 2473901162496 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 189858 (mod 262144): B = 1791726743314 (mod 2473901162496), clock 38, endpoint 7575926987 + 10460353203 z. -/
def route771 : Chain :=
  ⟨⟨1791726743314, 2473901162496⟩, 38, [], 38⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791726743314 2473901162496 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 190151 (mod 262144): B = 1794491838226 (mod 2473901162496), clock 38, endpoint 7587618590 + 10460353203 z. -/
def route772 : Chain :=
  ⟨⟨1794491838226, 2473901162496⟩, 38, [], 38⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1794491838226 2473901162496 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 190397 (mod 262144): B = 1796813385490 (mod 2473901162496), clock 38, endpoint 2532478250 + 3486784401 z. -/
def route773 : Chain :=
  ⟨⟨1796813385490, 2473901162496⟩, 38, [], 38⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1796813385490 2473901162496 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 190652 (mod 262144): B = 1799219867410 (mod 2473901162496), clock 38, endpoint 22822830098 + 31381059609 z. -/
def route774 : Chain :=
  ⟨⟨1799219867410, 2473901162496⟩, 38, [], 38⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799219867410 2473901162496 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 191449 (mod 262144): B = 1806741303058 (mod 2473901162496), clock 38, endpoint 848823644 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨1806741303058, 2473901162496⟩, 38, [], 38⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1806741303058 2473901162496 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 191599 (mod 262144): B = 1808156880658 (mod 2473901162496), clock 38, endpoint 22936194758 + 31381059609 z. -/
def route776 : Chain :=
  ⟨⟨1808156880658, 2473901162496⟩, 38, [], 38⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808156880658 2473901162496 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 192223 (mod 262144): B = 1814045683474 (mod 2473901162496), clock 38, endpoint 7670297774 + 10460353203 z. -/
def route777 : Chain :=
  ⟨⟨1814045683474, 2473901162496⟩, 38, [], 38⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814045683474 2473901162496 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 192235 (mod 262144): B = 1814158929682 (mod 2473901162496), clock 38, endpoint 7670776610 + 10460353203 z. -/
def route778 : Chain :=
  ⟨⟨1814158929682, 2473901162496⟩, 38, [], 38⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814158929682 2473901162496 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 192385 (mod 262144): B = 1815574507282 (mod 2473901162496), clock 38, endpoint 2558920691 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨1815574507282, 2473901162496⟩, 38, [], 38⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815574507282 2473901162496 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 192829 (mod 262144): B = 1819764616978 (mod 2473901162496), clock 38, endpoint 2564826347 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨1819764616978, 2473901162496⟩, 38, [], 38⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1819764616978 2473901162496 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 192861 (mod 262144): B = 1820066606866 (mod 2473901162496), clock 38, endpoint 7695755939 + 10460353203 z. -/
def route781 : Chain :=
  ⟨⟨1820066606866, 2473901162496⟩, 38, [], 38⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820066606866 2473901162496 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 193092 (mod 262144): B = 1822246596370 (mod 2473901162496), clock 38, endpoint 7704973550 + 10460353203 z. -/
def route782 : Chain :=
  ⟨⟨1822246596370, 2473901162496⟩, 38, [], 38⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822246596370 2473901162496 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 193194 (mod 262144): B = 1823209189138 (mod 2473901162496), clock 38, endpoint 7709043665 + 10460353203 z. -/
def route783 : Chain :=
  ⟨⟨1823209189138, 2473901162496⟩, 38, [], 38⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823209189138 2473901162496 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 193744 (mod 262144): B = 1828399640338 (mod 2473901162496), clock 38, endpoint 23192971076 + 31381059609 z. -/
def route784 : Chain :=
  ⟨⟨1828399640338, 2473901162496⟩, 38, [], 38⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1828399640338 2473901162496 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 194558 (mod 262144): B = 1836081508114 (mod 2473901162496), clock 38, endpoint 23290414400 + 31381059609 z. -/
def route785 : Chain :=
  ⟨⟨1836081508114, 2473901162496⟩, 38, [], 38⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1836081508114 2473901162496 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 194812 (mod 262144): B = 1838478552850 (mod 2473901162496), clock 38, endpoint 23320820546 + 31381059609 z. -/
def route786 : Chain :=
  ⟨⟨1838478552850, 2473901162496⟩, 38, [], 38⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1838478552850 2473901162496 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 195055 (mod 262144): B = 1840771788562 (mod 2473901162496), clock 38, endpoint 864811478 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨1840771788562, 2473901162496⟩, 38, [], 38⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1840771788562 2473901162496 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 195120 (mod 262144): B = 1841385205522 (mod 2473901162496), clock 38, endpoint 23357690993 + 31381059609 z. -/
def route788 : Chain :=
  ⟨⟨1841385205522, 2473901162496⟩, 38, [], 38⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841385205522 2473901162496 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 195444 (mod 262144): B = 1844442853138 (mod 2473901162496), clock 38, endpoint 23396476787 + 31381059609 z. -/
def route789 : Chain :=
  ⟨⟨1844442853138, 2473901162496⟩, 38, [], 38⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844442853138 2473901162496 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 195641 (mod 262144): B = 1846301978386 (mod 2473901162496), clock 38, endpoint 2602228835 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨1846301978386, 2473901162496⟩, 38, [], 38⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1846301978386 2473901162496 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 195655 (mod 262144): B = 1846434098962 (mod 2473901162496), clock 38, endpoint 7807245146 + 10460353203 z. -/
def route791 : Chain :=
  ⟨⟨1846434098962, 2473901162496⟩, 38, [], 38⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1846434098962 2473901162496 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 196306 (mod 262144): B = 1852577705746 (mod 2473901162496), clock 38, endpoint 23499666155 + 31381059609 z. -/
def route792 : Chain :=
  ⟨⟨1852577705746, 2473901162496⟩, 38, [], 38⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852577705746 2473901162496 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 196718 (mod 262144): B = 1856465825554 (mod 2473901162496), clock 38, endpoint 23548986362 + 31381059609 z. -/
def route793 : Chain :=
  ⟨⟨1856465825554, 2473901162496⟩, 38, [], 38⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1856465825554 2473901162496 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 196736 (mod 262144): B = 1856635694866 (mod 2473901162496), clock 38, endpoint 70653423386 + 94143178827 z. -/
def route794 : Chain :=
  ⟨⟨1856635694866, 2473901162496⟩, 38, [], 38⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1856635694866 2473901162496 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 196824 (mod 262144): B = 1857466167058 (mod 2473901162496), clock 38, endpoint 23561675543 + 31381059609 z. -/
def route795 : Chain :=
  ⟨⟨1857466167058, 2473901162496⟩, 38, [], 38⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1857466167058 2473901162496 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 196843 (mod 262144): B = 1857645473554 (mod 2473901162496), clock 38, endpoint 2618216669 + 3486784401 z. -/
def route796 : Chain :=
  ⟨⟨1857645473554, 2473901162496⟩, 38, [], 38⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1857645473554 2473901162496 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 197026 (mod 262144): B = 1859372478226 (mod 2473901162496), clock 38, endpoint 7861952270 + 10460353203 z. -/
def route797 : Chain :=
  ⟨⟨1859372478226, 2473901162496⟩, 38, [], 38⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1859372478226 2473901162496 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 197052 (mod 262144): B = 1859617845010 (mod 2473901162496), clock 38, endpoint 23588969249 + 31381059609 z. -/
def route798 : Chain :=
  ⟨⟨1859617845010, 2473901162496⟩, 38, [], 38⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1859617845010 2473901162496 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 197103 (mod 262144): B = 1860099141394 (mod 2473901162496), clock 38, endpoint 2621674937 + 3486784401 z. -/
def route799 : Chain :=
  ⟨⟨1860099141394, 2473901162496⟩, 38, [], 38⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860099141394 2473901162496 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 197199 (mod 262144): B = 1861005111058 (mod 2473901162496), clock 38, endpoint 7868855504 + 10460353203 z. -/
def route800 : Chain :=
  ⟨⟨1861005111058, 2473901162496⟩, 38, [], 38⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861005111058 2473901162496 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 197473 (mod 262144): B = 1863590899474 (mod 2473901162496), clock 38, endpoint 7879788947 + 10460353203 z. -/
def route801 : Chain :=
  ⟨⟨1863590899474, 2473901162496⟩, 38, [], 38⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863590899474 2473901162496 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 197490 (mod 262144): B = 1863751331602 (mod 2473901162496), clock 38, endpoint 23641401899 + 31381059609 z. -/
def route802 : Chain :=
  ⟨⟨1863751331602, 2473901162496⟩, 38, [], 38⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863751331602 2473901162496 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 197598 (mod 262144): B = 1864770547474 (mod 2473901162496), clock 38, endpoint 23654330495 + 31381059609 z. -/
def route803 : Chain :=
  ⟨⟨1864770547474, 2473901162496⟩, 38, [], 38⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864770547474 2473901162496 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 198247 (mod 262144): B = 1870895279890 (mod 2473901162496), clock 38, endpoint 878963771 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨1870895279890, 2473901162496⟩, 38, [], 38⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1870895279890 2473901162496 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 198290 (mod 262144): B = 1871301078802 (mod 2473901162496), clock 38, endpoint 71211507878 + 94143178827 z. -/
def route805 : Chain :=
  ⟨⟨1871301078802, 2473901162496⟩, 38, [], 38⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1871301078802 2473901162496 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 198351 (mod 262144): B = 1871876747026 (mod 2473901162496), clock 38, endpoint 2638274618 + 3486784401 z. -/
def route806 : Chain :=
  ⟨⟨1871876747026, 2473901162496⟩, 38, [], 38⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1871876747026 2473901162496 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 198808 (mod 262144): B = 1876189540114 (mod 2473901162496), clock 38, endpoint 7933059560 + 10460353203 z. -/
def route807 : Chain :=
  ⟨⟨1876189540114, 2473901162496⟩, 38, [], 38⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876189540114 2473901162496 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 198849 (mod 262144): B = 1876576464658 (mod 2473901162496), clock 38, endpoint 7934695586 + 10460353203 z. -/
def route808 : Chain :=
  ⟨⟨1876576464658, 2473901162496⟩, 38, [], 38⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876576464658 2473901162496 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 198921 (mod 262144): B = 1877255941906 (mod 2473901162496), clock 38, endpoint 881952068 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨1877255941906, 2473901162496⟩, 38, [], 38⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1877255941906 2473901162496 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 199017 (mod 262144): B = 1878161911570 (mod 2473901162496), clock 38, endpoint 2647133102 + 3486784401 z. -/
def route810 : Chain :=
  ⟨⟨1878161911570, 2473901162496⟩, 38, [], 38⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878161911570 2473901162496 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 199423 (mod 262144): B = 1881993408274 (mod 2473901162496), clock 38, endpoint 23872799864 + 31381059609 z. -/
def route811 : Chain :=
  ⟨⟨1881993408274, 2473901162496⟩, 38, [], 38⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1881993408274 2473901162496 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 199442 (mod 262144): B = 1882172714770 (mod 2473901162496), clock 38, endpoint 2652786038 + 3486784401 z. -/
def route812 : Chain :=
  ⟨⟨1882172714770, 2473901162496⟩, 38, [], 38⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1882172714770 2473901162496 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 199849 (mod 262144): B = 1886013648658 (mod 2473901162496), clock 38, endpoint 2658199556 + 3486784401 z. -/
def route813 : Chain :=
  ⟨⟨1886013648658, 2473901162496⟩, 38, [], 38⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886013648658 2473901162496 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 199881 (mod 262144): B = 1886315638546 (mod 2473901162496), clock 38, endpoint 7975875566 + 10460353203 z. -/
def route814 : Chain :=
  ⟨⟨1886315638546, 2473901162496⟩, 38, [], 38⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886315638546 2473901162496 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 200192 (mod 262144): B = 1889250602770 (mod 2473901162496), clock 38, endpoint 71894568809 + 94143178827 z. -/
def route815 : Chain :=
  ⟨⟨1889250602770, 2473901162496⟩, 38, [], 38⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889250602770 2473901162496 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 200349 (mod 262144): B = 1890732240658 (mod 2473901162496), clock 38, endpoint 2664850070 + 3486784401 z. -/
def route816 : Chain :=
  ⟨⟨1890732240658, 2473901162496⟩, 38, [], 38⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890732240658 2473901162496 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 200410 (mod 262144): B = 1891307908882 (mod 2473901162496), clock 38, endpoint 888553811 + 1162261467 z. -/
def route817 : Chain :=
  ⟨⟨1891307908882, 2473901162496⟩, 38, [], 38⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891307908882 2473901162496 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 200855 (mod 262144): B = 1895507455762 (mod 2473901162496), clock 38, endpoint 8014741166 + 10460353203 z. -/
def route818 : Chain :=
  ⟨⟨1895507455762, 2473901162496⟩, 38, [], 38⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1895507455762 2473901162496 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 200914 (mod 262144): B = 1896064249618 (mod 2473901162496), clock 38, endpoint 24051286343 + 31381059609 z. -/
def route819 : Chain :=
  ⟨⟨1896064249618, 2473901162496⟩, 38, [], 38⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896064249618 2473901162496 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 201028 (mod 262144): B = 1897140088594 (mod 2473901162496), clock 38, endpoint 24064933196 + 31381059609 z. -/
def route820 : Chain :=
  ⟨⟨1897140088594, 2473901162496⟩, 38, [], 38⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897140088594 2473901162496 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 201040 (mod 262144): B = 1897253334802 (mod 2473901162496), clock 38, endpoint 8022123236 + 10460353203 z. -/
def route821 : Chain :=
  ⟨⟨1897253334802, 2473901162496⟩, 38, [], 38⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897253334802 2473901162496 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 201130 (mod 262144): B = 1898102681362 (mod 2473901162496), clock 38, endpoint 8025714515 + 10460353203 z. -/
def route822 : Chain :=
  ⟨⟨1898102681362, 2473901162496⟩, 38, [], 38⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898102681362 2473901162496 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 201176 (mod 262144): B = 1898536791826 (mod 2473901162496), clock 38, endpoint 8027550056 + 10460353203 z. -/
def route823 : Chain :=
  ⟨⟨1898536791826, 2473901162496⟩, 38, [], 38⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898536791826 2473901162496 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 201181 (mod 262144): B = 1898583977746 (mod 2473901162496), clock 38, endpoint 2675916524 + 3486784401 z. -/
def route824 : Chain :=
  ⟨⟨1898583977746, 2473901162496⟩, 38, [], 38⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898583977746 2473901162496 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 201276 (mod 262144): B = 1899480510226 (mod 2473901162496), clock 38, endpoint 24094621088 + 31381059609 z. -/
def route825 : Chain :=
  ⟨⟨1899480510226, 2473901162496⟩, 38, [], 38⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1899480510226 2473901162496 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 201584 (mod 262144): B = 1902387162898 (mod 2473901162496), clock 38, endpoint 24131491535 + 31381059609 z. -/
def route826 : Chain :=
  ⟨⟨1902387162898, 2473901162496⟩, 38, [], 38⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902387162898 2473901162496 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 202337 (mod 262144): B = 1909493362450 (mod 2473901162496), clock 38, endpoint 2691292511 + 3486784401 z. -/
def route827 : Chain :=
  ⟨⟨1909493362450, 2473901162496⟩, 38, [], 38⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1909493362450 2473901162496 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 202607 (mod 262144): B = 1912041402130 (mod 2473901162496), clock 38, endpoint 2694883790 + 3486784401 z. -/
def route828 : Chain :=
  ⟨⟨1912041402130, 2473901162496⟩, 38, [], 38⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1912041402130 2473901162496 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 202670 (mod 262144): B = 1912635944722 (mod 2473901162496), clock 38, endpoint 2695721753 + 3486784401 z. -/
def route829 : Chain :=
  ⟨⟨1912635944722, 2473901162496⟩, 38, [], 38⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1912635944722 2473901162496 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 203195 (mod 262144): B = 1917590466322 (mod 2473901162496), clock 38, endpoint 8108114375 + 10460353203 z. -/
def route830 : Chain :=
  ⟨⟨1917590466322, 2473901162496⟩, 38, [], 38⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917590466322 2473901162496 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 203993 (mod 262144): B = 1925121339154 (mod 2473901162496), clock 38, endpoint 2713319012 + 3486784401 z. -/
def route831 : Chain :=
  ⟨⟨1925121339154, 2473901162496⟩, 38, [], 38⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925121339154 2473901162496 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 204265 (mod 262144): B = 1927688253202 (mod 2473901162496), clock 38, endpoint 73357296050 + 94143178827 z. -/
def route832 : Chain :=
  ⟨⟨1927688253202, 2473901162496⟩, 38, [], 38⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1927688253202 2473901162496 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 204656 (mod 262144): B = 1931378192146 (mod 2473901162496), clock 38, endpoint 24499238327 + 31381059609 z. -/
def route833 : Chain :=
  ⟨⟨1931378192146, 2473901162496⟩, 38, [], 38⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931378192146 2473901162496 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 204714 (mod 262144): B = 1931925548818 (mod 2473901162496), clock 38, endpoint 2722909052 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨1931925548818, 2473901162496⟩, 38, [], 38⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931925548818 2473901162496 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 205296 (mod 262144): B = 1937417989906 (mod 2473901162496), clock 38, endpoint 24575852243 + 31381059609 z. -/
def route835 : Chain :=
  ⟨⟨1937417989906, 2473901162496⟩, 38, [], 38⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937417989906 2473901162496 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 205486 (mod 262144): B = 1939211054866 (mod 2473901162496), clock 38, endpoint 8199532334 + 10460353203 z. -/
def route836 : Chain :=
  ⟨⟨1939211054866, 2473901162496⟩, 38, [], 38⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939211054866 2473901162496 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 205902 (mod 262144): B = 1943136923410 (mod 2473901162496), clock 38, endpoint 8216132015 + 10460353203 z. -/
def route837 : Chain :=
  ⟨⟨1943136923410, 2473901162496⟩, 38, [], 38⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943136923410 2473901162496 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 206278 (mod 262144): B = 1946685304594 (mod 2473901162496), clock 38, endpoint 8231135573 + 10460353203 z. -/
def route838 : Chain :=
  ⟨⟨1946685304594, 2473901162496⟩, 38, [], 38⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1946685304594 2473901162496 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 206335 (mod 262144): B = 1947223224082 (mod 2473901162496), clock 38, endpoint 24700230146 + 31381059609 z. -/
def route839 : Chain :=
  ⟨⟨1947223224082, 2473901162496⟩, 38, [], 38⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947223224082 2473901162496 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 206443 (mod 262144): B = 1948242439954 (mod 2473901162496), clock 38, endpoint 24713158745 + 31381059609 z. -/
def route840 : Chain :=
  ⟨⟨1948242439954, 2473901162496⟩, 38, [], 38⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948242439954 2473901162496 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 206642 (mod 262144): B = 1950120439570 (mod 2473901162496), clock 38, endpoint 8245660295 + 10460353203 z. -/
def route841 : Chain :=
  ⟨⟨1950120439570, 2473901162496⟩, 38, [], 38⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1950120439570 2473901162496 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 206647 (mod 262144): B = 1950167625490 (mod 2473901162496), clock 38, endpoint 2748619937 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨1950167625490, 2473901162496⟩, 38, [], 38⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1950167625490 2473901162496 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 207268 (mod 262144): B = 1956028116754 (mod 2473901162496), clock 38, endpoint 24811918868 + 31381059609 z. -/
def route843 : Chain :=
  ⟨⟨1956028116754, 2473901162496⟩, 38, [], 38⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956028116754 2473901162496 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 207419 (mod 262144): B = 1957453131538 (mod 2473901162496), clock 38, endpoint 8276664989 + 10460353203 z. -/
def route844 : Chain :=
  ⟨⟨1957453131538, 2473901162496⟩, 38, [], 38⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957453131538 2473901162496 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 207721 (mod 262144): B = 1960303161106 (mod 2473901162496), clock 38, endpoint 2762905241 + 3486784401 z. -/
def route845 : Chain :=
  ⟨⟨1960303161106, 2473901162496⟩, 38, [], 38⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960303161106 2473901162496 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 208062 (mod 262144): B = 1963521240850 (mod 2473901162496), clock 38, endpoint 2767440890 + 3486784401 z. -/
def route846 : Chain :=
  ⟨⟨1963521240850, 2473901162496⟩, 38, [], 38⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1963521240850 2473901162496 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 208097 (mod 262144): B = 1963851542290 (mod 2473901162496), clock 38, endpoint 8303719277 + 10460353203 z. -/
def route847 : Chain :=
  ⟨⟨1963851542290, 2473901162496⟩, 38, [], 38⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1963851542290 2473901162496 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 208207 (mod 262144): B = 1964889632530 (mod 2473901162496), clock 38, endpoint 923123180 + 1162261467 z. -/
def route848 : Chain :=
  ⟨⟨1964889632530, 2473901162496⟩, 38, [], 38⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1964889632530 2473901162496 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 208689 (mod 262144): B = 1969438355218 (mod 2473901162496), clock 38, endpoint 925260212 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨1969438355218, 2473901162496⟩, 38, [], 38⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1969438355218 2473901162496 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 208802 (mod 262144): B = 1970504757010 (mod 2473901162496), clock 38, endpoint 2777283650 + 3486784401 z. -/
def route850 : Chain :=
  ⟨⟨1970504757010, 2473901162496⟩, 38, [], 38⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970504757010 2473901162496 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 208914 (mod 262144): B = 1971561721618 (mod 2473901162496), clock 38, endpoint 8336320094 + 10460353203 z. -/
def route851 : Chain :=
  ⟨⟨1971561721618, 2473901162496⟩, 38, [], 38⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971561721618 2473901162496 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 209486 (mod 262144): B = 1976959790866 (mod 2473901162496), clock 38, endpoint 25077433970 + 31381059609 z. -/
def route852 : Chain :=
  ⟨⟨1976959790866, 2473901162496⟩, 38, [], 38⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976959790866 2473901162496 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 209769 (mod 262144): B = 1979630513938 (mod 2473901162496), clock 38, endpoint 8370437231 + 10460353203 z. -/
def route853 : Chain :=
  ⟨⟨1979630513938, 2473901162496⟩, 38, [], 38⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979630513938 2473901162496 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 210030 (mod 262144): B = 1982093618962 (mod 2473901162496), clock 38, endpoint 8380851932 + 10460353203 z. -/
def route854 : Chain :=
  ⟨⟨1982093618962, 2473901162496⟩, 38, [], 38⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1982093618962 2473901162496 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 210125 (mod 262144): B = 1982990151442 (mod 2473901162496), clock 38, endpoint 2794880909 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨1982990151442, 2473901162496⟩, 38, [], 38⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1982990151442 2473901162496 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 210291 (mod 262144): B = 1984556723986 (mod 2473901162496), clock 38, endpoint 2797088879 + 3486784401 z. -/
def route856 : Chain :=
  ⟨⟨1984556723986, 2473901162496⟩, 38, [], 38⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984556723986 2473901162496 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 210312 (mod 262144): B = 1984754904850 (mod 2473901162496), clock 38, endpoint 25176313802 + 31381059609 z. -/
def route857 : Chain :=
  ⟨⟨1984754904850, 2473901162496⟩, 38, [], 38⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984754904850 2473901162496 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 210323 (mod 262144): B = 1984858713874 (mod 2473901162496), clock 38, endpoint 8392543535 + 10460353203 z. -/
def route858 : Chain :=
  ⟨⟨1984858713874, 2473901162496⟩, 38, [], 38⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1984858713874 2473901162496 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 210363 (mod 262144): B = 1985236201234 (mod 2473901162496), clock 38, endpoint 8394139658 + 10460353203 z. -/
def route859 : Chain :=
  ⟨⟨1985236201234, 2473901162496⟩, 38, [], 38⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985236201234 2473901162496 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 211618 (mod 262144): B = 1997079867154 (mod 2473901162496), clock 38, endpoint 8444218025 + 10460353203 z. -/
def route860 : Chain :=
  ⟨⟨1997079867154, 2473901162496⟩, 38, [], 38⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997079867154 2473901162496 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 211851 (mod 262144): B = 1999278731026 (mod 2473901162496), clock 38, endpoint 939279494 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨1999278731026, 2473901162496⟩, 38, [], 38⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999278731026 2473901162496 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 211947 (mod 262144): B = 2000184700690 (mod 2473901162496), clock 38, endpoint 2819115380 + 3486784401 z. -/
def route862 : Chain :=
  ⟨⟨2000184700690, 2473901162496⟩, 38, [], 38⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000184700690 2473901162496 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 211962 (mod 262144): B = 2000326258450 (mod 2473901162496), clock 38, endpoint 939771632 + 1162261467 z. -/
def route863 : Chain :=
  ⟨⟨2000326258450, 2473901162496⟩, 38, [], 38⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2000326258450 2473901162496 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 212138 (mod 262144): B = 2001987202834 (mod 2473901162496), clock 38, endpoint 940551959 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨2001987202834, 2473901162496⟩, 38, [], 38⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001987202834 2473901162496 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 212962 (mod 262144): B = 2009763442450 (mod 2473901162496), clock 38, endpoint 8497847765 + 10460353203 z. -/
def route865 : Chain :=
  ⟨⟨2009763442450, 2473901162496⟩, 38, [], 38⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2009763442450 2473901162496 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 213223 (mod 262144): B = 2012226547474 (mod 2473901162496), clock 38, endpoint 2836087490 + 3486784401 z. -/
def route866 : Chain :=
  ⟨⟨2012226547474, 2473901162496⟩, 38, [], 38⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012226547474 2473901162496 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 213778 (mod 262144): B = 2017464184594 (mod 2473901162496), clock 38, endpoint 2843469560 + 3486784401 z. -/
def route867 : Chain :=
  ⟨⟨2017464184594, 2473901162496⟩, 38, [], 38⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017464184594 2473901162496 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 214333 (mod 262144): B = 2022701821714 (mod 2473901162496), clock 38, endpoint 2850851630 + 3486784401 z. -/
def route868 : Chain :=
  ⟨⟨2022701821714, 2473901162496⟩, 38, [], 38⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022701821714 2473901162496 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 214439 (mod 262144): B = 2023702163218 (mod 2473901162496), clock 38, endpoint 8556784616 + 10460353203 z. -/
def route869 : Chain :=
  ⟨⟨2023702163218, 2473901162496⟩, 38, [], 38⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2023702163218 2473901162496 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 214659 (mod 262144): B = 2025778343698 (mod 2473901162496), clock 38, endpoint 25696689878 + 31381059609 z. -/
def route870 : Chain :=
  ⟨⟨2025778343698, 2473901162496⟩, 38, [], 38⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025778343698 2473901162496 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 215086 (mod 262144): B = 2029808021266 (mod 2473901162496), clock 38, endpoint 77243417174 + 94143178827 z. -/
def route871 : Chain :=
  ⟨⟨2029808021266, 2473901162496⟩, 38, [], 38⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029808021266 2473901162496 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 215265 (mod 262144): B = 2031497277202 (mod 2473901162496), clock 38, endpoint 8589744560 + 10460353203 z. -/
def route872 : Chain :=
  ⟨⟨2031497277202, 2473901162496⟩, 38, [], 38⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2031497277202 2473901162496 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 215663 (mod 262144): B = 2035253276434 (mod 2473901162496), clock 38, endpoint 956180666 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨2035253276434, 2473901162496⟩, 38, [], 38⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035253276434 2473901162496 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 215664 (mod 262144): B = 2035262713618 (mod 2473901162496), clock 38, endpoint 232352978996 + 282429536481 z. -/
def route874 : Chain :=
  ⟨⟨2035262713618, 2473901162496⟩, 38, [], 38⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035262713618 2473901162496 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 216048 (mod 262144): B = 2038886592274 (mod 2473901162496), clock 38, endpoint 8620988672 + 10460353203 z. -/
def route875 : Chain :=
  ⟨⟨2038886592274, 2473901162496⟩, 38, [], 38⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038886592274 2473901162496 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 216617 (mod 262144): B = 2044256349970 (mod 2473901162496), clock 38, endpoint 25931080577 + 31381059609 z. -/
def route876 : Chain :=
  ⟨⟨2044256349970, 2473901162496⟩, 38, [], 38⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044256349970 2473901162496 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 216927 (mod 262144): B = 2047181877010 (mod 2473901162496), clock 38, endpoint 8656063481 + 10460353203 z. -/
def route877 : Chain :=
  ⟨⟨2047181877010, 2473901162496⟩, 38, [], 38⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047181877010 2473901162496 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 216976 (mod 262144): B = 2047644299026 (mod 2473901162496), clock 38, endpoint 8658018731 + 10460353203 z. -/
def route878 : Chain :=
  ⟨⟨2047644299026, 2473901162496⟩, 38, [], 38⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047644299026 2473901162496 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 217010 (mod 262144): B = 2047965163282 (mod 2473901162496), clock 38, endpoint 8659375436 + 10460353203 z. -/
def route879 : Chain :=
  ⟨⟨2047965163282, 2473901162496⟩, 38, [], 38⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047965163282 2473901162496 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 217343 (mod 262144): B = 2051107745554 (mod 2473901162496), clock 38, endpoint 8672663162 + 10460353203 z. -/
def route880 : Chain :=
  ⟨⟨2051107745554, 2473901162496⟩, 38, [], 38⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2051107745554 2473901162496 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 217570 (mod 262144): B = 2053249986322 (mod 2473901162496), clock 38, endpoint 2893907054 + 3486784401 z. -/
def route881 : Chain :=
  ⟨⟨2053249986322, 2473901162496⟩, 38, [], 38⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053249986322 2473901162496 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 217719 (mod 262144): B = 2054656126738 (mod 2473901162496), clock 38, endpoint 8687666720 + 10460353203 z. -/
def route882 : Chain :=
  ⟨⟨2054656126738, 2473901162496⟩, 38, [], 38⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054656126738 2473901162496 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 217731 (mod 262144): B = 2054769372946 (mod 2473901162496), clock 38, endpoint 26064436670 + 31381059609 z. -/
def route883 : Chain :=
  ⟨⟨2054769372946, 2473901162496⟩, 38, [], 38⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054769372946 2473901162496 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 217787 (mod 262144): B = 2055297855250 (mod 2473901162496), clock 38, endpoint 8690380130 + 10460353203 z. -/
def route884 : Chain :=
  ⟨⟨2055297855250, 2473901162496⟩, 38, [], 38⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055297855250 2473901162496 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 218018 (mod 262144): B = 2057477844754 (mod 2473901162496), clock 38, endpoint 78296379671 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨2057477844754, 2473901162496⟩, 38, [], 38⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2057477844754 2473901162496 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 218159 (mod 262144): B = 2058808487698 (mod 2473901162496), clock 38, endpoint 967247120 + 1162261467 z. -/
def route886 : Chain :=
  ⟨⟨2058808487698, 2473901162496⟩, 38, [], 38⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058808487698 2473901162496 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 219094 (mod 262144): B = 2067632254738 (mod 2473901162496), clock 38, endpoint 8742533456 + 10460353203 z. -/
def route887 : Chain :=
  ⟨⟨2067632254738, 2473901162496⟩, 38, [], 38⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2067632254738 2473901162496 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 219248 (mod 262144): B = 2069085581074 (mod 2473901162496), clock 38, endpoint 78738106772 + 94143178827 z. -/
def route888 : Chain :=
  ⟨⟨2069085581074, 2473901162496⟩, 38, [], 38⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069085581074 2473901162496 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 219276 (mod 262144): B = 2069349822226 (mod 2473901162496), clock 38, endpoint 8749795817 + 10460353203 z. -/
def route889 : Chain :=
  ⟨⟨2069349822226, 2473901162496⟩, 38, [], 38⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069349822226 2473901162496 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 219350 (mod 262144): B = 2070048173842 (mod 2473901162496), clock 38, endpoint 8752748645 + 10460353203 z. -/
def route890 : Chain :=
  ⟨⟨2070048173842, 2473901162496⟩, 38, [], 38⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070048173842 2473901162496 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 219396 (mod 262144): B = 2070482284306 (mod 2473901162496), clock 38, endpoint 78791257676 + 94143178827 z. -/
def route891 : Chain :=
  ⟨⟨2070482284306, 2473901162496⟩, 38, [], 38⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070482284306 2473901162496 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 219831 (mod 262144): B = 2074587459346 (mod 2473901162496), clock 38, endpoint 8771942027 + 10460353203 z. -/
def route892 : Chain :=
  ⟨⟨2074587459346, 2473901162496⟩, 38, [], 38⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074587459346 2473901162496 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 220201 (mod 262144): B = 2078079217426 (mod 2473901162496), clock 38, endpoint 8786706167 + 10460353203 z. -/
def route893 : Chain :=
  ⟨⟨2078079217426, 2473901162496⟩, 38, [], 38⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078079217426 2473901162496 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 220594 (mod 262144): B = 2081788030738 (mod 2473901162496), clock 38, endpoint 26407164233 + 31381059609 z. -/
def route894 : Chain :=
  ⟨⟨2081788030738, 2473901162496⟩, 38, [], 38⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081788030738 2473901162496 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 221313 (mod 262144): B = 2088573366034 (mod 2473901162496), clock 38, endpoint 981230933 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨2088573366034, 2473901162496⟩, 38, [], 38⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2088573366034 2473901162496 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 221552 (mod 262144): B = 2090828853010 (mod 2473901162496), clock 38, endpoint 79565537054 + 94143178827 z. -/
def route896 : Chain :=
  ⟨⟨2090828853010, 2473901162496⟩, 38, [], 38⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090828853010 2473901162496 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 221602 (mod 262144): B = 2091300712210 (mod 2473901162496), clock 38, endpoint 26527831148 + 31381059609 z. -/
def route897 : Chain :=
  ⟨⟨2091300712210, 2473901162496⟩, 38, [], 38⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091300712210 2473901162496 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 221903 (mod 262144): B = 2094141304594 (mod 2473901162496), clock 38, endpoint 8854621211 + 10460353203 z. -/
def route898 : Chain :=
  ⟨⟨2094141304594, 2473901162496⟩, 38, [], 38⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094141304594 2473901162496 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 221955 (mod 262144): B = 2094632038162 (mod 2473901162496), clock 38, endpoint 8856696170 + 10460353203 z. -/
def route899 : Chain :=
  ⟨⟨2094632038162, 2473901162496⟩, 38, [], 38⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094632038162 2473901162496 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 221986 (mod 262144): B = 2094924590866 (mod 2473901162496), clock 38, endpoint 8857933166 + 10460353203 z. -/
def route900 : Chain :=
  ⟨⟨2094924590866, 2473901162496⟩, 38, [], 38⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094924590866 2473901162496 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 221991 (mod 262144): B = 2094971776786 (mod 2473901162496), clock 38, endpoint 2952710894 + 3486784401 z. -/
def route901 : Chain :=
  ⟨⟨2094971776786, 2473901162496⟩, 38, [], 38⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2094971776786 2473901162496 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 222194 (mod 262144): B = 2096887525138 (mod 2473901162496), clock 38, endpoint 26598699020 + 31381059609 z. -/
def route902 : Chain :=
  ⟨⟨2096887525138, 2473901162496⟩, 38, [], 38⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096887525138 2473901162496 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 222276 (mod 262144): B = 2097661374226 (mod 2473901162496), clock 38, endpoint 26608515176 + 31381059609 z. -/
def route903 : Chain :=
  ⟨⟨2097661374226, 2473901162496⟩, 38, [], 38⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2097661374226 2473901162496 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 222731 (mod 262144): B = 2101955292946 (mod 2473901162496), clock 38, endpoint 2962553654 + 3486784401 z. -/
def route904 : Chain :=
  ⟨⟨2101955292946, 2473901162496⟩, 38, [], 38⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101955292946 2473901162496 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 222852 (mod 262144): B = 2103097192210 (mod 2473901162496), clock 38, endpoint 80032403099 + 94143178827 z. -/
def route905 : Chain :=
  ⟨⟨2103097192210, 2473901162496⟩, 38, [], 38⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103097192210 2473901162496 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 222898 (mod 262144): B = 2103531302674 (mod 2473901162496), clock 38, endpoint 2964774926 + 3486784401 z. -/
def route906 : Chain :=
  ⟨⟨2103531302674, 2473901162496⟩, 38, [], 38⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103531302674 2473901162496 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 223471 (mod 262144): B = 2108938809106 (mod 2473901162496), clock 38, endpoint 2972396414 + 3486784401 z. -/
def route907 : Chain :=
  ⟨⟨2108938809106, 2473901162496⟩, 38, [], 38⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108938809106 2473901162496 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 224238 (mod 262144): B = 2116177129234 (mod 2473901162496), clock 38, endpoint 26843384711 + 31381059609 z. -/
def route908 : Chain :=
  ⟨⟨2116177129234, 2473901162496⟩, 38, [], 38⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2116177129234 2473901162496 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 224363 (mod 262144): B = 2117356777234 (mod 2473901162496), clock 38, endpoint 8952782789 + 10460353203 z. -/
def route909 : Chain :=
  ⟨⟨2117356777234, 2473901162496⟩, 38, [], 38⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117356777234 2473901162496 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 224479 (mod 262144): B = 2118451490578 (mod 2473901162496), clock 38, endpoint 2985803849 + 3486784401 z. -/
def route910 : Chain :=
  ⟨⟨2118451490578, 2473901162496⟩, 38, [], 38⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118451490578 2473901162496 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 224553 (mod 262144): B = 2119149842194 (mod 2473901162496), clock 38, endpoint 2986788125 + 3486784401 z. -/
def route911 : Chain :=
  ⟨⟨2119149842194, 2473901162496⟩, 38, [], 38⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119149842194 2473901162496 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 225210 (mod 262144): B = 2125350072082 (mod 2473901162496), clock 38, endpoint 2995526900 + 3486784401 z. -/
def route912 : Chain :=
  ⟨⟨2125350072082, 2473901162496⟩, 38, [], 38⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125350072082 2473901162496 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 225327 (mod 262144): B = 2126454222610 (mod 2473901162496), clock 38, endpoint 333009236 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨2126454222610, 2473901162496⟩, 38, [], 38⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126454222610 2473901162496 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 225394 (mod 262144): B = 2127086513938 (mod 2473901162496), clock 38, endpoint 242835917348 + 282429536481 z. -/
def route914 : Chain :=
  ⟨⟨2127086513938, 2473901162496⟩, 38, [], 38⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127086513938 2473901162496 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 225501 (mod 262144): B = 2128096292626 (mod 2473901162496), clock 38, endpoint 8998192496 + 10460353203 z. -/
def route915 : Chain :=
  ⟨⟨2128096292626, 2473901162496⟩, 38, [], 38⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128096292626 2473901162496 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 225570 (mod 262144): B = 2128747458322 (mod 2473901162496), clock 38, endpoint 27002837423 + 31381059609 z. -/
def route916 : Chain :=
  ⟨⟨2128747458322, 2473901162496⟩, 38, [], 38⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128747458322 2473901162496 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 225892 (mod 262144): B = 2131786231570 (mod 2473901162496), clock 38, endpoint 9013794599 + 10460353203 z. -/
def route917 : Chain :=
  ⟨⟨2131786231570, 2473901162496⟩, 38, [], 38⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131786231570 2473901162496 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 226259 (mod 262144): B = 2135249678098 (mod 2473901162496), clock 38, endpoint 9028439030 + 10460353203 z. -/
def route918 : Chain :=
  ⟨⟨2135249678098, 2473901162496⟩, 38, [], 38⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135249678098 2473901162496 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 226262 (mod 262144): B = 2135277989650 (mod 2473901162496), clock 38, endpoint 9028558739 + 10460353203 z. -/
def route919 : Chain :=
  ⟨⟨2135277989650, 2473901162496⟩, 38, [], 38⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135277989650 2473901162496 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 226281 (mod 262144): B = 2135457296146 (mod 2473901162496), clock 38, endpoint 1003257434 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨2135457296146, 2473901162496⟩, 38, [], 38⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135457296146 2473901162496 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 227041 (mod 262144): B = 2142629555986 (mod 2473901162496), clock 38, endpoint 3019881080 + 3486784401 z. -/
def route921 : Chain :=
  ⟨⟨2142629555986, 2473901162496⟩, 38, [], 38⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142629555986 2473901162496 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 227316 (mod 262144): B = 2145224781586 (mod 2473901162496), clock 38, endpoint 27211849757 + 31381059609 z. -/
def route922 : Chain :=
  ⟨⟨2145224781586, 2473901162496⟩, 38, [], 38⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2145224781586 2473901162496 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 227517 (mod 262144): B = 2147121655570 (mod 2473901162496), clock 38, endpoint 9078637106 + 10460353203 z. -/
def route923 : Chain :=
  ⟨⟨2147121655570, 2473901162496⟩, 38, [], 38⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147121655570 2473901162496 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 228253 (mod 262144): B = 2154067422994 (mod 2473901162496), clock 38, endpoint 3036001925 + 3486784401 z. -/
def route924 : Chain :=
  ⟨⟨2154067422994, 2473901162496⟩, 38, [], 38⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154067422994 2473901162496 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 228528 (mod 262144): B = 2156662648594 (mod 2473901162496), clock 38, endpoint 9118979120 + 10460353203 z. -/
def route925 : Chain :=
  ⟨⟨2156662648594, 2473901162496⟩, 38, [], 38⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156662648594 2473901162496 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 228701 (mod 262144): B = 2158295281426 (mod 2473901162496), clock 38, endpoint 9125882354 + 10460353203 z. -/
def route926 : Chain :=
  ⟨⟨2158295281426, 2473901162496⟩, 38, [], 38⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2158295281426 2473901162496 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 228752 (mod 262144): B = 2158776577810 (mod 2473901162496), clock 38, endpoint 3042639137 + 3486784401 z. -/
def route927 : Chain :=
  ⟨⟨2158776577810, 2473901162496⟩, 38, [], 38⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2158776577810 2473901162496 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 228777 (mod 262144): B = 2159012507410 (mod 2473901162496), clock 38, endpoint 1014323888 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨2159012507410, 2473901162496⟩, 38, [], 38⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159012507410 2473901162496 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 229034 (mod 262144): B = 2161437863698 (mod 2473901162496), clock 38, endpoint 9139170080 + 10460353203 z. -/
def route929 : Chain :=
  ⟨⟨2161437863698, 2473901162496⟩, 38, [], 38⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161437863698 2473901162496 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 229417 (mod 262144): B = 2165052305170 (mod 2473901162496), clock 38, endpoint 9154452959 + 10460353203 z. -/
def route930 : Chain :=
  ⟨⟨2165052305170, 2473901162496⟩, 38, [], 38⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2165052305170 2473901162496 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 229529 (mod 262144): B = 2166109269778 (mod 2473901162496), clock 38, endpoint 3052974035 + 3486784401 z. -/
def route931 : Chain :=
  ⟨⟨2166109269778, 2473901162496⟩, 38, [], 38⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2166109269778 2473901162496 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 229857 (mod 262144): B = 2169204666130 (mod 2473901162496), clock 38, endpoint 9172010315 + 10460353203 z. -/
def route932 : Chain :=
  ⟨⟨2169204666130, 2473901162496⟩, 38, [], 38⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2169204666130 2473901162496 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 230090 (mod 262144): B = 2171403530002 (mod 2473901162496), clock 38, endpoint 1020145304 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨2171403530002, 2473901162496⟩, 38, [], 38⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171403530002 2473901162496 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 230109 (mod 262144): B = 2171582836498 (mod 2473901162496), clock 38, endpoint 1020229544 + 1162261467 z. -/
def route934 : Chain :=
  ⟨⟨2171582836498, 2473901162496⟩, 38, [], 38⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171582836498 2473901162496 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 230186 (mod 262144): B = 2172309499666 (mod 2473901162496), clock 38, endpoint 3061712810 + 3486784401 z. -/
def route935 : Chain :=
  ⟨⟨2172309499666, 2473901162496⟩, 38, [], 38⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172309499666 2473901162496 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 230546 (mod 262144): B = 2175706885906 (mod 2473901162496), clock 38, endpoint 27598510613 + 31381059609 z. -/
def route936 : Chain :=
  ⟨⟨2175706885906, 2473901162496⟩, 38, [], 38⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175706885906 2473901162496 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 230639 (mod 262144): B = 2176584544018 (mod 2473901162496), clock 38, endpoint 3067738175 + 3486784401 z. -/
def route937 : Chain :=
  ⟨⟨2176584544018, 2473901162496⟩, 38, [], 38⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176584544018 2473901162496 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 231074 (mod 262144): B = 2180689719058 (mod 2473901162496), clock 38, endpoint 3073524122 + 3486784401 z. -/
def route938 : Chain :=
  ⟨⟨2180689719058, 2473901162496⟩, 38, [], 38⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180689719058 2473901162496 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 231147 (mod 262144): B = 2181378633490 (mod 2473901162496), clock 38, endpoint 27670455866 + 31381059609 z. -/
def route939 : Chain :=
  ⟨⟨2181378633490, 2473901162496⟩, 38, [], 38⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181378633490 2473901162496 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 231906 (mod 262144): B = 2188541456146 (mod 2473901162496), clock 38, endpoint 3084590576 + 3486784401 z. -/
def route940 : Chain :=
  ⟨⟨2188541456146, 2473901162496⟩, 38, [], 38⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188541456146 2473901162496 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 232905 (mod 262144): B = 2197969202962 (mod 2473901162496), clock 38, endpoint 3097878302 + 3486784401 z. -/
def route941 : Chain :=
  ⟨⟨2197969202962, 2473901162496⟩, 38, [], 38⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2197969202962 2473901162496 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 232912 (mod 262144): B = 2198035263250 (mod 2473901162496), clock 38, endpoint 9293914226 + 10460353203 z. -/
def route942 : Chain :=
  ⟨⟨2198035263250, 2473901162496⟩, 38, [], 38⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198035263250 2473901162496 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 233060 (mod 262144): B = 2199431966482 (mod 2473901162496), clock 38, endpoint 9299819882 + 10460353203 z. -/
def route943 : Chain :=
  ⟨⟨2199431966482, 2473901162496⟩, 38, [], 38⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199431966482 2473901162496 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 233168 (mod 262144): B = 2200451182354 (mod 2473901162496), clock 38, endpoint 9304129415 + 10460353203 z. -/
def route944 : Chain :=
  ⟨⟨2200451182354, 2473901162496⟩, 38, [], 38⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200451182354 2473901162496 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 233214 (mod 262144): B = 2200885292818 (mod 2473901162496), clock 38, endpoint 83753684606 + 94143178827 z. -/
def route945 : Chain :=
  ⟨⟨2200885292818, 2473901162496⟩, 38, [], 38⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200885292818 2473901162496 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 233432 (mod 262144): B = 2202942598930 (mod 2473901162496), clock 38, endpoint 3104887943 + 3486784401 z. -/
def route946 : Chain :=
  ⟨⟨2202942598930, 2473901162496⟩, 38, [], 38⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202942598930 2473901162496 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 233577 (mod 262144): B = 2204310990610 (mod 2473901162496), clock 38, endpoint 1035605531 + 1162261467 z. -/
def route947 : Chain :=
  ⟨⟨2204310990610, 2473901162496⟩, 38, [], 38⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2204310990610 2473901162496 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 234515 (mod 262144): B = 2213163069202 (mod 2473901162496), clock 38, endpoint 84220909778 + 94143178827 z. -/
def route948 : Chain :=
  ⟨⟨2213163069202, 2473901162496⟩, 38, [], 38⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2213163069202 2473901162496 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 234727 (mod 262144): B = 2215163752210 (mod 2473901162496), clock 38, endpoint 3122112773 + 3486784401 z. -/
def route949 : Chain :=
  ⟨⟨2215163752210, 2473901162496⟩, 38, [], 38⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215163752210 2473901162496 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 234733 (mod 262144): B = 2215220375314 (mod 2473901162496), clock 38, endpoint 1040730860 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨2215220375314, 2473901162496⟩, 38, [], 38⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215220375314 2473901162496 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 234939 (mod 262144): B = 2217164435218 (mod 2473901162496), clock 38, endpoint 28124393312 + 31381059609 z. -/
def route951 : Chain :=
  ⟨⟨2217164435218, 2473901162496⟩, 38, [], 38⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217164435218 2473901162496 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 235027 (mod 262144): B = 2217994907410 (mod 2473901162496), clock 38, endpoint 9378309242 + 10460353203 z. -/
def route952 : Chain :=
  ⟨⟨2217994907410, 2473901162496⟩, 38, [], 38⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217994907410 2473901162496 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 235030 (mod 262144): B = 2218023218962 (mod 2473901162496), clock 38, endpoint 9378428951 + 10460353203 z. -/
def route953 : Chain :=
  ⟨⟨2218023218962, 2473901162496⟩, 38, [], 38⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218023218962 2473901162496 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 235101 (mod 262144): B = 2218693259026 (mod 2473901162496), clock 38, endpoint 84431358632 + 94143178827 z. -/
def route954 : Chain :=
  ⟨⟨2218693259026, 2473901162496⟩, 38, [], 38⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218693259026 2473901162496 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 235184 (mod 262144): B = 2219476545298 (mod 2473901162496), clock 38, endpoint 84461166227 + 94143178827 z. -/
def route955 : Chain :=
  ⟨⟨2219476545298, 2473901162496⟩, 38, [], 38⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2219476545298 2473901162496 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 235453 (mod 262144): B = 2222015147794 (mod 2473901162496), clock 38, endpoint 9395307956 + 10460353203 z. -/
def route956 : Chain :=
  ⟨⟨2222015147794, 2473901162496⟩, 38, [], 38⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2222015147794 2473901162496 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 235499 (mod 262144): B = 2222449258258 (mod 2473901162496), clock 38, endpoint 9397143497 + 10460353203 z. -/
def route957 : Chain :=
  ⟨⟨2222449258258, 2473901162496⟩, 38, [], 38⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2222449258258 2473901162496 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 235567 (mod 262144): B = 2223090986770 (mod 2473901162496), clock 38, endpoint 1044428546 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨2223090986770, 2473901162496⟩, 38, [], 38⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223090986770 2473901162496 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 235631 (mod 262144): B = 2223694966546 (mod 2473901162496), clock 38, endpoint 348237434 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨2223694966546, 2473901162496⟩, 38, [], 38⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223694966546 2473901162496 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 236216 (mod 262144): B = 2229215719186 (mod 2473901162496), clock 38, endpoint 3141918002 + 3486784401 z. -/
def route960 : Chain :=
  ⟨⟨2229215719186, 2473901162496⟩, 38, [], 38⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229215719186 2473901162496 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 236257 (mod 262144): B = 2229602643730 (mod 2473901162496), clock 38, endpoint 84846510281 + 94143178827 z. -/
def route961 : Chain :=
  ⟨⟨2229602643730, 2473901162496⟩, 38, [], 38⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229602643730 2473901162496 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 236670 (mod 262144): B = 2233500200722 (mod 2473901162496), clock 38, endpoint 84994830029 + 94143178827 z. -/
def route962 : Chain :=
  ⟨⟨2233500200722, 2473901162496⟩, 38, [], 38⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233500200722 2473901162496 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 237296 (mod 262144): B = 2239407877906 (mod 2473901162496), clock 38, endpoint 9468849332 + 10460353203 z. -/
def route963 : Chain :=
  ⟨⟨2239407877906, 2473901162496⟩, 38, [], 38⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239407877906 2473901162496 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 237321 (mod 262144): B = 2239643807506 (mod 2473901162496), clock 38, endpoint 9469846910 + 10460353203 z. -/
def route964 : Chain :=
  ⟨⟨2239643807506, 2473901162496⟩, 38, [], 38⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239643807506 2473901162496 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 238063 (mod 262144): B = 2246646198034 (mod 2473901162496), clock 38, endpoint 1055495000 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨2246646198034, 2473901162496⟩, 38, [], 38⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246646198034 2473901162496 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 238482 (mod 262144): B = 2250600378130 (mod 2473901162496), clock 38, endpoint 3172058129 + 3486784401 z. -/
def route966 : Chain :=
  ⟨⟨2250600378130, 2473901162496⟩, 38, [], 38⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250600378130 2473901162496 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 238553 (mod 262144): B = 2251270418194 (mod 2473901162496), clock 38, endpoint 1057667501 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨2251270418194, 2473901162496⟩, 38, [], 38⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2251270418194 2473901162496 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 238608 (mod 262144): B = 2251789463314 (mod 2473901162496), clock 38, endpoint 28563606521 + 31381059609 z. -/
def route968 : Chain :=
  ⟨⟨2251789463314, 2473901162496⟩, 38, [], 38⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2251789463314 2473901162496 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 238708 (mod 262144): B = 2252733181714 (mod 2473901162496), clock 38, endpoint 9525192482 + 10460353203 z. -/
def route969 : Chain :=
  ⟨⟨2252733181714, 2473901162496⟩, 38, [], 38⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252733181714 2473901162496 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 239037 (mod 262144): B = 2255838015250 (mod 2473901162496), clock 38, endpoint 3179440199 + 3486784401 z. -/
def route970 : Chain :=
  ⟨⟨2255838015250, 2473901162496⟩, 38, [], 38⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255838015250 2473901162496 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 239547 (mod 262144): B = 2260650979090 (mod 2473901162496), clock 38, endpoint 28676013500 + 31381059609 z. -/
def route971 : Chain :=
  ⟨⟨2260650979090, 2473901162496⟩, 38, [], 38⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260650979090 2473901162496 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 239548 (mod 262144): B = 2260660416274 (mod 2473901162496), clock 38, endpoint 28676133209 + 31381059609 z. -/
def route972 : Chain :=
  ⟨⟨2260660416274, 2473901162496⟩, 38, [], 38⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260660416274 2473901162496 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 239710 (mod 262144): B = 2262189240082 (mod 2473901162496), clock 38, endpoint 9565175369 + 10460353203 z. -/
def route973 : Chain :=
  ⟨⟨2262189240082, 2473901162496⟩, 38, [], 38⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262189240082 2473901162496 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 239747 (mod 262144): B = 2262538415890 (mod 2473901162496), clock 38, endpoint 9566651783 + 10460353203 z. -/
def route974 : Chain :=
  ⟨⟨2262538415890, 2473901162496⟩, 38, [], 38⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262538415890 2473901162496 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 239841 (mod 262144): B = 2263425511186 (mod 2473901162496), clock 38, endpoint 28711208018 + 31381059609 z. -/
def route975 : Chain :=
  ⟨⟨2263425511186, 2473901162496⟩, 38, [], 38⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2263425511186 2473901162496 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 239859 (mod 262144): B = 2263595380498 (mod 2473901162496), clock 38, endpoint 9571120928 + 10460353203 z. -/
def route976 : Chain :=
  ⟨⟨2263595380498, 2473901162496⟩, 38, [], 38⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2263595380498 2473901162496 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 240042 (mod 262144): B = 2265322385170 (mod 2473901162496), clock 38, endpoint 1064269244 + 1162261467 z. -/
def route977 : Chain :=
  ⟨⟨2265322385170, 2473901162496⟩, 38, [], 38⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265322385170 2473901162496 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 240080 (mod 262144): B = 2265680998162 (mod 2473901162496), clock 38, endpoint 9579939509 + 10460353203 z. -/
def route978 : Chain :=
  ⟨⟨2265680998162, 2473901162496⟩, 38, [], 38⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265680998162 2473901162496 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 240193 (mod 262144): B = 2266747399954 (mod 2473901162496), clock 38, endpoint 3194816186 + 3486784401 z. -/
def route979 : Chain :=
  ⟨⟨2266747399954, 2473901162496⟩, 38, [], 38⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266747399954 2473901162496 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 240225 (mod 262144): B = 2267049389842 (mod 2473901162496), clock 38, endpoint 9585725456 + 10460353203 z. -/
def route980 : Chain :=
  ⟨⟨2267049389842, 2473901162496⟩, 38, [], 38⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267049389842 2473901162496 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 240336 (mod 262144): B = 2268096917266 (mod 2473901162496), clock 38, endpoint 9590154698 + 10460353203 z. -/
def route981 : Chain :=
  ⟨⟨2268096917266, 2473901162496⟩, 38, [], 38⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2268096917266 2473901162496 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 241552 (mod 262144): B = 2279572533010 (mod 2473901162496), clock 38, endpoint 28916030531 + 31381059609 z. -/
def route982 : Chain :=
  ⟨⟨2279572533010, 2473901162496⟩, 38, [], 38⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2279572533010 2473901162496 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 241742 (mod 262144): B = 2281365597970 (mod 2473901162496), clock 38, endpoint 9646258430 + 10460353203 z. -/
def route983 : Chain :=
  ⟨⟨2281365597970, 2473901162496⟩, 38, [], 38⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2281365597970 2473901162496 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 242198 (mod 262144): B = 2285668953874 (mod 2473901162496), clock 38, endpoint 9664454234 + 10460353203 z. -/
def route984 : Chain :=
  ⟨⟨2285668953874, 2473901162496⟩, 38, [], 38⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285668953874 2473901162496 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 242620 (mod 262144): B = 2289651445522 (mod 2473901162496), clock 38, endpoint 29043880001 + 31381059609 z. -/
def route985 : Chain :=
  ⟨⟨2289651445522, 2473901162496⟩, 38, [], 38⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2289651445522 2473901162496 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 242816 (mod 262144): B = 2291501133586 (mod 2473901162496), clock 38, endpoint 29067343013 + 31381059609 z. -/
def route986 : Chain :=
  ⟨⟨2291501133586, 2473901162496⟩, 38, [], 38⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2291501133586 2473901162496 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 242904 (mod 262144): B = 2292331605778 (mod 2473901162496), clock 38, endpoint 9692625809 + 10460353203 z. -/
def route987 : Chain :=
  ⟨⟨2292331605778, 2473901162496⟩, 38, [], 38⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292331605778 2473901162496 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 243625 (mod 262144): B = 2299135815442 (mod 2473901162496), clock 38, endpoint 3240465311 + 3486784401 z. -/
def route988 : Chain :=
  ⟨⟨2299135815442, 2473901162496⟩, 38, [], 38⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2299135815442 2473901162496 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 243809 (mod 262144): B = 2300872257298 (mod 2473901162496), clock 38, endpoint 29186214293 + 31381059609 z. -/
def route989 : Chain :=
  ⟨⟨2300872257298, 2473901162496⟩, 38, [], 38⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300872257298 2473901162496 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 244020 (mod 262144): B = 2302863503122 (mod 2473901162496), clock 38, endpoint 9737157647 + 10460353203 z. -/
def route990 : Chain :=
  ⟨⟨2302863503122, 2473901162496⟩, 38, [], 38⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302863503122 2473901162496 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 244212 (mod 262144): B = 2304675442450 (mod 2473901162496), clock 38, endpoint 87703371344 + 94143178827 z. -/
def route991 : Chain :=
  ⟨⟨2304675442450, 2473901162496⟩, 38, [], 38⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2304675442450 2473901162496 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 244463 (mod 262144): B = 2307044175634 (mod 2473901162496), clock 38, endpoint 1083870524 + 1162261467 z. -/
def route992 : Chain :=
  ⟨⟨2307044175634, 2473901162496⟩, 38, [], 38⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2307044175634 2473901162496 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 244503 (mod 262144): B = 2307421662994 (mod 2473901162496), clock 38, endpoint 3252143612 + 3486784401 z. -/
def route993 : Chain :=
  ⟨⟨2307421662994, 2473901162496⟩, 38, [], 38⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2307421662994 2473901162496 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 244635 (mod 262144): B = 2308667371282 (mod 2473901162496), clock 38, endpoint 29285094125 + 31381059609 z. -/
def route994 : Chain :=
  ⟨⟨2308667371282, 2473901162496⟩, 38, [], 38⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308667371282 2473901162496 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 244685 (mod 262144): B = 2309139230482 (mod 2473901162496), clock 38, endpoint 1084854800 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨2309139230482, 2473901162496⟩, 38, [], 38⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309139230482 2473901162496 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 244726 (mod 262144): B = 2309526155026 (mod 2473901162496), clock 38, endpoint 9765329222 + 10460353203 z. -/
def route996 : Chain :=
  ⟨⟨2309526155026, 2473901162496⟩, 38, [], 38⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309526155026 2473901162496 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 244873 (mod 262144): B = 2310913421074 (mod 2473901162496), clock 38, endpoint 3257064992 + 3486784401 z. -/
def route997 : Chain :=
  ⟨⟨2310913421074, 2473901162496⟩, 38, [], 38⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310913421074 2473901162496 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 245058 (mod 262144): B = 2312659300114 (mod 2473901162496), clock 38, endpoint 3259525682 + 3486784401 z. -/
def route998 : Chain :=
  ⟨⟨2312659300114, 2473901162496⟩, 38, [], 38⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312659300114 2473901162496 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 245405 (mod 262144): B = 2315934002962 (mod 2473901162496), clock 38, endpoint 9792423416 + 10460353203 z. -/
def route999 : Chain :=
  ⟨⟨2315934002962, 2473901162496⟩, 38, [], 38⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315934002962 2473901162496 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 245492 (mod 262144): B = 2316755037970 (mod 2473901162496), clock 38, endpoint 29387684945 + 31381059609 z. -/
def route1000 : Chain :=
  ⟨⟨2316755037970, 2473901162496⟩, 38, [], 38⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316755037970 2473901162496 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 245721 (mod 262144): B = 2318916153106 (mod 2473901162496), clock 38, endpoint 363149363 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨2318916153106, 2473901162496⟩, 38, [], 38⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2318916153106 2473901162496 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 246012 (mod 262144): B = 2321662373650 (mod 2473901162496), clock 38, endpoint 29449933751 + 31381059609 z. -/
def route1002 : Chain :=
  ⟨⟨2321662373650, 2473901162496⟩, 38, [], 38⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321662373650 2473901162496 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 246461 (mod 262144): B = 2325899669266 (mod 2473901162496), clock 38, endpoint 1092729008 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨2325899669266, 2473901162496⟩, 38, [], 38⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2325899669266 2473901162496 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 246607 (mod 262144): B = 2327277498130 (mod 2473901162496), clock 38, endpoint 9840386918 + 10460353203 z. -/
def route1004 : Chain :=
  ⟨⟨2327277498130, 2473901162496⟩, 38, [], 38⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327277498130 2473901162496 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 246656 (mod 262144): B = 2327739920146 (mod 2473901162496), clock 38, endpoint 9842342168 + 10460353203 z. -/
def route1005 : Chain :=
  ⟨⟨2327739920146, 2473901162496⟩, 38, [], 38⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327739920146 2473901162496 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 246727 (mod 262144): B = 2328409960210 (mod 2473901162496), clock 38, endpoint 9845175287 + 10460353203 z. -/
def route1006 : Chain :=
  ⟨⟨2328409960210, 2473901162496⟩, 38, [], 38⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328409960210 2473901162496 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 247467 (mod 262144): B = 2335393476370 (mod 2473901162496), clock 38, endpoint 9874703567 + 10460353203 z. -/
def route1007 : Chain :=
  ⟨⟨2335393476370, 2473901162496⟩, 38, [], 38⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335393476370 2473901162496 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 247655 (mod 262144): B = 2337167666962 (mod 2473901162496), clock 38, endpoint 1098022817 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨2337167666962, 2473901162496⟩, 38, [], 38⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337167666962 2473901162496 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 247768 (mod 262144): B = 2338234068754 (mod 2473901162496), clock 38, endpoint 3295571465 + 3486784401 z. -/
def route1009 : Chain :=
  ⟨⟨2338234068754, 2473901162496⟩, 38, [], 38⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338234068754 2473901162496 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 248434 (mod 262144): B = 2344519233298 (mod 2473901162496), clock 38, endpoint 3304429949 + 3486784401 z. -/
def route1010 : Chain :=
  ⟨⟨2344519233298, 2473901162496⟩, 38, [], 38⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344519233298 2473901162496 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 248564 (mod 262144): B = 2345746067218 (mod 2473901162496), clock 38, endpoint 29755431737 + 31381059609 z. -/
def route1011 : Chain :=
  ⟨⟨2345746067218, 2473901162496⟩, 38, [], 38⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2345746067218 2473901162496 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 248681 (mod 262144): B = 2346850217746 (mod 2473901162496), clock 38, endpoint 1102571768 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨2346850217746, 2473901162496⟩, 38, [], 38⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2346850217746 2473901162496 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 249313 (mod 262144): B = 2352814518034 (mod 2473901162496), clock 38, endpoint 3316121552 + 3486784401 z. -/
def route1013 : Chain :=
  ⟨⟨2352814518034, 2473901162496⟩, 38, [], 38⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352814518034 2473901162496 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 249439 (mod 262144): B = 2354003603218 (mod 2473901162496), clock 38, endpoint 1105932494 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨2354003603218, 2473901162496⟩, 38, [], 38⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354003603218 2473901162496 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 249566 (mod 262144): B = 2355202125586 (mod 2473901162496), clock 38, endpoint 29875380398 + 31381059609 z. -/
def route1015 : Chain :=
  ⟨⟨2355202125586, 2473901162496⟩, 38, [], 38⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2355202125586 2473901162496 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 249757 (mod 262144): B = 2357004627730 (mod 2473901162496), clock 38, endpoint 3322027208 + 3486784401 z. -/
def route1016 : Chain :=
  ⟨⟨2357004627730, 2473901162496⟩, 38, [], 38⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357004627730 2473901162496 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 250838 (mod 262144): B = 2367206223634 (mod 2473901162496), clock 38, endpoint 30027650555 + 31381059609 z. -/
def route1017 : Chain :=
  ⟨⟨2367206223634, 2473901162496⟩, 38, [], 38⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367206223634 2473901162496 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 251003 (mod 262144): B = 2368763358994 (mod 2473901162496), clock 38, endpoint 10015800860 + 10460353203 z. -/
def route1018 : Chain :=
  ⟨⟨2368763358994, 2473901162496⟩, 38, [], 38⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2368763358994 2473901162496 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 251250 (mod 262144): B = 2371094343442 (mod 2473901162496), clock 38, endpoint 10025656922 + 10460353203 z. -/
def route1019 : Chain :=
  ⟨⟨2371094343442, 2473901162496⟩, 38, [], 38⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2371094343442 2473901162496 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 251487 (mod 262144): B = 2373330956050 (mod 2473901162496), clock 38, endpoint 3345037985 + 3486784401 z. -/
def route1020 : Chain :=
  ⟨⟨2373330956050, 2473901162496⟩, 38, [], 38⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2373330956050 2473901162496 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 251666 (mod 262144): B = 2375020211986 (mod 2473901162496), clock 38, endpoint 10042256603 + 10460353203 z. -/
def route1021 : Chain :=
  ⟨⟨2375020211986, 2473901162496⟩, 38, [], 38⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375020211986 2473901162496 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 251874 (mod 262144): B = 2376983146258 (mod 2473901162496), clock 38, endpoint 30151669331 + 31381059609 z. -/
def route1022 : Chain :=
  ⟨⟨2376983146258, 2473901162496⟩, 38, [], 38⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2376983146258 2473901162496 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 252078 (mod 262144): B = 2378908331794 (mod 2473901162496), clock 38, endpoint 3352898891 + 3486784401 z. -/
def route1023 : Chain :=
  ⟨⟨2378908331794, 2473901162496⟩, 38, [], 38⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2378908331794 2473901162496 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 252189 (mod 262144): B = 2379955859218 (mod 2473901162496), clock 38, endpoint 3354375305 + 3486784401 z. -/
def route1024 : Chain :=
  ⟨⟨2379955859218, 2473901162496⟩, 38, [], 38⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379955859218 2473901162496 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 252957 (mod 262144): B = 2387203616530 (mod 2473901162496), clock 38, endpoint 3364590494 + 3486784401 z. -/
def route1025 : Chain :=
  ⟨⟨2387203616530, 2473901162496⟩, 38, [], 38⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2387203616530 2473901162496 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 253104 (mod 262144): B = 2388590882578 (mod 2473901162496), clock 38, endpoint 30298911698 + 31381059609 z. -/
def route1026 : Chain :=
  ⟨⟨2388590882578, 2473901162496⟩, 38, [], 38⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388590882578 2473901162496 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 253183 (mod 262144): B = 2389336420114 (mod 2473901162496), clock 38, endpoint 10102789577 + 10460353203 z. -/
def route1027 : Chain :=
  ⟨⟨2389336420114, 2473901162496⟩, 38, [], 38⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389336420114 2473901162496 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 253405 (mod 262144): B = 2391431474962 (mod 2473901162496), clock 38, endpoint 10111648061 + 10460353203 z. -/
def route1028 : Chain :=
  ⟨⟨2391431474962, 2473901162496⟩, 38, [], 38⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2391431474962 2473901162496 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 253571 (mod 262144): B = 2392998047506 (mod 2473901162496), clock 38, endpoint 91064447741 + 94143178827 z. -/
def route1029 : Chain :=
  ⟨⟨2392998047506, 2473901162496⟩, 38, [], 38⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392998047506 2473901162496 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 253738 (mod 262144): B = 2394574057234 (mod 2473901162496), clock 38, endpoint 10124935787 + 10460353203 z. -/
def route1030 : Chain :=
  ⟨⟨2394574057234, 2473901162496⟩, 38, [], 38⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394574057234 2473901162496 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 255250 (mod 262144): B = 2408843079442 (mod 2473901162496), clock 38, endpoint 30555807734 + 31381059609 z. -/
def route1031 : Chain :=
  ⟨⟨2408843079442, 2473901162496⟩, 38, [], 38⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2408843079442 2473901162496 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 255856 (mod 262144): B = 2414562012946 (mod 2473901162496), clock 38, endpoint 30628351532 + 31381059609 z. -/
def route1032 : Chain :=
  ⟨⟨2414562012946, 2473901162496⟩, 38, [], 38⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2414562012946 2473901162496 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 255961 (mod 262144): B = 2415552917266 (mod 2473901162496), clock 38, endpoint 1134848927 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨2415552917266, 2473901162496⟩, 38, [], 38⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415552917266 2473901162496 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 256198 (mod 262144): B = 2417789529874 (mod 2473901162496), clock 38, endpoint 10223097365 + 10460353203 z. -/
def route1034 : Chain :=
  ⟨⟨2417789529874, 2473901162496⟩, 38, [], 38⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2417789529874 2473901162496 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 257202 (mod 262144): B = 2427264462610 (mod 2473901162496), clock 38, endpoint 3421053353 + 3486784401 z. -/
def route1035 : Chain :=
  ⟨⟨2427264462610, 2473901162496⟩, 38, [], 38⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2427264462610 2473901162496 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 257387 (mod 262144): B = 2429010341650 (mod 2473901162496), clock 38, endpoint 3423514043 + 3486784401 z. -/
def route1036 : Chain :=
  ⟨⟨2429010341650, 2473901162496⟩, 38, [], 38⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429010341650 2473901162496 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 257636 (mod 262144): B = 2431360200466 (mod 2473901162496), clock 38, endpoint 30841433984 + 31381059609 z. -/
def route1037 : Chain :=
  ⟨⟨2431360200466, 2473901162496⟩, 38, [], 38⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431360200466 2473901162496 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 257826 (mod 262144): B = 2433153265426 (mod 2473901162496), clock 38, endpoint 10288059581 + 10460353203 z. -/
def route1038 : Chain :=
  ⟨⟨2433153265426, 2473901162496⟩, 38, [], 38⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2433153265426 2473901162496 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 258171 (mod 262144): B = 2436409093906 (mod 2473901162496), clock 38, endpoint 10301826143 + 10460353203 z. -/
def route1039 : Chain :=
  ⟨⟨2436409093906, 2473901162496⟩, 38, [], 38⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2436409093906 2473901162496 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 258358 (mod 262144): B = 2438173847314 (mod 2473901162496), clock 38, endpoint 3436429340 + 3486784401 z. -/
def route1040 : Chain :=
  ⟨⟨2438173847314, 2473901162496⟩, 38, [], 38⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438173847314 2473901162496 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 258432 (mod 262144): B = 2438872198930 (mod 2473901162496), clock 38, endpoint 3437413616 + 3486784401 z. -/
def route1041 : Chain :=
  ⟨⟨2438872198930, 2473901162496⟩, 38, [], 38⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438872198930 2473901162496 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 258704 (mod 262144): B = 2441439112978 (mod 2473901162496), clock 38, endpoint 30969283454 + 31381059609 z. -/
def route1042 : Chain :=
  ⟨⟨2441439112978, 2473901162496⟩, 38, [], 38⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441439112978 2473901162496 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 259024 (mod 262144): B = 2444459011858 (mod 2473901162496), clock 38, endpoint 3445287824 + 3486784401 z. -/
def route1043 : Chain :=
  ⟨⟨2444459011858, 2473901162496⟩, 38, [], 38⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444459011858 2473901162496 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 260199 (mod 262144): B = 2455547703058 (mod 2473901162496), clock 38, endpoint 3460916531 + 3486784401 z. -/
def route1044 : Chain :=
  ⟨⟨2455547703058, 2473901162496⟩, 38, [], 38⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2455547703058 2473901162496 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 260388 (mod 262144): B = 2457331330834 (mod 2473901162496), clock 38, endpoint 31170873818 + 31381059609 z. -/
def route1045 : Chain :=
  ⟨⟨2457331330834, 2473901162496⟩, 38, [], 38⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457331330834 2473901162496 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 260796 (mod 262144): B = 2461181701906 (mod 2473901162496), clock 38, endpoint 31219715189 + 31381059609 z. -/
def route1046 : Chain :=
  ⟨⟨2461181701906, 2473901162496⟩, 38, [], 38⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461181701906 2473901162496 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 260850 (mod 262144): B = 2461691309842 (mod 2473901162496), clock 38, endpoint 93678538466 + 94143178827 z. -/
def route1047 : Chain :=
  ⟨⟨2461691309842, 2473901162496⟩, 38, [], 38⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461691309842 2473901162496 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 261031 (mod 262144): B = 2463399440146 (mod 2473901162496), clock 38, endpoint 3471982985 + 3486784401 z. -/
def route1048 : Chain :=
  ⟨⟨2463399440146, 2473901162496⟩, 38, [], 38⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2463399440146 2473901162496 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 261166 (mod 262144): B = 2464673459986 (mod 2473901162496), clock 38, endpoint 31264007609 + 31381059609 z. -/
def route1049 : Chain :=
  ⟨⟨2464673459986, 2473901162496⟩, 38, [], 38⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2464673459986 2473901162496 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 261294 (mod 262144): B = 2465881419538 (mod 2473901162496), clock 38, endpoint 93837991178 + 94143178827 z. -/
def route1050 : Chain :=
  ⟨⟨2465881419538, 2473901162496⟩, 38, [], 38⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2465881419538 2473901162496 :=
  path (face J) hinv route1050 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth18
