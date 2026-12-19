import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12) depth 18: 1498 merged classes

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(UnifiedMergedRow12Depth17 and earlier batches); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 305, 600, 769, 822, 990, 1079, 1297, 1385, 1544, 1634, 1745, 2072, 2074, 2311, 2524, 2564, 2647, 3144, 3467, 3478, 3542, 3628, 3761, 4044, 4187, 4263, 4353, 4395, 4506, 4648, 5067, 5274, 5465, 5561, 5722, 6030, 6808, 6991, 7048, 7050, 7287, 7586, 7623, 7674, 7675, 7788, 7812, 7846, 7950, 7990, 8152, 8462, 8539, 8705, 8952, 9263, 9289, 9660, 9767, 9815, 10188, 10433, 10537, 10698, 10774, 10942, 10971, 11003, 11006, 11042, 11114, 11225, 11249, 11337, 11496, 11616, 11739, 12081, 12187, 12263, 12745, 12764, 12828, 12929, 13090, 13316, 13569, 13984, 13996, 14001, 14265, 14486, 14636, 14791, 15084, 15458, 15492, 15584, 15926, 16313, 16434, 16497, 16615, 16900, 17000, 17057, 17124, 17159, 17231, 17239, 17388, 17428, 17729, 17748, 17787, 17897, 17898, 17942, 18230, 18238, 18594, 18682, 18713, 18720, 18904, 19080, 19431, 19674, 19727, 19771, 19783, 20140, 20209, 20430, 20718, 21473, 21736, 21950, 22033, 22100, 22215, 22666, 22801, 23048, 23078, 23408, 23439, 23633, 23639, 23665, 23846, 23936, 24082, 24186, 24194, 24232, 24294, 24810, 24827, 24881, 24916, 25008, 25178, 25193, 25289, 25406, 25702, 25878, 25934, 26010, 26139, 26555, 26592, 26794, 26935, 27228, 27673, 27777, 27870, 28182, 28615, 28987, 29025, 29124, 29583, 29671, 29735, 29959, 30986, 31046, 31587, 31643, 31650, 32102, 32177, 32204, 32380, 32475, 32668, 32753, 32833, 32914, 33187, 33342, 33372, 33864, 33888, 34001, 34056, 34146, 34150, 34551, 34935, 35130, 35145, 35156, 35398, 35402, 35646, 35707, 36022, 36230, 36376, 36401, 36634, 36904, 37846, 38348, 38636, 39126, 39392, 39455, 39458, 39607, 39735, 39780, 40121, 40217, 40297, 40334, 40374, 40684, 40711, 41206, 41352, 41614, 41863, 42156, 42268, 42313, 42487, 42620, 42954, 43099, 43473, 43865, 44102, 44135, 44582, 45310, 45350, 46071, 46136, 46150, 46304, 46318, 46586, 46590, 46626, 46856, 47130, 47521, 47660, 47671, 47782, 48086, 48094, 48300, 48337, 48828, 48994, 49078, 49223, 49234, 49327, 49575, 49620, 49660, 49787, 49888, 50103, 50150, 50249, 50279, 50483, 50574, 50582, 50714, 51126, 51304, 51436, 51599, 51618, 51830, 52087, 52129, 52228, 52324, 52553, 52646, 52793, 53088, 53495, 53595, 53768, 53878, 54050, 54097, 54220, 54972, 55225, 55262, 55550, 55681, 55764, 55790, 55995, 56248, 56571, 56689, 56753, 57120, 57179, 57352, 57537, 57734, 57743, 57988, 58046, 58187, 58289, 58456, 58770, 59114, 59156, 59175, 59608, 59960, 60043, 60060, 60238, 60450, 60552, 60664, 60879, 61028, 61265, 61450, 61794, 62008, 62710, 62950, 63076, 63308, 63497, 63516, 63898, 63937, 64172, 64270, 64282, 64492, 64764, 65001, 65152, 65476, 65502, 65564, 65742, 65753, 65824, 65839, 65985, 66058, 66465, 67233, 67822, 67857, 67914, 68023, 68065, 68128, 68843, 68951, 69210, 69334, 69627, 69676, 69962, 70143, 70345, 70363, 70391, 70471, 70478, 70616, 70747, 70840, 70886, 71151, 71401, 71439, 71442, 71473, 71547, 71570, 71822, 72124, 72209, 72225, 72519, 72546, 72595, 72833, 73041, 73449, 73594, 73615, 73658, 73698, 73889, 73927, 74103, 74234, 74363, 74398, 74436, 74491, 74697, 75110, 75480, 75675, 75857, 75899, 76184, 76446, 76655, 76798, 76967, 77164, 77185, 77194, 77239, 77459, 77592, 77654, 77809, 78865, 79084, 79506, 79512, 79596, 79617, 79649, 79744, 79803, 79985, 80067, 80086, 80246, 80385, 80394, 80423, 80986, 81058, 81162, 81172, 81208, 81399, 81495, 81624, 81938, 81994, 82026, 82076, 82140, 82257, 82470, 82471, 82574, 83401, 83603, 83626, 83898, 84664, 84982, 85062, 85118, 85273, 85449, 85841, 86042, 86138, 86225, 86433, 86471, 86600, 86712, 86884, 86980, 87002, 87097, 87217, 87316, 87451, 87550, 87818, 88417, 88527, 88641, 89372, 89376, 89809, 89958, 90038, 90094, 90142, 90406, 90628, 90689, 90785, 90834, 90865, 90938, 91056, 91112, 91305, 91386, 91564, 91619, 91761, 91852, 92180, 92507, 92520, 92712, 92832, 92842, 92913, 93084, 93353, 93467, 93705, 93990, 94440, 94609, 94838, 94842, 95146, 95313, 95384, 95761, 96090, 96105, 96177, 96327, 96540, 96890, 97068, 97337, 97633, 98153, 98176, 98329, 98762, 98983, 99004, 99047, 99083, 99556, 99680, 99738, 99787, 99858, 100011, 100046, 100362, 100377, 100574, 101007, 101121, 101131, 101150, 101414, 101528, 101988, 102306, 102346, 102472, 102555, 102762, 102968, 103351, 103495, 103641, 103791, 104353, 104354, 104435, 104457, 104476, 104532, 104714, 104867, 105272, 105474, 105617, 105762, 106042, 106203, 106279, 106474, 106619, 106635, 106654, 106698, 106769, 106780, 106806, 106865, 106945, 107049, 107144, 107174, 107768, 107910, 109074, 109294, 109747, 109991, 110312, 110922, 110978, 111016, 111033, 111431, 111468, 111562, 111706, 111745, 112118, 112516, 112736, 112748, 112886, 113080, 113081, 113182, 113402, 113403, 113447, 113735, 114409, 114570, 114912, 114936, 115059, 115082, 115224, 115232, 116444, 116456, 116721, 116758, 117406, 117452, 117649, 117720, 117724, 117816, 118057, 118171, 118282, 118306, 118310, 118543, 118583, 119228, 119351, 119584, 119699, 119799, 120026, 120200, 120248, 120315, 120698, 120790, 121207, 121383, 121410, 121708, 121793, 122065, 122072, 122126, 122191, 122241, 122299, 122376, 123278, 123432, 123561, 123687, 124185, 124222, 124361, 124442, 124715, 124888, 125176, 125240, 125332, 125770, 125825, 126065, 126396, 126491, 126551, 126602, 126684, 126924, 127018, 127499, 127607, 127672, 128162, 128254, 129180, 129257, 129318, 129655, 130038, 130089, 130152, 130336, 130417, 130903, 130907, 130968, 131348, 131372, 131462, 131527, 131649, 131735, 131798, 131825, 131994, 132017, 132036, 132433, 133295, 133351, 133622, 133860, 134286, 134313, 134631, 135014, 135128, 135186, 135330, 135404, 135802, 135879, 136438, 136636, 136662, 136711, 136876, 137366, 138114, 138273, 138459, 138784, 138836, 138848, 138956, 139009, 139113, 139150, 139262, 139289, 139345, 139393, 139481, 139607, 139745, 139854, 140087, 140116, 140193, 140855, 140870, 141129, 141262, 141336, 141612, 141655, 141798, 141976, 142091, 142095, 142110, 142390, 142424, 142520, 142566, 142806, 142918, 142956, 143137, 143182, 143266, 143287, 143530, 143591, 144100, 144126, 144240, 144552, 144583, 144728, 144739, 144830, 144847, 144992, 145092, 145286, 145294, 145514, 145532, 145570, 145655, 145846, 145896, 146022, 146087, 146219, 146312, 146319, 146577, 146593, 146631, 147104, 147140, 147335, 147480, 147580, 147745, 147894, 147932, 148151, 149076, 149383, 150122, 150262, 150270, 150404, 150418, 150490, 150922, 151121, 151186, 151238, 151569, 152342, 152399, 152456, 153239, 153248, 153398, 153674, 153708, 154041, 154078, 154122, 154538, 154619, 155098, 155530, 155886, 155955, 156169, 156252, 156264, 156502, 156640, 156904, 156954, 156955, 157137, 157217, 157796, 158003, 158215, 158455, 158684, 158740, 158886, 159002, 159017, 159054, 159806, 159844, 159921, 160506, 160522, 161153, 161228, 161249, 161276, 161563, 162081, 162408, 162872, 163151, 163302, 163350, 163362, 163419, 163966, 164070, 164104, 164458, 164839, 165198, 165467, 165976, 166234, 166391, 166454, 166849, 166906, 167008, 167385, 167714, 167718, 168024, 168546, 168824, 168942, 168950, 168954, 169099, 169286, 169434, 169496, 170024, 170041, 170202, 170289, 170324, 170615, 170814, 170826, 170902, 170948, 171034, 171180, 171708, 171922, 172284, 172690, 172699, 173152, 173159, 173739, 173873, 173926, 174262, 174313, 174314, 174472, 174849, 175000, 175122, 175178, 175591, 175640, 175751, 175899, 175928, 176168, 176177, 176406, 176418, 176454, 176667, 176713, 176858, 177224, 177387, 177499, 177531, 177610, 177642, 177788, 177857, 177975, 177976, 178366, 178378, 178466, 178644, 178656, 178776, 178826, 178849, 178894, 178902, 179131, 179170, 179744, 179986, 180169, 180244, 180256, 180428, 180487, 180567, 180616, 180623, 181076, 181218, 181390, 181430, 181643, 181841, 182049, 182217, 183055, 183184, 183254, 183323, 183361, 183641, 183798, 183825, 183870, 183878, 184316, 184424, 184426, 184800, 184862, 185321, 185463, 185543, 185742, 185911, 185913, 186052, 186070, 186120, 186244, 186339, 186366, 186410, 186422, 186810, 187576, 187721, 187802, 188160, 188347, 188540, 188558, 188854, 188858, 188961, 189024, 189329, 189402, 189495, 189664, 189864, 189928, 190050, 190161, 190278, 190343, 190568, 190651, 190718, 190825, 191252, 191386, 191466, 191512, 191610, 191761, 191832, 192057, 192264, 192778, 193194, 193260, 193534, 193574, 193658, 193754, 194267, 194412, 194638, 195054, 195254, 195356, 195626, 195738, 195867, 196310, 196374, 196395, 196472, 196488, 196598, 196919, 197016, 197128, 197851, 198226, 198267, 198282, 198451, 198798, 198963, 199114, 199388, 199553, 199962, 199969, 200219, 200602, 200670, 200777, 200804, 200979, 201190, 201198, 201574, 201713, 201769, 201979, 202203, 202311, 202346, 202554, 202679, 203273, 203415, 203610, 203774, 203838, 204052, 204122, 204504, 204672, 204911, 205006, 205420, 205646, 205753, 205761, 206094, 206246, 206305, 206374, 206424, 206427, 206440, 206464, 206483, 206936, 207067, 207105, 207179, 207322, 207350, 207586, 207623, 208312, 208391, 208398, 208502, 208585, 209126, 209177, 209480, 209738, 209775, 209810, 209889, 209914, 210075, 210284, 210396, 210441, 210481, 210587, 210774, 210964, 210988, 211150, 211944, 212263, 212322, 212396, 212710, 213225, 213244, 213562, 213787, 213815, 214148, 214310, 214316, 214548, 214810, 214863, 215260, 215642, 215753, 215862, 215919, 215964, 216203, 216214, 216295, 216426, 216428, 216632, 216742, 216804, 216888, 216915, 216918, 217256, 217378, 217746, 217945, 218238, 218481, 218726, 218904, 219055, 219066, 219569, 219947, 220134, 220234, 220625, 220681, 220745, 221233, 221275, 221330, 221404, 221780, 221839, 222107, 222178, 222523, 222634, 223177, 223193, 223210, 223214, 223371, 223390, 223409, 223678, 223818, 224382, 224408, 224762, 224817, 224823, 225212, 225233, 225543, 225594, 225814, 226417, 226656, 226967, 227020, 227089, 227303, 228203, 228697, 228754, 228832, 229127, 229358, 229577, 229646, 229818, 230136, 230188, 230404, 230519, 230873, 230940, 231694, 231943, 232065, 232167, 232281, 232352, 232505, 232676, 232769, 232788, 232871, 233166, 233278, 233409, 233611, 233619, 233630, 233832, 234113, 234120, 234146, 234514, 234618, 234662, 234833, 235100, 235590, 235809, 235968, 236266, 236296, 236320, 236332, 236375, 237002, 237030, 237041, 237110, 237303, 237386, 237652, 237895, 238071, 238186, 238311, 238423, 238670, 238808, 238820, 239035, 239158, 239234, 239272, 239310, 239336, 239458, 239838, 239962, 240076, 240088, 240226, 240233, 240297, 240337, 240566, 240670, 240742, 240791, 240817, 240873, 241002, 241019, 241130, 241336, 241351, 241527, 241948, 242314, 242446, 242538, 242714, 243162, 243399, 243606, 243784, 243796, 243878, 244098, 244505, 244570, 245137, 245217, 245230, 245313, 245627, 245650, 245767, 245982, 246145, 246177, 246427, 246442, 246560, 246706, 246743, 247062, 247847, 248038, 248134, 248903, 249048, 249110, 249179, 249500, 249562, 249627, 250028, 250043, 250185, 250242, 250280, 250537, 250561, 251035, 251070, 252007, 252015, 252256, 252516, 252524, 252753, 252777, 252792, 253110, 254017, 254090, 254318, 254391, 254522, 254526, 255004, 255161, 255182, 255502, 255755, 255774, 255940, 255996, 256027, 256065, 256224, 256574, 256658, 256876, 257378, 257492, 257500, 257577, 258025, 258258, 258712, 258807, 258855, 259146, 259471, 259537, 259575, 259692, 259720, 259866, 259963, 260106, 260145, 260241, 260344, 260639, 260686, 260962, 261481, 261728, 261852, 261959, 261967 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 36, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1498/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from
mali's largest paid row-10 class `n = 5 (mod 8)` (further
depth-18 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 305 (mod 262144): B = 720269074 (mod 618475290624), clock 36, endpoint 12182006 + 10460353203 z. -/
def route0 : Chain :=
  ⟨⟨720269074, 618475290624⟩, 36, [], 36⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720269074 618475290624 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 600 (mod 262144): B = 1416261394 (mod 618475290624), clock 36, endpoint 2661491 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨1416261394, 618475290624⟩, 36, [], 36⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416261394 618475290624 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 769 (mod 262144): B = 1814982418 (mod 618475290624), clock 36, endpoint 92091107 + 31381059609 z. -/
def route2 : Chain :=
  ⟨⟨1814982418, 618475290624⟩, 36, [], 36⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1814982418 618475290624 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 822 (mod 262144): B = 1940025106 (mod 618475290624), clock 36, endpoint 3645767 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨1940025106, 618475290624⟩, 36, [], 36⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1940025106 618475290624 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 990 (mod 262144): B = 2336386834 (mod 618475290624), clock 36, endpoint 4390625 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨2336386834, 618475290624⟩, 36, [], 36⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2336386834 618475290624 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1079 (mod 262144): B = 2546364178 (mod 618475290624), clock 36, endpoint 43066991 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨2546364178, 618475290624⟩, 36, [], 36⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546364178 618475290624 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1297 (mod 262144): B = 3060690706 (mod 618475290624), clock 36, endpoint 17255288 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨3060690706, 618475290624⟩, 36, [], 36⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3060690706 618475290624 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1385 (mod 262144): B = 3268308754 (mod 618475290624), clock 36, endpoint 55277336 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨3268308754, 618475290624⟩, 36, [], 36⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3268308754 618475290624 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1544 (mod 262144): B = 3643436818 (mod 618475290624), clock 36, endpoint 2282294 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨3643436818, 618475290624⟩, 36, [], 36⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643436818 618475290624 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1634 (mod 262144): B = 3855773458 (mod 618475290624), clock 36, endpoint 65213201 + 10460353203 z. -/
def route9 : Chain :=
  ⟨⟨3855773458, 618475290624⟩, 36, [], 36⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3855773458 618475290624 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1745 (mod 262144): B = 4117655314 (mod 618475290624), clock 36, endpoint 69642443 + 10460353203 z. -/
def route10 : Chain :=
  ⟨⟨4117655314, 618475290624⟩, 36, [], 36⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4117655314 618475290624 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2072 (mod 262144): B = 4889145106 (mod 618475290624), clock 36, endpoint 3062621 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨4889145106, 618475290624⟩, 36, [], 36⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4889145106 618475290624 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2074 (mod 262144): B = 4893863698 (mod 618475290624), clock 36, endpoint 27590186 + 3486784401 z. -/
def route12 : Chain :=
  ⟨⟨4893863698, 618475290624⟩, 36, [], 36⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4893863698 618475290624 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2311 (mod 262144): B = 5453016850 (mod 618475290624), clock 36, endpoint 10247510 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨5453016850, 618475290624⟩, 36, [], 36⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453016850 618475290624 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2524 (mod 262144): B = 5955546898 (mod 618475290624), clock 36, endpoint 3730628 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨5955546898, 618475290624⟩, 36, [], 36⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5955546898 618475290624 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2564 (mod 262144): B = 6049918738 (mod 618475290624), clock 36, endpoint 34107689 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨6049918738, 618475290624⟩, 36, [], 36⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049918738 618475290624 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2647 (mod 262144): B = 6245740306 (mod 618475290624), clock 36, endpoint 35211674 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨6245740306, 618475290624⟩, 36, [], 36⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6245740306 618475290624 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3144 (mod 262144): B = 7418310418 (mod 618475290624), clock 36, endpoint 1548974 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨7418310418, 618475290624⟩, 36, [], 36⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7418310418 618475290624 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3467 (mod 262144): B = 8180363026 (mod 618475290624), clock 36, endpoint 15372839 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨8180363026, 618475290624⟩, 36, [], 36⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8180363026 618475290624 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3478 (mod 262144): B = 8206315282 (mod 618475290624), clock 36, endpoint 15421610 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨8206315282, 618475290624⟩, 36, [], 36⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8206315282 618475290624 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3542 (mod 262144): B = 8357310226 (mod 618475290624), clock 36, endpoint 5235122 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨8357310226, 618475290624⟩, 36, [], 36⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8357310226 618475290624 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3628 (mod 262144): B = 8560209682 (mod 618475290624), clock 36, endpoint 434339840 + 31381059609 z. -/
def route21 : Chain :=
  ⟨⟨8560209682, 618475290624⟩, 36, [], 36⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8560209682 618475290624 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3761 (mod 262144): B = 8873996050 (mod 618475290624), clock 36, endpoint 150087053 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨8873996050, 618475290624⟩, 36, [], 36⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873996050 618475290624 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4044 (mod 262144): B = 9541676818 (mod 618475290624), clock 36, endpoint 17931071 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨9541676818, 618475290624⟩, 36, [], 36⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9541676818 618475290624 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4187 (mod 262144): B = 9879056146 (mod 618475290624), clock 36, endpoint 167085767 + 10460353203 z. -/
def route24 : Chain :=
  ⟨⟨9879056146, 618475290624⟩, 36, [], 36⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9879056146 618475290624 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4263 (mod 262144): B = 10058362642 (mod 618475290624), clock 36, endpoint 18902045 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨10058362642, 618475290624⟩, 36, [], 36⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10058362642 618475290624 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4353 (mod 262144): B = 10270699282 (mod 618475290624), clock 36, endpoint 173709677 + 10460353203 z. -/
def route26 : Chain :=
  ⟨⟨10270699282, 618475290624⟩, 36, [], 36⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10270699282 618475290624 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4395 (mod 262144): B = 10369789714 (mod 618475290624), clock 36, endpoint 58461869 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨10369789714, 618475290624⟩, 36, [], 36⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10369789714 618475290624 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4506 (mod 262144): B = 10631671570 (mod 618475290624), clock 36, endpoint 59938283 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨10631671570, 618475290624⟩, 36, [], 36⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10631671570 618475290624 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4648 (mod 262144): B = 10966691602 (mod 618475290624), clock 36, endpoint 20609012 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨10966691602, 618475290624⟩, 36, [], 36⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10966691602 618475290624 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5067 (mod 262144): B = 11955236626 (mod 618475290624), clock 36, endpoint 22466720 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨11955236626, 618475290624⟩, 36, [], 36⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11955236626 618475290624 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5274 (mod 262144): B = 12443610898 (mod 618475290624), clock 36, endpoint 70153472 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨12443610898, 618475290624⟩, 36, [], 36⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12443610898 618475290624 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5465 (mod 262144): B = 12894236434 (mod 618475290624), clock 36, endpoint 24231323 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨12894236434, 618475290624⟩, 36, [], 36⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12894236434 618475290624 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5561 (mod 262144): B = 13120728850 (mod 618475290624), clock 36, endpoint 73970867 + 3486784401 z. -/
def route33 : Chain :=
  ⟨⟨13120728850, 618475290624⟩, 36, [], 36⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13120728850 618475290624 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5722 (mod 262144): B = 13500575506 (mod 618475290624), clock 36, endpoint 228336995 + 10460353203 z. -/
def route34 : Chain :=
  ⟨⟨13500575506, 618475290624⟩, 36, [], 36⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13500575506 618475290624 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6030 (mod 262144): B = 14227238674 (mod 618475290624), clock 36, endpoint 8912117 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨14227238674, 618475290624⟩, 36, [], 36⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14227238674 618475290624 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6808 (mod 262144): B = 16062770962 (mod 618475290624), clock 36, endpoint 30185750 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨16062770962, 618475290624⟩, 36, [], 36⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16062770962 618475290624 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6991 (mod 262144): B = 16494522130 (mod 618475290624), clock 36, endpoint 10332371 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨16494522130, 618475290624⟩, 36, [], 36⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16494522130 618475290624 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7048 (mod 262144): B = 16629002002 (mod 618475290624), clock 36, endpoint 10416611 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨16629002002, 618475290624⟩, 36, [], 36⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16629002002 618475290624 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7050 (mod 262144): B = 16633720594 (mod 618475290624), clock 36, endpoint 93776096 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨16633720594, 618475290624⟩, 36, [], 36⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16633720594 618475290624 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7287 (mod 262144): B = 17192873746 (mod 618475290624), clock 36, endpoint 32309480 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨17192873746, 618475290624⟩, 36, [], 36⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17192873746 618475290624 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7586 (mod 262144): B = 17898303250 (mod 618475290624), clock 36, endpoint 908149016 + 31381059609 z. -/
def route41 : Chain :=
  ⟨⟨17898303250, 618475290624⟩, 36, [], 36⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17898303250 618475290624 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7623 (mod 262144): B = 17985597202 (mod 618475290624), clock 36, endpoint 101397584 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨17985597202, 618475290624⟩, 36, [], 36⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17985597202 618475290624 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7674 (mod 262144): B = 18105921298 (mod 618475290624), clock 36, endpoint 306227810 + 10460353203 z. -/
def route43 : Chain :=
  ⟨⟨18105921298, 618475290624⟩, 36, [], 36⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18105921298 618475290624 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7675 (mod 262144): B = 18108280594 (mod 618475290624), clock 36, endpoint 918803132 + 31381059609 z. -/
def route44 : Chain :=
  ⟨⟨18108280594, 618475290624⟩, 36, [], 36⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18108280594 618475290624 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7788 (mod 262144): B = 18374881042 (mod 618475290624), clock 36, endpoint 34530752 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨18374881042, 618475290624⟩, 36, [], 36⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18374881042 618475290624 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7812 (mod 262144): B = 18431504146 (mod 618475290624), clock 36, endpoint 25250489093 + 847288609443 z. -/
def route46 : Chain :=
  ⟨⟨18431504146, 618475290624⟩, 36, [], 36⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18431504146 618475290624 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7846 (mod 262144): B = 18511720210 (mod 618475290624), clock 36, endpoint 313091138 + 10460353203 z. -/
def route47 : Chain :=
  ⟨⟨18511720210, 618475290624⟩, 36, [], 36⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18511720210 618475290624 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7950 (mod 262144): B = 18757086994 (mod 618475290624), clock 36, endpoint 105747020 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨18757086994, 618475290624⟩, 36, [], 36⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18757086994 618475290624 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7990 (mod 262144): B = 18851458834 (mod 618475290624), clock 36, endpoint 11808785 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨18851458834, 618475290624⟩, 36, [], 36⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18851458834 618475290624 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 8152 (mod 262144): B = 19233664786 (mod 618475290624), clock 36, endpoint 108433829 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨19233664786, 618475290624⟩, 36, [], 36⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19233664786 618475290624 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 8462 (mod 262144): B = 19965046546 (mod 618475290624), clock 36, endpoint 37519049 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨19965046546, 618475290624⟩, 36, [], 36⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19965046546 618475290624 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 8539 (mod 262144): B = 20146712338 (mod 618475290624), clock 36, endpoint 113581325 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨20146712338, 618475290624⟩, 36, [], 36⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20146712338 618475290624 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8705 (mod 262144): B = 20538355474 (mod 618475290624), clock 36, endpoint 115789295 + 3486784401 z. -/
def route53 : Chain :=
  ⟨⟨20538355474, 618475290624⟩, 36, [], 36⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20538355474 618475290624 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8952 (mod 262144): B = 21121101586 (mod 618475290624), clock 36, endpoint 39691550 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨21121101586, 618475290624⟩, 36, [], 36⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21121101586 618475290624 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 9263 (mod 262144): B = 21854842642 (mod 618475290624), clock 36, endpoint 123211268 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨21854842642, 618475290624⟩, 36, [], 36⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21854842642 618475290624 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 9289 (mod 262144): B = 21916184338 (mod 618475290624), clock 36, endpoint 123557096 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨21916184338, 618475290624⟩, 36, [], 36⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21916184338 618475290624 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 9660 (mod 262144): B = 22791483154 (mod 618475290624), clock 36, endpoint 128491778 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨22791483154, 618475290624⟩, 36, [], 36⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22791483154 618475290624 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 9767 (mod 262144): B = 23043927826 (mod 618475290624), clock 36, endpoint 43304996 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨23043927826, 618475290624⟩, 36, [], 36⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23043927826 618475290624 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 9815 (mod 262144): B = 23157174034 (mod 618475290624), clock 36, endpoint 130553435 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨23157174034, 618475290624⟩, 36, [], 36⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23157174034 618475290624 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 10188 (mod 262144): B = 24037191442 (mod 618475290624), clock 36, endpoint 135514721 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨24037191442, 618475290624⟩, 36, [], 36⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24037191442 618475290624 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 10433 (mod 262144): B = 24615218962 (mod 618475290624), clock 36, endpoint 46257824 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨24615218962, 618475290624⟩, 36, [], 36⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24615218962 618475290624 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 10537 (mod 262144): B = 24860585746 (mod 618475290624), clock 36, endpoint 140156777 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨24860585746, 618475290624⟩, 36, [], 36⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24860585746 618475290624 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 10698 (mod 262144): B = 25240432402 (mod 618475290624), clock 36, endpoint 426894725 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨25240432402, 618475290624⟩, 36, [], 36⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25240432402 618475290624 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 10774 (mod 262144): B = 25419738898 (mod 618475290624), clock 36, endpoint 47769707 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨25419738898, 618475290624⟩, 36, [], 36⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25419738898 618475290624 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 10942 (mod 262144): B = 25816100626 (mod 618475290624), clock 36, endpoint 48514565 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨25816100626, 618475290624⟩, 36, [], 36⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25816100626 618475290624 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 10971 (mod 262144): B = 25884520210 (mod 618475290624), clock 36, endpoint 145929422 + 3486784401 z. -/
def route66 : Chain :=
  ⟨⟨25884520210, 618475290624⟩, 36, [], 36⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25884520210 618475290624 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 11003 (mod 262144): B = 25960017682 (mod 618475290624), clock 36, endpoint 439065164 + 10460353203 z. -/
def route67 : Chain :=
  ⟨⟨25960017682, 618475290624⟩, 36, [], 36⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25960017682 618475290624 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 11006 (mod 262144): B = 25967095570 (mod 618475290624), clock 36, endpoint 16266107 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨25967095570, 618475290624⟩, 36, [], 36⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25967095570 618475290624 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 11042 (mod 262144): B = 26052030226 (mod 618475290624), clock 36, endpoint 48957932 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨26052030226, 618475290624⟩, 36, [], 36⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26052030226 618475290624 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 11114 (mod 262144): B = 26221899538 (mod 618475290624), clock 36, endpoint 443494406 + 10460353203 z. -/
def route70 : Chain :=
  ⟨⟨26221899538, 618475290624⟩, 36, [], 36⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26221899538 618475290624 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 11225 (mod 262144): B = 26483781394 (mod 618475290624), clock 36, endpoint 447923648 + 10460353203 z. -/
def route71 : Chain :=
  ⟨⟨26483781394, 618475290624⟩, 36, [], 36⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26483781394 618475290624 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 11249 (mod 262144): B = 26540404498 (mod 618475290624), clock 36, endpoint 149627108 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨26540404498, 618475290624⟩, 36, [], 36⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26540404498 618475290624 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 11337 (mod 262144): B = 26748022546 (mod 618475290624), clock 36, endpoint 452392796 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨26748022546, 618475290624⟩, 36, [], 36⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26748022546 618475290624 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 11496 (mod 262144): B = 27123150610 (mod 618475290624), clock 36, endpoint 16990274 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨27123150610, 618475290624⟩, 36, [], 36⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27123150610 618475290624 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 11616 (mod 262144): B = 27406266130 (mod 618475290624), clock 36, endpoint 51502862 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨27406266130, 618475290624⟩, 36, [], 36⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27406266130 618475290624 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 11739 (mod 262144): B = 27696459538 (mod 618475290624), clock 36, endpoint 156144611 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨27696459538, 618475290624⟩, 36, [], 36⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27696459538 618475290624 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 12081 (mod 262144): B = 28503338770 (mod 618475290624), clock 36, endpoint 160693562 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨28503338770, 618475290624⟩, 36, [], 36⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28503338770 618475290624 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 12187 (mod 262144): B = 28753424146 (mod 618475290624), clock 36, endpoint 486310412 + 10460353203 z. -/
def route78 : Chain :=
  ⟨⟨28753424146, 618475290624⟩, 36, [], 36⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28753424146 618475290624 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 12263 (mod 262144): B = 28932730642 (mod 618475290624), clock 36, endpoint 54371450 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨28932730642, 618475290624⟩, 36, [], 36⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28932730642 618475290624 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 12745 (mod 262144): B = 30069911314 (mod 618475290624), clock 36, endpoint 56508482 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨30069911314, 618475290624⟩, 36, [], 36⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30069911314 618475290624 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 12764 (mod 262144): B = 30114737938 (mod 618475290624), clock 36, endpoint 56592722 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨30114737938, 618475290624⟩, 36, [], 36⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30114737938 618475290624 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 12828 (mod 262144): B = 30265732882 (mod 618475290624), clock 36, endpoint 18958826 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨30265732882, 618475290624⟩, 36, [], 36⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30265732882 618475290624 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 12929 (mod 262144): B = 30504021778 (mod 618475290624), clock 36, endpoint 57324278 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨30504021778, 618475290624⟩, 36, [], 36⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30504021778 618475290624 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 13090 (mod 262144): B = 30883868434 (mod 618475290624), clock 36, endpoint 174114299 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨30883868434, 618475290624⟩, 36, [], 36⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30883868434 618475290624 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 13316 (mod 262144): B = 31417069330 (mod 618475290624), clock 36, endpoint 531360992 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨31417069330, 618475290624⟩, 36, [], 36⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31417069330 618475290624 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 13569 (mod 262144): B = 32013971218 (mod 618475290624), clock 36, endpoint 541456469 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨32013971218, 618475290624⟩, 36, [], 36⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32013971218 618475290624 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 13984 (mod 262144): B = 32993079058 (mod 618475290624), clock 36, endpoint 20667269 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨32993079058, 618475290624⟩, 36, [], 36⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32993079058 618475290624 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 13996 (mod 262144): B = 33021390610 (mod 618475290624), clock 36, endpoint 62055011 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨33021390610, 618475290624⟩, 36, [], 36⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33021390610 618475290624 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 14001 (mod 262144): B = 33033187090 (mod 618475290624), clock 36, endpoint 1676083799 + 31381059609 z. -/
def route89 : Chain :=
  ⟨⟨33033187090, 618475290624⟩, 36, [], 36⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33033187090 618475290624 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 14265 (mod 262144): B = 33656041234 (mod 618475290624), clock 36, endpoint 189743006 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨33656041234, 618475290624⟩, 36, [], 36⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33656041234 618475290624 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 14486 (mod 262144): B = 34177445650 (mod 618475290624), clock 36, endpoint 64227512 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨34177445650, 618475290624⟩, 36, [], 36⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34177445650 618475290624 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 14636 (mod 262144): B = 34531340050 (mod 618475290624), clock 36, endpoint 194677688 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨34531340050, 618475290624⟩, 36, [], 36⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34531340050 618475290624 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 14791 (mod 262144): B = 34897030930 (mod 618475290624), clock 36, endpoint 196739345 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨34897030930, 618475290624⟩, 36, [], 36⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34897030930 618475290624 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 15084 (mod 262144): B = 35588304658 (mod 618475290624), clock 36, endpoint 66878849 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨35588304658, 618475290624⟩, 36, [], 36⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35588304658 618475290624 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 15458 (mod 262144): B = 36470681362 (mod 618475290624), clock 36, endpoint 616833389 + 10460353203 z. -/
def route95 : Chain :=
  ⟨⟨36470681362, 618475290624⟩, 36, [], 36⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36470681362 618475290624 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 15492 (mod 262144): B = 36550897426 (mod 618475290624), clock 36, endpoint 618190094 + 10460353203 z. -/
def route96 : Chain :=
  ⟨⟨36550897426, 618475290624⟩, 36, [], 36⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36550897426 618475290624 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 15584 (mod 262144): B = 36767952658 (mod 618475290624), clock 36, endpoint 7677299 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨36767952658, 618475290624⟩, 36, [], 36⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36767952658 618475290624 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 15926 (mod 262144): B = 37574831890 (mod 618475290624), clock 36, endpoint 70612004 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨37574831890, 618475290624⟩, 36, [], 36⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37574831890 618475290624 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 16313 (mod 262144): B = 38487879442 (mod 618475290624), clock 36, endpoint 650950526 + 10460353203 z. -/
def route99 : Chain :=
  ⟨⟨38487879442, 618475290624⟩, 36, [], 36⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38487879442 618475290624 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 16434 (mod 262144): B = 38773354258 (mod 618475290624), clock 36, endpoint 24288104 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨38773354258, 618475290624⟩, 36, [], 36⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38773354258 618475290624 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 16497 (mod 262144): B = 38921989906 (mod 618475290624), clock 36, endpoint 658292690 + 10460353203 z. -/
def route101 : Chain :=
  ⟨⟨38921989906, 618475290624⟩, 36, [], 36⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38921989906 618475290624 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 16615 (mod 262144): B = 39200386834 (mod 618475290624), clock 36, endpoint 221000420 + 3486784401 z. -/
def route102 : Chain :=
  ⟨⟨39200386834, 618475290624⟩, 36, [], 36⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39200386834 618475290624 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 16900 (mod 262144): B = 39872786194 (mod 618475290624), clock 36, endpoint 224791211 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨39872786194, 618475290624⟩, 36, [], 36⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39872786194 618475290624 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 17000 (mod 262144): B = 40108715794 (mod 618475290624), clock 36, endpoint 25124591 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨40108715794, 618475290624⟩, 36, [], 36⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40108715794 618475290624 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 17057 (mod 262144): B = 40243195666 (mod 618475290624), clock 36, endpoint 226879472 + 3486784401 z. -/
def route105 : Chain :=
  ⟨⟨40243195666, 618475290624⟩, 36, [], 36⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40243195666 618475290624 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 17124 (mod 262144): B = 40401268498 (mod 618475290624), clock 36, endpoint 227770643 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨40401268498, 618475290624⟩, 36, [], 36⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40401268498 618475290624 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 17159 (mod 262144): B = 40483843858 (mod 618475290624), clock 36, endpoint 228236177 + 3486784401 z. -/
def route107 : Chain :=
  ⟨⟨40483843858, 618475290624⟩, 36, [], 36⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40483843858 618475290624 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 17231 (mod 262144): B = 40653713170 (mod 618475290624), clock 36, endpoint 76397951 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨40653713170, 618475290624⟩, 36, [], 36⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40653713170 618475290624 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 17239 (mod 262144): B = 40672587538 (mod 618475290624), clock 36, endpoint 76433420 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨40672587538, 618475290624⟩, 36, [], 36⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40672587538 618475290624 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 17388 (mod 262144): B = 41024122642 (mod 618475290624), clock 36, endpoint 77094038 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨41024122642, 618475290624⟩, 36, [], 36⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41024122642 618475290624 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 17428 (mod 262144): B = 41118494482 (mod 618475290624), clock 36, endpoint 25757129 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨41118494482, 618475290624⟩, 36, [], 36⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41118494482 618475290624 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 17729 (mod 262144): B = 41828642578 (mod 618475290624), clock 36, endpoint 78605921 + 1162261467 z. -/
def route112 : Chain :=
  ⟨⟨41828642578, 618475290624⟩, 36, [], 36⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41828642578 618475290624 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 17748 (mod 262144): B = 41873469202 (mod 618475290624), clock 36, endpoint 78690161 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨41873469202, 618475290624⟩, 36, [], 36⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41873469202 618475290624 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 17787 (mod 262144): B = 41965481746 (mod 618475290624), clock 36, endpoint 2129302991 + 31381059609 z. -/
def route114 : Chain :=
  ⟨⟨41965481746, 618475290624⟩, 36, [], 36⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41965481746 618475290624 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 17897 (mod 262144): B = 42225004306 (mod 618475290624), clock 36, endpoint 79350779 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨42225004306, 618475290624⟩, 36, [], 36⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42225004306 618475290624 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 17898 (mod 262144): B = 42227363602 (mod 618475290624), clock 36, endpoint 2142590717 + 31381059609 z. -/
def route116 : Chain :=
  ⟨⟨42227363602, 618475290624⟩, 36, [], 36⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42227363602 618475290624 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 17942 (mod 262144): B = 42331172626 (mod 618475290624), clock 36, endpoint 26516765 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨42331172626, 618475290624⟩, 36, [], 36⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42331172626 618475290624 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 18230 (mod 262144): B = 43010649874 (mod 618475290624), clock 36, endpoint 80827193 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨43010649874, 618475290624⟩, 36, [], 36⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43010649874 618475290624 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 18238 (mod 262144): B = 43029524242 (mod 618475290624), clock 36, endpoint 80862662 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨43029524242, 618475290624⟩, 36, [], 36⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43029524242 618475290624 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 18594 (mod 262144): B = 43869433618 (mod 618475290624), clock 36, endpoint 247323152 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨43869433618, 618475290624⟩, 36, [], 36⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43869433618 618475290624 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 18682 (mod 262144): B = 44077051666 (mod 618475290624), clock 36, endpoint 82831214 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨44077051666, 618475290624⟩, 36, [], 36⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44077051666 618475290624 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 18713 (mod 262144): B = 44150189842 (mod 618475290624), clock 36, endpoint 248905973 + 3486784401 z. -/
def route122 : Chain :=
  ⟨⟨44150189842, 618475290624⟩, 36, [], 36⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44150189842 618475290624 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 18720 (mod 262144): B = 44166704914 (mod 618475290624), clock 36, endpoint 82999694 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨44166704914, 618475290624⟩, 36, [], 36⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44166704914 618475290624 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 18904 (mod 262144): B = 44600815378 (mod 618475290624), clock 36, endpoint 83815490 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨44600815378, 618475290624⟩, 36, [], 36⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44600815378 618475290624 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 19080 (mod 262144): B = 45016051474 (mod 618475290624), clock 36, endpoint 84595817 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨45016051474, 618475290624⟩, 36, [], 36⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45016051474 618475290624 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 19431 (mod 262144): B = 45844164370 (mod 618475290624), clock 36, endpoint 28717346 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨45844164370, 618475290624⟩, 36, [], 36⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45844164370 618475290624 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 19674 (mod 262144): B = 46417473298 (mod 618475290624), clock 36, endpoint 2355194333 + 31381059609 z. -/
def route127 : Chain :=
  ⟨⟨46417473298, 618475290624⟩, 36, [], 36⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46417473298 618475290624 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 19727 (mod 262144): B = 46542515986 (mod 618475290624), clock 36, endpoint 87464405 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨46542515986, 618475290624⟩, 36, [], 36⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46542515986 618475290624 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 19771 (mod 262144): B = 46646325010 (mod 618475290624), clock 36, endpoint 788935376 + 10460353203 z. -/
def route129 : Chain :=
  ⟨⟨46646325010, 618475290624⟩, 36, [], 36⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46646325010 618475290624 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 19783 (mod 262144): B = 46674636562 (mod 618475290624), clock 36, endpoint 29237564 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨46674636562, 618475290624⟩, 36, [], 36⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46674636562 618475290624 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 20140 (mod 262144): B = 47516905234 (mod 618475290624), clock 36, endpoint 267886541 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨47516905234, 618475290624⟩, 36, [], 36⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47516905234 618475290624 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 20209 (mod 262144): B = 47679696658 (mod 618475290624), clock 36, endpoint 89601437 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨47679696658, 618475290624⟩, 36, [], 36⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47679696658 618475290624 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 20430 (mod 262144): B = 48201101074 (mod 618475290624), clock 36, endpoint 30193760 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨48201101074, 618475290624⟩, 36, [], 36⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48201101074 618475290624 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 20718 (mod 262144): B = 48880578322 (mod 618475290624), clock 36, endpoint 91858178 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨48880578322, 618475290624⟩, 36, [], 36⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48880578322 618475290624 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 21473 (mod 262144): B = 50661846802 (mod 618475290624), clock 36, endpoint 856850420 + 10460353203 z. -/
def route135 : Chain :=
  ⟨⟨50661846802, 618475290624⟩, 36, [], 36⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50661846802 618475290624 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 21736 (mod 262144): B = 51282341650 (mod 618475290624), clock 36, endpoint 96371660 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨51282341650, 618475290624⟩, 36, [], 36⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51282341650 618475290624 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 21950 (mod 262144): B = 51787230994 (mod 618475290624), clock 36, endpoint 97320467 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨51787230994, 618475290624⟩, 36, [], 36⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51787230994 618475290624 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 22033 (mod 262144): B = 51983052562 (mod 618475290624), clock 36, endpoint 293065382 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨51983052562, 618475290624⟩, 36, [], 36⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51983052562 618475290624 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 22100 (mod 262144): B = 52141125394 (mod 618475290624), clock 36, endpoint 293956553 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨52141125394, 618475290624⟩, 36, [], 36⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52141125394 618475290624 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 22215 (mod 262144): B = 52412444434 (mod 618475290624), clock 36, endpoint 98495390 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨52412444434, 618475290624⟩, 36, [], 36⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52412444434 618475290624 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 22666 (mod 262144): B = 53476486930 (mod 618475290624), clock 36, endpoint 904454795 + 10460353203 z. -/
def route141 : Chain :=
  ⟨⟨53476486930, 618475290624⟩, 36, [], 36⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53476486930 618475290624 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 22801 (mod 262144): B = 53794991890 (mod 618475290624), clock 36, endpoint 303280571 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨53794991890, 618475290624⟩, 36, [], 36⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53794991890 618475290624 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 23048 (mod 262144): B = 54377738002 (mod 618475290624), clock 36, endpoint 11354294 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨54377738002, 618475290624⟩, 36, [], 36⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54377738002 618475290624 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 23078 (mod 262144): B = 54448516882 (mod 618475290624), clock 36, endpoint 306964955 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨54448516882, 618475290624⟩, 36, [], 36⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54448516882 618475290624 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 23408 (mod 262144): B = 55227084562 (mod 618475290624), clock 36, endpoint 34594922 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨55227084562, 618475290624⟩, 36, [], 36⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55227084562 618475290624 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 23439 (mod 262144): B = 55300222738 (mod 618475290624), clock 36, endpoint 103922210 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨55300222738, 618475290624⟩, 36, [], 36⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55300222738 618475290624 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 23633 (mod 262144): B = 55757926162 (mod 618475290624), clock 36, endpoint 314347025 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨55757926162, 618475290624⟩, 36, [], 36⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55757926162 618475290624 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 23639 (mod 262144): B = 55772081938 (mod 618475290624), clock 36, endpoint 104808944 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨55772081938, 618475290624⟩, 36, [], 36⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55772081938 618475290624 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 23665 (mod 262144): B = 55833423634 (mod 618475290624), clock 36, endpoint 944317973 + 10460353203 z. -/
def route149 : Chain :=
  ⟨⟨55833423634, 618475290624⟩, 36, [], 36⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55833423634 618475290624 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 23846 (mod 262144): B = 56260456210 (mod 618475290624), clock 36, endpoint 317180144 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨56260456210, 618475290624⟩, 36, [], 36⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56260456210 618475290624 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 23936 (mod 262144): B = 56472792850 (mod 618475290624), clock 36, endpoint 35375249 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨56472792850, 618475290624⟩, 36, [], 36⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56472792850 618475290624 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 24082 (mod 262144): B = 56817250066 (mod 618475290624), clock 36, endpoint 960957557 + 10460353203 z. -/
def route152 : Chain :=
  ⟨⟨56817250066, 618475290624⟩, 36, [], 36⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56817250066 618475290624 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 24186 (mod 262144): B = 57062616850 (mod 618475290624), clock 36, endpoint 107234165 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨57062616850, 618475290624⟩, 36, [], 36⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57062616850 618475290624 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 24194 (mod 262144): B = 57081491218 (mod 618475290624), clock 36, endpoint 107269634 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨57081491218, 618475290624⟩, 36, [], 36⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57081491218 618475290624 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 24232 (mod 262144): B = 57171144466 (mod 618475290624), clock 36, endpoint 107438114 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨57171144466, 618475290624⟩, 36, [], 36⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57171144466 618475290624 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 24294 (mod 262144): B = 57317420818 (mod 618475290624), clock 36, endpoint 969417011 + 10460353203 z. -/
def route156 : Chain :=
  ⟨⟨57317420818, 618475290624⟩, 36, [], 36⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57317420818 618475290624 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 24810 (mod 262144): B = 58534817554 (mod 618475290624), clock 36, endpoint 2970020999 + 31381059609 z. -/
def route157 : Chain :=
  ⟨⟨58534817554, 618475290624⟩, 36, [], 36⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58534817554 618475290624 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 24827 (mod 262144): B = 58574925586 (mod 618475290624), clock 36, endpoint 990685352 + 10460353203 z. -/
def route158 : Chain :=
  ⟨⟨58574925586, 618475290624⟩, 36, [], 36⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58574925586 618475290624 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 24881 (mod 262144): B = 58702327570 (mod 618475290624), clock 36, endpoint 2978520356 + 31381059609 z. -/
def route159 : Chain :=
  ⟨⟨58702327570, 618475290624⟩, 36, [], 36⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58702327570 618475290624 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 24916 (mod 262144): B = 58784902930 (mod 618475290624), clock 36, endpoint 36823583 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨58784902930, 618475290624⟩, 36, [], 36⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58784902930 618475290624 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 25008 (mod 262144): B = 59001958162 (mod 618475290624), clock 36, endpoint 12319850 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨59001958162, 618475290624⟩, 36, [], 36⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59001958162 618475290624 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 25178 (mod 262144): B = 59403038482 (mod 618475290624), clock 36, endpoint 334897112 + 3486784401 z. -/
def route162 : Chain :=
  ⟨⟨59403038482, 618475290624⟩, 36, [], 36⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59403038482 618475290624 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 25193 (mod 262144): B = 59438427922 (mod 618475290624), clock 36, endpoint 111698876 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨59438427922, 618475290624⟩, 36, [], 36⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59438427922 618475290624 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 25289 (mod 262144): B = 59664920338 (mod 618475290624), clock 36, endpoint 336373526 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨59664920338, 618475290624⟩, 36, [], 36⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59664920338 618475290624 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 25406 (mod 262144): B = 59940957970 (mod 618475290624), clock 36, endpoint 37547750 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨59940957970, 618475290624⟩, 36, [], 36⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59940957970 618475290624 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 25702 (mod 262144): B = 60639309586 (mod 618475290624), clock 36, endpoint 113955617 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨60639309586, 618475290624⟩, 36, [], 36⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60639309586 618475290624 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 25878 (mod 262144): B = 61054545682 (mod 618475290624), clock 36, endpoint 114735944 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨61054545682, 618475290624⟩, 36, [], 36⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61054545682 618475290624 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 25934 (mod 262144): B = 61186666258 (mod 618475290624), clock 36, endpoint 38328077 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨61186666258, 618475290624⟩, 36, [], 36⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61186666258 618475290624 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 26010 (mod 262144): B = 61365972754 (mod 618475290624), clock 36, endpoint 345963566 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨61365972754, 618475290624⟩, 36, [], 36⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61365972754 618475290624 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 26139 (mod 262144): B = 61670321938 (mod 618475290624), clock 36, endpoint 3129114584 + 31381059609 z. -/
def route170 : Chain :=
  ⟨⟨61670321938, 618475290624⟩, 36, [], 36⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61670321938 618475290624 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 26555 (mod 262144): B = 62651789074 (mod 618475290624), clock 36, endpoint 3178913627 + 31381059609 z. -/
def route171 : Chain :=
  ⟨⟨62651789074, 618475290624⟩, 36, [], 36⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62651789074 618475290624 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 26592 (mod 262144): B = 62739083026 (mod 618475290624), clock 36, endpoint 13100177 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨62739083026, 618475290624⟩, 36, [], 36⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62739083026 618475290624 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 26794 (mod 262144): B = 63215660818 (mod 618475290624), clock 36, endpoint 1069174712 + 10460353203 z. -/
def route173 : Chain :=
  ⟨⟨63215660818, 618475290624⟩, 36, [], 36⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63215660818 618475290624 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 26935 (mod 262144): B = 63548321554 (mod 618475290624), clock 36, endpoint 358267016 + 3486784401 z. -/
def route174 : Chain :=
  ⟨⟨63548321554, 618475290624⟩, 36, [], 36⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63548321554 618475290624 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 27228 (mod 262144): B = 64239595282 (mod 618475290624), clock 36, endpoint 40240469 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨64239595282, 618475290624⟩, 36, [], 36⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64239595282 618475290624 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 27673 (mod 262144): B = 65289482002 (mod 618475290624), clock 36, endpoint 122694392 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨65289482002, 618475290624⟩, 36, [], 36⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65289482002 618475290624 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 27777 (mod 262144): B = 65534848786 (mod 618475290624), clock 36, endpoint 369466481 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨65534848786, 618475290624⟩, 36, [], 36⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65534848786 618475290624 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 27870 (mod 262144): B = 65754263314 (mod 618475290624), clock 36, endpoint 41189276 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨65754263314, 618475290624⟩, 36, [], 36⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65754263314 618475290624 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 28182 (mod 262144): B = 66490363666 (mod 618475290624), clock 36, endpoint 124951133 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨66490363666, 618475290624⟩, 36, [], 36⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66490363666 618475290624 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 28615 (mod 262144): B = 67511938834 (mod 618475290624), clock 36, endpoint 126870914 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨67511938834, 618475290624⟩, 36, [], 36⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67511938834 618475290624 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 28987 (mod 262144): B = 68389596946 (mod 618475290624), clock 36, endpoint 1156682168 + 10460353203 z. -/
def route181 : Chain :=
  ⟨⟨68389596946, 618475290624⟩, 36, [], 36⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68389596946 618475290624 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 29025 (mod 262144): B = 68479250194 (mod 618475290624), clock 36, endpoint 386066162 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨68479250194, 618475290624⟩, 36, [], 36⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68479250194 618475290624 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 29124 (mod 262144): B = 68712820498 (mod 618475290624), clock 36, endpoint 129127655 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨68712820498, 618475290624⟩, 36, [], 36⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68712820498 618475290624 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 29583 (mod 262144): B = 69795737362 (mod 618475290624), clock 36, endpoint 393488138 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨69795737362, 618475290624⟩, 36, [], 36⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69795737362 618475290624 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 29671 (mod 262144): B = 70003355410 (mod 618475290624), clock 36, endpoint 131552876 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨70003355410, 618475290624⟩, 36, [], 36⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70003355410 618475290624 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 29735 (mod 262144): B = 70154350354 (mod 618475290624), clock 36, endpoint 43945544 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨70154350354, 618475290624⟩, 36, [], 36⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70154350354 618475290624 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 29959 (mod 262144): B = 70682832658 (mod 618475290624), clock 36, endpoint 3586403891 + 31381059609 z. -/
def route187 : Chain :=
  ⟨⟨70682832658, 618475290624⟩, 36, [], 36⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70682832658 618475290624 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 30986 (mod 262144): B = 73105829650 (mod 618475290624), clock 36, endpoint 412149476 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨73105829650, 618475290624⟩, 36, [], 36⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73105829650 618475290624 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 31046 (mod 262144): B = 73247387410 (mod 618475290624), clock 36, endpoint 1238842613 + 10460353203 z. -/
def route189 : Chain :=
  ⟨⟨73247387410, 618475290624⟩, 36, [], 36⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73247387410 618475290624 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 31587 (mod 262144): B = 74523766546 (mod 618475290624), clock 36, endpoint 420143393 + 3486784401 z. -/
def route190 : Chain :=
  ⟨⟨74523766546, 618475290624⟩, 36, [], 36⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74523766546 618475290624 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 31643 (mod 262144): B = 74655887122 (mod 618475290624), clock 36, endpoint 420888251 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨74655887122, 618475290624⟩, 36, [], 36⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74655887122 618475290624 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 31650 (mod 262144): B = 74672402194 (mod 618475290624), clock 36, endpoint 140327120 + 1162261467 z. -/
def route192 : Chain :=
  ⟨⟨74672402194, 618475290624⟩, 36, [], 36⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74672402194 618475290624 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 32102 (mod 262144): B = 75738803986 (mod 618475290624), clock 36, endpoint 142331141 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨75738803986, 618475290624⟩, 36, [], 36⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75738803986 618475290624 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 32177 (mod 262144): B = 75915751186 (mod 618475290624), clock 36, endpoint 1283972996 + 10460353203 z. -/
def route194 : Chain :=
  ⟨⟨75915751186, 618475290624⟩, 36, [], 36⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75915751186 618475290624 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 32204 (mod 262144): B = 75979452178 (mod 618475290624), clock 36, endpoint 47594459 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨75979452178, 618475290624⟩, 36, [], 36⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75979452178 618475290624 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 32380 (mod 262144): B = 76394688274 (mod 618475290624), clock 36, endpoint 47854568 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨76394688274, 618475290624⟩, 36, [], 36⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76394688274 618475290624 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 32475 (mod 262144): B = 76618821394 (mod 618475290624), clock 36, endpoint 431954705 + 3486784401 z. -/
def route197 : Chain :=
  ⟨⟨76618821394, 618475290624⟩, 36, [], 36⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76618821394 618475290624 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 32668 (mod 262144): B = 77074165522 (mod 618475290624), clock 36, endpoint 144840602 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨77074165522, 618475290624⟩, 36, [], 36⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77074165522 618475290624 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 32753 (mod 262144): B = 77274705682 (mod 618475290624), clock 36, endpoint 435652391 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨77274705682, 618475290624⟩, 36, [], 36⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77274705682 618475290624 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 32833 (mod 262144): B = 77463449362 (mod 618475290624), clock 36, endpoint 145572158 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨77463449362, 618475290624⟩, 36, [], 36⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77463449362 618475290624 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 32914 (mod 262144): B = 77654552338 (mod 618475290624), clock 36, endpoint 1313381567 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨77654552338, 618475290624⟩, 36, [], 36⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77654552338 618475290624 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 33187 (mod 262144): B = 78298640146 (mod 618475290624), clock 36, endpoint 441425036 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨78298640146, 618475290624⟩, 36, [], 36⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78298640146 618475290624 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 33342 (mod 262144): B = 78664331026 (mod 618475290624), clock 36, endpoint 147828899 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨78664331026, 618475290624⟩, 36, [], 36⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78664331026 618475290624 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 33372 (mod 262144): B = 78735109906 (mod 618475290624), clock 36, endpoint 147961910 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨78735109906, 618475290624⟩, 36, [], 36⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78735109906 618475290624 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 33864 (mod 262144): B = 79895883538 (mod 618475290624), clock 36, endpoint 50047760 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨79895883538, 618475290624⟩, 36, [], 36⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79895883538 618475290624 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 33888 (mod 262144): B = 79952506642 (mod 618475290624), clock 36, endpoint 50083229 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨79952506642, 618475290624⟩, 36, [], 36⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79952506642 618475290624 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 34001 (mod 262144): B = 80219107090 (mod 618475290624), clock 36, endpoint 452252072 + 3486784401 z. -/
def route207 : Chain :=
  ⟨⟨80219107090, 618475290624⟩, 36, [], 36⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80219107090 618475290624 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 34056 (mod 262144): B = 80348868370 (mod 618475290624), clock 36, endpoint 16777172 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨80348868370, 618475290624⟩, 36, [], 36⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80348868370 618475290624 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 34146 (mod 262144): B = 80561205010 (mod 618475290624), clock 36, endpoint 151393574 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨80561205010, 618475290624⟩, 36, [], 36⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80561205010 618475290624 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 34150 (mod 262144): B = 80570642194 (mod 618475290624), clock 36, endpoint 454233926 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨80570642194, 618475290624⟩, 36, [], 36⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80570642194 618475290624 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 34551 (mod 262144): B = 81516719890 (mod 618475290624), clock 36, endpoint 1378702910 + 10460353203 z. -/
def route211 : Chain :=
  ⟨⟨81516719890, 618475290624⟩, 36, [], 36⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81516719890 618475290624 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 34935 (mod 262144): B = 82422689554 (mod 618475290624), clock 36, endpoint 4182077081 + 31381059609 z. -/
def route212 : Chain :=
  ⟨⟨82422689554, 618475290624⟩, 36, [], 36⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82422689554 618475290624 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 35130 (mod 262144): B = 82882752274 (mod 618475290624), clock 36, endpoint 467268932 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨82882752274, 618475290624⟩, 36, [], 36⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82882752274 618475290624 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 35145 (mod 262144): B = 82918141714 (mod 618475290624), clock 36, endpoint 155822816 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨82918141714, 618475290624⟩, 36, [], 36⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82918141714 618475290624 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 35156 (mod 262144): B = 82944093970 (mod 618475290624), clock 36, endpoint 155871587 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨82944093970, 618475290624⟩, 36, [], 36⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82944093970 618475290624 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 35398 (mod 262144): B = 83515043602 (mod 618475290624), clock 36, endpoint 470833607 + 3486784401 z. -/
def route216 : Chain :=
  ⟨⟨83515043602, 618475290624⟩, 36, [], 36⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83515043602 618475290624 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 35402 (mod 262144): B = 83524480786 (mod 618475290624), clock 36, endpoint 1412660432 + 10460353203 z. -/
def route217 : Chain :=
  ⟨⟨83524480786, 618475290624⟩, 36, [], 36⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83524480786 618475290624 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 35646 (mod 262144): B = 84100149010 (mod 618475290624), clock 36, endpoint 158044088 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨84100149010, 618475290624⟩, 36, [], 36⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84100149010 618475290624 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 35707 (mod 262144): B = 84244066066 (mod 618475290624), clock 36, endpoint 1424830871 + 10460353203 z. -/
def route219 : Chain :=
  ⟨⟨84244066066, 618475290624⟩, 36, [], 36⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84244066066 618475290624 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 36022 (mod 262144): B = 84987244306 (mod 618475290624), clock 36, endpoint 1437400343 + 10460353203 z. -/
def route220 : Chain :=
  ⟨⟨84987244306, 618475290624⟩, 36, [], 36⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84987244306 618475290624 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 36230 (mod 262144): B = 85477977874 (mod 618475290624), clock 36, endpoint 481900061 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨85477977874, 618475290624⟩, 36, [], 36⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85477977874 618475290624 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 36376 (mod 262144): B = 85822435090 (mod 618475290624), clock 36, endpoint 53760224 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨85822435090, 618475290624⟩, 36, [], 36⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85822435090 618475290624 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 36401 (mod 262144): B = 85881417490 (mod 618475290624), clock 36, endpoint 1452523610 + 10460353203 z. -/
def route223 : Chain :=
  ⟨⟨85881417490, 618475290624⟩, 36, [], 36⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85881417490 618475290624 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 36634 (mod 262144): B = 86431133458 (mod 618475290624), clock 36, endpoint 162424559 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨86431133458, 618475290624⟩, 36, [], 36⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86431133458 618475290624 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 36904 (mod 262144): B = 87068143378 (mod 618475290624), clock 36, endpoint 54540551 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨87068143378, 618475290624⟩, 36, [], 36⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87068143378 618475290624 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 37846 (mod 262144): B = 89290600210 (mod 618475290624), clock 36, endpoint 55932725 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨89290600210, 618475290624⟩, 36, [], 36⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89290600210 618475290624 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 38348 (mod 262144): B = 90474966802 (mod 618475290624), clock 36, endpoint 170023880 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨90474966802, 618475290624⟩, 36, [], 36⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90474966802 618475290624 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 38636 (mod 262144): B = 91154444050 (mod 618475290624), clock 36, endpoint 513902333 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨91154444050, 618475290624⟩, 36, [], 36⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91154444050 618475290624 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 39126 (mod 262144): B = 92310499090 (mod 618475290624), clock 36, endpoint 520419836 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨92310499090, 618475290624⟩, 36, [], 36⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92310499090 618475290624 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 39392 (mod 262144): B = 92938071826 (mod 618475290624), clock 36, endpoint 58217546 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨92938071826, 618475290624⟩, 36, [], 36⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92938071826 618475290624 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 39455 (mod 262144): B = 93086707474 (mod 618475290624), clock 36, endpoint 174931958 + 1162261467 z. -/
def route231 : Chain :=
  ⟨⟨93086707474, 618475290624⟩, 36, [], 36⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93086707474 618475290624 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 39458 (mod 262144): B = 93093785362 (mod 618475290624), clock 36, endpoint 524835776 + 3486784401 z. -/
def route232 : Chain :=
  ⟨⟨93093785362, 618475290624⟩, 36, [], 36⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93093785362 618475290624 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 39607 (mod 262144): B = 93445320466 (mod 618475290624), clock 36, endpoint 1580452886 + 10460353203 z. -/
def route233 : Chain :=
  ⟨⟨93445320466, 618475290624⟩, 36, [], 36⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93445320466 618475290624 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 39735 (mod 262144): B = 93747310354 (mod 618475290624), clock 36, endpoint 4756681442 + 31381059609 z. -/
def route234 : Chain :=
  ⟨⟨93747310354, 618475290624⟩, 36, [], 36⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93747310354 618475290624 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 39780 (mod 262144): B = 93853478674 (mod 618475290624), clock 36, endpoint 176372903 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨93853478674, 618475290624⟩, 36, [], 36⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93853478674 618475290624 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 40121 (mod 262144): B = 94657998610 (mod 618475290624), clock 36, endpoint 177884786 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨94657998610, 618475290624⟩, 36, [], 36⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94657998610 618475290624 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 40217 (mod 262144): B = 94884491026 (mod 618475290624), clock 36, endpoint 534931256 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨94884491026, 618475290624⟩, 36, [], 36⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94884491026 618475290624 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 40297 (mod 262144): B = 95073234706 (mod 618475290624), clock 36, endpoint 178665113 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨95073234706, 618475290624⟩, 36, [], 36⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95073234706 618475290624 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 40334 (mod 262144): B = 95160528658 (mod 618475290624), clock 36, endpoint 59609720 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨95160528658, 618475290624⟩, 36, [], 36⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95160528658 618475290624 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 40374 (mod 262144): B = 95254900498 (mod 618475290624), clock 36, endpoint 537019517 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨95254900498, 618475290624⟩, 36, [], 36⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95254900498 618475290624 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 40684 (mod 262144): B = 95986282258 (mod 618475290624), clock 36, endpoint 1623428507 + 10460353203 z. -/
def route241 : Chain :=
  ⟨⟨95986282258, 618475290624⟩, 36, [], 36⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95986282258 618475290624 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 40711 (mod 262144): B = 96049983250 (mod 618475290624), clock 36, endpoint 1624505888 + 10460353203 z. -/
def route242 : Chain :=
  ⟨⟨96049983250, 618475290624⟩, 36, [], 36⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96049983250 618475290624 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 41206 (mod 262144): B = 97217834770 (mod 618475290624), clock 36, endpoint 548085971 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨97217834770, 618475290624⟩, 36, [], 36⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97217834770 618475290624 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 41352 (mod 262144): B = 97562291986 (mod 618475290624), clock 36, endpoint 61114214 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨97562291986, 618475290624⟩, 36, [], 36⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97562291986 618475290624 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 41614 (mod 262144): B = 98180427538 (mod 618475290624), clock 36, endpoint 553512791 + 3486784401 z. -/
def route245 : Chain :=
  ⟨⟨98180427538, 618475290624⟩, 36, [], 36⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98180427538 618475290624 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 41863 (mod 262144): B = 98767892242 (mod 618475290624), clock 36, endpoint 556824746 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨98767892242, 618475290624⟩, 36, [], 36⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98767892242 618475290624 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 42156 (mod 262144): B = 99459165970 (mod 618475290624), clock 36, endpoint 62302439 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨99459165970, 618475290624⟩, 36, [], 36⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99459165970 618475290624 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 42268 (mod 262144): B = 99723407122 (mod 618475290624), clock 36, endpoint 187403888 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨99723407122, 618475290624⟩, 36, [], 36⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99723407122 618475290624 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 42313 (mod 262144): B = 99829575442 (mod 618475290624), clock 36, endpoint 62534468 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨99829575442, 618475290624⟩, 36, [], 36⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99829575442 618475290624 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 42487 (mod 262144): B = 100240092946 (mod 618475290624), clock 36, endpoint 1695373760 + 10460353203 z. -/
def route250 : Chain :=
  ⟨⟨100240092946, 618475290624⟩, 36, [], 36⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100240092946 618475290624 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 42620 (mod 262144): B = 100553879314 (mod 618475290624), clock 36, endpoint 188964542 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨100553879314, 618475290624⟩, 36, [], 36⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100553879314 618475290624 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 42954 (mod 262144): B = 101341884178 (mod 618475290624), clock 36, endpoint 571336166 + 3486784401 z. -/
def route252 : Chain :=
  ⟨⟨101341884178, 618475290624⟩, 36, [], 36⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101341884178 618475290624 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 43099 (mod 262144): B = 101683982098 (mod 618475290624), clock 36, endpoint 191088272 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨101683982098, 618475290624⟩, 36, [], 36⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101683982098 618475290624 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 43473 (mod 262144): B = 102566358802 (mod 618475290624), clock 36, endpoint 1734718196 + 10460353203 z. -/
def route254 : Chain :=
  ⟨⟨102566358802, 618475290624⟩, 36, [], 36⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102566358802 618475290624 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 43865 (mod 262144): B = 103491202834 (mod 618475290624), clock 36, endpoint 1750360205 + 10460353203 z. -/
def route255 : Chain :=
  ⟨⟨103491202834, 618475290624⟩, 36, [], 36⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103491202834 618475290624 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 44102 (mod 262144): B = 104050355986 (mod 618475290624), clock 36, endpoint 586605746 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨104050355986, 618475290624⟩, 36, [], 36⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104050355986 618475290624 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 44135 (mod 262144): B = 104128212754 (mod 618475290624), clock 36, endpoint 65227187 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨104128212754, 618475290624⟩, 36, [], 36⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104128212754 618475290624 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 44582 (mod 262144): B = 105182818066 (mod 618475290624), clock 36, endpoint 592990238 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨105182818066, 618475290624⟩, 36, [], 36⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105182818066 618475290624 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 45310 (mod 262144): B = 106900385554 (mod 618475290624), clock 36, endpoint 66963710 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨106900385554, 618475290624⟩, 36, [], 36⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106900385554 618475290624 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 45350 (mod 262144): B = 106994757394 (mod 618475290624), clock 36, endpoint 603205427 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨106994757394, 618475290624⟩, 36, [], 36⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106994757394 618475290624 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 46071 (mod 262144): B = 108695809810 (mod 618475290624), clock 36, endpoint 612795467 + 3486784401 z. -/
def route261 : Chain :=
  ⟨⟨108695809810, 618475290624⟩, 36, [], 36⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108695809810 618475290624 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 46136 (mod 262144): B = 108849164050 (mod 618475290624), clock 36, endpoint 613660034 + 3486784401 z. -/
def route262 : Chain :=
  ⟨⟨108849164050, 618475290624⟩, 36, [], 36⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108849164050 618475290624 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 46150 (mod 262144): B = 108882194194 (mod 618475290624), clock 36, endpoint 1841538746 + 10460353203 z. -/
def route263 : Chain :=
  ⟨⟨108882194194, 618475290624⟩, 36, [], 36⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108882194194 618475290624 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 46304 (mod 262144): B = 109245525778 (mod 618475290624), clock 36, endpoint 68432735 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨109245525778, 618475290624⟩, 36, [], 36⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109245525778 618475290624 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 46318 (mod 262144): B = 109278555922 (mod 618475290624), clock 36, endpoint 205360274 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨109278555922, 618475290624⟩, 36, [], 36⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109278555922 618475290624 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 46586 (mod 262144): B = 109910847250 (mod 618475290624), clock 36, endpoint 206548499 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨109910847250, 618475290624⟩, 36, [], 36⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109910847250 618475290624 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 46590 (mod 262144): B = 109920284434 (mod 618475290624), clock 36, endpoint 619698701 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨109920284434, 618475290624⟩, 36, [], 36⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109920284434 618475290624 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 46626 (mod 262144): B = 110005219090 (mod 618475290624), clock 36, endpoint 620177537 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨110005219090, 618475290624⟩, 36, [], 36⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110005219090 618475290624 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 46856 (mod 262144): B = 110547857170 (mod 618475290624), clock 36, endpoint 69248531 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨110547857170, 618475290624⟩, 36, [], 36⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110547857170 618475290624 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 47130 (mod 262144): B = 111194304274 (mod 618475290624), clock 36, endpoint 1880643764 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨111194304274, 618475290624⟩, 36, [], 36⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111194304274 618475290624 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 47521 (mod 262144): B = 112116789010 (mod 618475290624), clock 36, endpoint 1896245867 + 10460353203 z. -/
def route271 : Chain :=
  ⟨⟨112116789010, 618475290624⟩, 36, [], 36⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112116789010 618475290624 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 47660 (mod 262144): B = 112444731154 (mod 618475290624), clock 36, endpoint 70436756 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨112444731154, 618475290624⟩, 36, [], 36⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112444731154 618475290624 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 47671 (mod 262144): B = 112470683410 (mod 618475290624), clock 36, endpoint 634077110 + 3486784401 z. -/
def route273 : Chain :=
  ⟨⟨112470683410, 618475290624⟩, 36, [], 36⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112470683410 618475290624 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 47782 (mod 262144): B = 112732565266 (mod 618475290624), clock 36, endpoint 635553524 + 3486784401 z. -/
def route274 : Chain :=
  ⟨⟨112732565266, 618475290624⟩, 36, [], 36⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112732565266 618475290624 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 48086 (mod 262144): B = 113449791250 (mod 618475290624), clock 36, endpoint 213199013 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨113449791250, 618475290624⟩, 36, [], 36⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113449791250 618475290624 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 48094 (mod 262144): B = 113468665618 (mod 618475290624), clock 36, endpoint 213234482 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨113468665618, 618475290624⟩, 36, [], 36⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113468665618 618475290624 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 48300 (mod 262144): B = 113954680594 (mod 618475290624), clock 36, endpoint 214147820 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨113954680594, 618475290624⟩, 36, [], 36⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113954680594 618475290624 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 48337 (mod 262144): B = 114041974546 (mod 618475290624), clock 36, endpoint 642935594 + 3486784401 z. -/
def route278 : Chain :=
  ⟨⟨114041974546, 618475290624⟩, 36, [], 36⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114041974546 618475290624 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 48828 (mod 262144): B = 115200388882 (mod 618475290624), clock 36, endpoint 216488801 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨115200388882, 618475290624⟩, 36, [], 36⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115200388882 618475290624 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 48994 (mod 262144): B = 115592032018 (mod 618475290624), clock 36, endpoint 651674369 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨115592032018, 618475290624⟩, 36, [], 36⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115592032018 618475290624 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 49078 (mod 262144): B = 115790212882 (mod 618475290624), clock 36, endpoint 652791656 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨115790212882, 618475290624⟩, 36, [], 36⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115790212882 618475290624 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 49223 (mod 262144): B = 116132310802 (mod 618475290624), clock 36, endpoint 218240102 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨116132310802, 618475290624⟩, 36, [], 36⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116132310802 618475290624 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 49234 (mod 262144): B = 116158263058 (mod 618475290624), clock 36, endpoint 654866615 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨116158263058, 618475290624⟩, 36, [], 36⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116158263058 618475290624 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 49327 (mod 262144): B = 116377677586 (mod 618475290624), clock 36, endpoint 656103611 + 3486784401 z. -/
def route284 : Chain :=
  ⟨⟨116377677586, 618475290624⟩, 36, [], 36⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116377677586 618475290624 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 49575 (mod 262144): B = 116962782994 (mod 618475290624), clock 36, endpoint 219800756 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨116962782994, 618475290624⟩, 36, [], 36⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116962782994 618475290624 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 49620 (mod 262144): B = 117068951314 (mod 618475290624), clock 36, endpoint 73333424 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨117068951314, 618475290624⟩, 36, [], 36⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117068951314 618475290624 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 49660 (mod 262144): B = 117163323154 (mod 618475290624), clock 36, endpoint 660532853 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨117163323154, 618475290624⟩, 36, [], 36⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117163323154 618475290624 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 49787 (mod 262144): B = 117462953746 (mod 618475290624), clock 36, endpoint 1986666248 + 10460353203 z. -/
def route288 : Chain :=
  ⟨⟨117462953746, 618475290624⟩, 36, [], 36⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117462953746 618475290624 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 49888 (mod 262144): B = 117701242642 (mod 618475290624), clock 36, endpoint 24576500 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨117701242642, 618475290624⟩, 36, [], 36⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117701242642 618475290624 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 50103 (mod 262144): B = 118208491282 (mod 618475290624), clock 36, endpoint 5997826865 + 31381059609 z. -/
def route290 : Chain :=
  ⟨⟨118208491282, 618475290624⟩, 36, [], 36⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118208491282 618475290624 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 50150 (mod 262144): B = 118319378194 (mod 618475290624), clock 36, endpoint 667050356 + 3486784401 z. -/
def route291 : Chain :=
  ⟨⟨118319378194, 618475290624⟩, 36, [], 36⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118319378194 618475290624 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 50249 (mod 262144): B = 118552948498 (mod 618475290624), clock 36, endpoint 222789053 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨118552948498, 618475290624⟩, 36, [], 36⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118552948498 618475290624 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 50279 (mod 262144): B = 118623727378 (mod 618475290624), clock 36, endpoint 222922064 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨118623727378, 618475290624⟩, 36, [], 36⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118623727378 618475290624 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 50483 (mod 262144): B = 119105023762 (mod 618475290624), clock 36, endpoint 671479598 + 3486784401 z. -/
def route294 : Chain :=
  ⟨⟨119105023762, 618475290624⟩, 36, [], 36⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119105023762 618475290624 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 50574 (mod 262144): B = 119319719698 (mod 618475290624), clock 36, endpoint 224229998 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨119319719698, 618475290624⟩, 36, [], 36⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119319719698 618475290624 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 50582 (mod 262144): B = 119338594066 (mod 618475290624), clock 36, endpoint 224265467 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨119338594066, 618475290624⟩, 36, [], 36⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119338594066 618475290624 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 50714 (mod 262144): B = 119650021138 (mod 618475290624), clock 36, endpoint 674552135 + 3486784401 z. -/
def route297 : Chain :=
  ⟨⟨119650021138, 618475290624⟩, 36, [], 36⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119650021138 618475290624 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 51126 (mod 262144): B = 120622051090 (mod 618475290624), clock 36, endpoint 2040096476 + 10460353203 z. -/
def route298 : Chain :=
  ⟨⟨120622051090, 618475290624⟩, 36, [], 36⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120622051090 618475290624 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 51304 (mod 262144): B = 121042005778 (mod 618475290624), clock 36, endpoint 75822194 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨121042005778, 618475290624⟩, 36, [], 36⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121042005778 618475290624 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 51436 (mod 262144): B = 121353432850 (mod 618475290624), clock 36, endpoint 684155477 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨121353432850, 618475290624⟩, 36, [], 36⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121353432850 618475290624 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 51599 (mod 262144): B = 121737998098 (mod 618475290624), clock 36, endpoint 76258172 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨121737998098, 618475290624⟩, 36, [], 36⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121737998098 618475290624 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 51618 (mod 262144): B = 121782824722 (mod 618475290624), clock 36, endpoint 76286252 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨121782824722, 618475290624⟩, 36, [], 36⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121782824722 618475290624 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 51830 (mod 262144): B = 122282995474 (mod 618475290624), clock 36, endpoint 229798694 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨122282995474, 618475290624⟩, 36, [], 36⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122282995474 618475290624 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 52087 (mod 262144): B = 122889334546 (mod 618475290624), clock 36, endpoint 18705990008 + 94143178827 z. -/
def route304 : Chain :=
  ⟨⟨122889334546, 618475290624⟩, 36, [], 36⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122889334546 618475290624 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 52129 (mod 262144): B = 122988424978 (mod 618475290624), clock 36, endpoint 693373088 + 3486784401 z. -/
def route305 : Chain :=
  ⟨⟨122988424978, 618475290624⟩, 36, [], 36⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122988424978 618475290624 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 52228 (mod 262144): B = 123221995282 (mod 618475290624), clock 36, endpoint 231563297 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨123221995282, 618475290624⟩, 36, [], 36⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123221995282 618475290624 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 52324 (mod 262144): B = 123448487698 (mod 618475290624), clock 36, endpoint 695966789 + 3486784401 z. -/
def route307 : Chain :=
  ⟨⟨123448487698, 618475290624⟩, 36, [], 36⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123448487698 618475290624 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 52553 (mod 262144): B = 123988766482 (mod 618475290624), clock 36, endpoint 233004242 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨123988766482, 618475290624⟩, 36, [], 36⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123988766482 618475290624 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 52646 (mod 262144): B = 124208181010 (mod 618475290624), clock 36, endpoint 2100749156 + 10460353203 z. -/
def route309 : Chain :=
  ⟨⟨124208181010, 618475290624⟩, 36, [], 36⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124208181010 618475290624 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 52793 (mod 262144): B = 124554997522 (mod 618475290624), clock 36, endpoint 78022775 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨124554997522, 618475290624⟩, 36, [], 36⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124554997522 618475290624 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 53088 (mod 262144): B = 125250989842 (mod 618475290624), clock 36, endpoint 78458753 + 387420489 z. -/
def route311 : Chain :=
  ⟨⟨125250989842, 618475290624⟩, 36, [], 36⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125250989842 618475290624 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 53495 (mod 262144): B = 126211223314 (mod 618475290624), clock 36, endpoint 237180764 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨126211223314, 618475290624⟩, 36, [], 36⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126211223314 618475290624 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 53595 (mod 262144): B = 126447152914 (mod 618475290624), clock 36, endpoint 2138617181 + 10460353203 z. -/
def route313 : Chain :=
  ⟨⟨126447152914, 618475290624⟩, 36, [], 36⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126447152914 618475290624 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 53768 (mod 262144): B = 126855311122 (mod 618475290624), clock 36, endpoint 79463720 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨126855311122, 618475290624⟩, 36, [], 36⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126855311122 618475290624 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 53878 (mod 262144): B = 127114833682 (mod 618475290624), clock 36, endpoint 716636585 + 3486784401 z. -/
def route315 : Chain :=
  ⟨⟨127114833682, 618475290624⟩, 36, [], 36⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127114833682 618475290624 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 54050 (mod 262144): B = 127520632594 (mod 618475290624), clock 36, endpoint 239641454 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨127520632594, 618475290624⟩, 36, [], 36⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127520632594 618475290624 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 54097 (mod 262144): B = 127631519506 (mod 618475290624), clock 36, endpoint 2158648526 + 10460353203 z. -/
def route317 : Chain :=
  ⟨⟨127631519506, 618475290624⟩, 36, [], 36⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127631519506 618475290624 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 54220 (mod 262144): B = 127921712914 (mod 618475290624), clock 36, endpoint 80131727 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨127921712914, 618475290624⟩, 36, [], 36⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127921712914 618475290624 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 54972 (mod 262144): B = 129695903506 (mod 618475290624), clock 36, endpoint 731187911 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨129695903506, 618475290624⟩, 36, [], 36⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129695903506 618475290624 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 55225 (mod 262144): B = 130292805394 (mod 618475290624), clock 36, endpoint 244851023 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨130292805394, 618475290624⟩, 36, [], 36⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130292805394 618475290624 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 55262 (mod 262144): B = 130380099346 (mod 618475290624), clock 36, endpoint 81671690 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨130380099346, 618475290624⟩, 36, [], 36⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130380099346 618475290624 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 55550 (mod 262144): B = 131059576594 (mod 618475290624), clock 36, endpoint 246291968 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨131059576594, 618475290624⟩, 36, [], 36⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131059576594 618475290624 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 55681 (mod 262144): B = 131368644370 (mod 618475290624), clock 36, endpoint 740618336 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨131368644370, 618475290624⟩, 36, [], 36⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131368644370 618475290624 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 55764 (mod 262144): B = 131564465938 (mod 618475290624), clock 36, endpoint 247240775 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨131564465938, 618475290624⟩, 36, [], 36⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131564465938 618475290624 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 55790 (mod 262144): B = 131625807634 (mod 618475290624), clock 36, endpoint 82452017 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨131625807634, 618475290624⟩, 36, [], 36⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131625807634 618475290624 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 55995 (mod 262144): B = 132109463314 (mod 618475290624), clock 36, endpoint 744794858 + 3486784401 z. -/
def route326 : Chain :=
  ⟨⟨132109463314, 618475290624⟩, 36, [], 36⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132109463314 618475290624 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 56248 (mod 262144): B = 132706365202 (mod 618475290624), clock 36, endpoint 748160018 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨132706365202, 618475290624⟩, 36, [], 36⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132706365202 618475290624 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 56571 (mod 262144): B = 133468417810 (mod 618475290624), clock 36, endpoint 6772106243 + 31381059609 z. -/
def route328 : Chain :=
  ⟨⟨133468417810, 618475290624⟩, 36, [], 36⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133468417810 618475290624 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 56689 (mod 262144): B = 133746814738 (mod 618475290624), clock 36, endpoint 754025771 + 3486784401 z. -/
def route329 : Chain :=
  ⟨⟨133746814738, 618475290624⟩, 36, [], 36⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133746814738 618475290624 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 56753 (mod 262144): B = 133897809682 (mod 618475290624), clock 36, endpoint 6793893326 + 31381059609 z. -/
def route330 : Chain :=
  ⟨⟨133897809682, 618475290624⟩, 36, [], 36⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133897809682 618475290624 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 57120 (mod 262144): B = 134763671314 (mod 618475290624), clock 36, endpoint 2279275544 + 10460353203 z. -/
def route331 : Chain :=
  ⟨⟨134763671314, 618475290624⟩, 36, [], 36⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134763671314 618475290624 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 57179 (mod 262144): B = 134902869778 (mod 618475290624), clock 36, endpoint 760543274 + 3486784401 z. -/
def route332 : Chain :=
  ⟨⟨134902869778, 618475290624⟩, 36, [], 36⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134902869778 618475290624 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 57352 (mod 262144): B = 135311027986 (mod 618475290624), clock 36, endpoint 28253495 + 129140163 z. -/
def route333 : Chain :=
  ⟨⟨135311027986, 618475290624⟩, 36, [], 36⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135311027986 618475290624 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 57537 (mod 262144): B = 135747497746 (mod 618475290624), clock 36, endpoint 255101681 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨135747497746, 618475290624⟩, 36, [], 36⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135747497746 618475290624 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 57734 (mod 262144): B = 136212279058 (mod 618475290624), clock 36, endpoint 767925344 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨136212279058, 618475290624⟩, 36, [], 36⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136212279058 618475290624 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 57743 (mod 262144): B = 136233512722 (mod 618475290624), clock 36, endpoint 256015019 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨136233512722, 618475290624⟩, 36, [], 36⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136233512722 618475290624 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 57988 (mod 262144): B = 136811540242 (mod 618475290624), clock 36, endpoint 2313911414 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨136811540242, 618475290624⟩, 36, [], 36⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136811540242 618475290624 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 58046 (mod 262144): B = 136948379410 (mod 618475290624), clock 36, endpoint 257358422 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨136948379410, 618475290624⟩, 36, [], 36⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136948379410 618475290624 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 58187 (mod 262144): B = 137281040146 (mod 618475290624), clock 36, endpoint 773950709 + 3486784401 z. -/
def route339 : Chain :=
  ⟨⟨137281040146, 618475290624⟩, 36, [], 36⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137281040146 618475290624 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 58289 (mod 262144): B = 137521688338 (mod 618475290624), clock 36, endpoint 775307414 + 3486784401 z. -/
def route340 : Chain :=
  ⟨⟨137521688338, 618475290624⟩, 36, [], 36⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137521688338 618475290624 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 58456 (mod 262144): B = 137915690770 (mod 618475290624), clock 36, endpoint 777528686 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨137915690770, 618475290624⟩, 36, [], 36⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137915690770 618475290624 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 58770 (mod 262144): B = 138656509714 (mod 618475290624), clock 36, endpoint 781705208 + 3486784401 z. -/
def route342 : Chain :=
  ⟨⟨138656509714, 618475290624⟩, 36, [], 36⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138656509714 618475290624 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 59114 (mod 262144): B = 139468107538 (mod 618475290624), clock 36, endpoint 2358842282 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨139468107538, 618475290624⟩, 36, [], 36⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139468107538 618475290624 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 59156 (mod 262144): B = 139567197970 (mod 618475290624), clock 36, endpoint 2360518220 + 10460353203 z. -/
def route344 : Chain :=
  ⟨⟨139567197970, 618475290624⟩, 36, [], 36⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139567197970 618475290624 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 59175 (mod 262144): B = 139612024594 (mod 618475290624), clock 36, endpoint 262364042 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨139612024594, 618475290624⟩, 36, [], 36⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139612024594 618475290624 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 59608 (mod 262144): B = 140633599762 (mod 618475290624), clock 36, endpoint 2378554409 + 10460353203 z. -/
def route346 : Chain :=
  ⟨⟨140633599762, 618475290624⟩, 36, [], 36⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140633599762 618475290624 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 59960 (mod 262144): B = 141464071954 (mod 618475290624), clock 36, endpoint 265844477 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨141464071954, 618475290624⟩, 36, [], 36⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141464071954 618475290624 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 60043 (mod 262144): B = 141659893522 (mod 618475290624), clock 36, endpoint 88737491 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨141659893522, 618475290624⟩, 36, [], 36⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141659893522 618475290624 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 60060 (mod 262144): B = 141700001554 (mod 618475290624), clock 36, endpoint 21569315384 + 94143178827 z. -/
def route349 : Chain :=
  ⟨⟨141700001554, 618475290624⟩, 36, [], 36⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141700001554 618475290624 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 60238 (mod 262144): B = 142119956242 (mod 618475290624), clock 36, endpoint 89025680 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨142119956242, 618475290624⟩, 36, [], 36⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142119956242 618475290624 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 60450 (mod 262144): B = 142620126994 (mod 618475290624), clock 36, endpoint 268016978 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨142620126994, 618475290624⟩, 36, [], 36⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142620126994 618475290624 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 60552 (mod 262144): B = 142860775186 (mod 618475290624), clock 36, endpoint 89489738 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨142860775186, 618475290624⟩, 36, [], 36⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142860775186 618475290624 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 60664 (mod 262144): B = 143125016338 (mod 618475290624), clock 36, endpoint 268965785 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨143125016338, 618475290624⟩, 36, [], 36⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143125016338 618475290624 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 60879 (mod 262144): B = 143632264978 (mod 618475290624), clock 36, endpoint 809757074 + 3486784401 z. -/
def route354 : Chain :=
  ⟨⟨143632264978, 618475290624⟩, 36, [], 36⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143632264978 618475290624 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 61028 (mod 262144): B = 143983800082 (mod 618475290624), clock 36, endpoint 811738928 + 3486784401 z. -/
def route355 : Chain :=
  ⟨⟨143983800082, 618475290624⟩, 36, [], 36⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143983800082 618475290624 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 61265 (mod 262144): B = 144542953234 (mod 618475290624), clock 36, endpoint 2444673809 + 10460353203 z. -/
def route356 : Chain :=
  ⟨⟨144542953234, 618475290624⟩, 36, [], 36⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144542953234 618475290624 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 61450 (mod 262144): B = 144979422994 (mod 618475290624), clock 36, endpoint 2452055879 + 10460353203 z. -/
def route357 : Chain :=
  ⟨⟨144979422994, 618475290624⟩, 36, [], 36⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144979422994 618475290624 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 61794 (mod 262144): B = 145791020818 (mod 618475290624), clock 36, endpoint 7397347619 + 31381059609 z. -/
def route358 : Chain :=
  ⟨⟨145791020818, 618475290624⟩, 36, [], 36⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145791020818 618475290624 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 62008 (mod 262144): B = 146295910162 (mod 618475290624), clock 36, endpoint 824773934 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨146295910162, 618475290624⟩, 36, [], 36⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146295910162 618475290624 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 62710 (mod 262144): B = 147952135954 (mod 618475290624), clock 36, endpoint 834111254 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨147952135954, 618475290624⟩, 36, [], 36⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147952135954 618475290624 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 62950 (mod 262144): B = 148518366994 (mod 618475290624), clock 36, endpoint 7535731502 + 31381059609 z. -/
def route361 : Chain :=
  ⟨⟨148518366994, 618475290624⟩, 36, [], 36⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148518366994 618475290624 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 63076 (mod 262144): B = 148815638290 (mod 618475290624), clock 36, endpoint 2516938292 + 10460353203 z. -/
def route362 : Chain :=
  ⟨⟨148815638290, 618475290624⟩, 36, [], 36⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148815638290 618475290624 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 63308 (mod 262144): B = 149362994962 (mod 618475290624), clock 36, endpoint 31187603 + 129140163 z. -/
def route363 : Chain :=
  ⟨⟨149362994962, 618475290624⟩, 36, [], 36⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149362994962 618475290624 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 63497 (mod 262144): B = 149808901906 (mod 618475290624), clock 36, endpoint 844579163 + 3486784401 z. -/
def route364 : Chain :=
  ⟨⟨149808901906, 618475290624⟩, 36, [], 36⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149808901906 618475290624 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 63516 (mod 262144): B = 149853728530 (mod 618475290624), clock 36, endpoint 844831883 + 3486784401 z. -/
def route365 : Chain :=
  ⟨⟨149853728530, 618475290624⟩, 36, [], 36⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149853728530 618475290624 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 63898 (mod 262144): B = 150754979602 (mod 618475290624), clock 36, endpoint 2549738621 + 10460353203 z. -/
def route366 : Chain :=
  ⟨⟨150754979602, 618475290624⟩, 36, [], 36⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150754979602 618475290624 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 63937 (mod 262144): B = 150846992146 (mod 618475290624), clock 36, endpoint 283477205 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨150846992146, 618475290624⟩, 36, [], 36⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150846992146 618475290624 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 64172 (mod 262144): B = 151401426706 (mod 618475290624), clock 36, endpoint 94839707 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨151401426706, 618475290624⟩, 36, [], 36⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151401426706 618475290624 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 64270 (mod 262144): B = 151632637714 (mod 618475290624), clock 36, endpoint 284953619 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨151632637714, 618475290624⟩, 36, [], 36⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151632637714 618475290624 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 64282 (mod 262144): B = 151660949266 (mod 618475290624), clock 36, endpoint 7695184214 + 31381059609 z. -/
def route370 : Chain :=
  ⟨⟨151660949266, 618475290624⟩, 36, [], 36⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151660949266 618475290624 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 64492 (mod 262144): B = 152156401426 (mod 618475290624), clock 36, endpoint 285937895 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨152156401426, 618475290624⟩, 36, [], 36⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152156401426 618475290624 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 64764 (mod 262144): B = 152798129938 (mod 618475290624), clock 36, endpoint 861431564 + 3486784401 z. -/
def route372 : Chain :=
  ⟨⟨152798129938, 618475290624⟩, 36, [], 36⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152798129938 618475290624 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 65001 (mod 262144): B = 153357283090 (mod 618475290624), clock 36, endpoint 288194636 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨153357283090, 618475290624⟩, 36, [], 36⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153357283090 618475290624 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 65152 (mod 262144): B = 153713536786 (mod 618475290624), clock 36, endpoint 96288041 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨153713536786, 618475290624⟩, 36, [], 36⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153713536786 618475290624 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 65476 (mod 262144): B = 154477948690 (mod 618475290624), clock 36, endpoint 870901895 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨154477948690, 618475290624⟩, 36, [], 36⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154477948690 618475290624 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 65502 (mod 262144): B = 154539290386 (mod 618475290624), clock 36, endpoint 290415908 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨154539290386, 618475290624⟩, 36, [], 36⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154539290386 618475290624 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 65564 (mod 262144): B = 154685566738 (mod 618475290624), clock 36, endpoint 2616217157 + 10460353203 z. -/
def route377 : Chain :=
  ⟨⟨154685566738, 618475290624⟩, 36, [], 36⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154685566738 618475290624 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 65742 (mod 262144): B = 155105521426 (mod 618475290624), clock 36, endpoint 97159997 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨155105521426, 618475290624⟩, 36, [], 36⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155105521426 618475290624 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 65753 (mod 262144): B = 155131473682 (mod 618475290624), clock 36, endpoint 874586279 + 3486784401 z. -/
def route379 : Chain :=
  ⟨⟨155131473682, 618475290624⟩, 36, [], 36⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155131473682 618475290624 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 65824 (mod 262144): B = 155298983698 (mod 618475290624), clock 36, endpoint 291843551 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨155298983698, 618475290624⟩, 36, [], 36⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155298983698 618475290624 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 65839 (mod 262144): B = 155334373138 (mod 618475290624), clock 36, endpoint 875730167 + 3486784401 z. -/
def route381 : Chain :=
  ⟨⟨155334373138, 618475290624⟩, 36, [], 36⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155334373138 618475290624 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 65985 (mod 262144): B = 155678830354 (mod 618475290624), clock 36, endpoint 877672118 + 3486784401 z. -/
def route382 : Chain :=
  ⟨⟨155678830354, 618475290624⟩, 36, [], 36⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155678830354 618475290624 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 66058 (mod 262144): B = 155851058962 (mod 618475290624), clock 36, endpoint 878643092 + 3486784401 z. -/
def route383 : Chain :=
  ⟨⟨155851058962, 618475290624⟩, 36, [], 36⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155851058962 618475290624 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 66465 (mod 262144): B = 156811292434 (mod 618475290624), clock 36, endpoint 884056610 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨156811292434, 618475290624⟩, 36, [], 36⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156811292434 618475290624 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 67233 (mod 262144): B = 158623231762 (mod 618475290624), clock 36, endpoint 894271799 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨158623231762, 618475290624⟩, 36, [], 36⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158623231762 618475290624 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 67822 (mod 262144): B = 160012857106 (mod 618475290624), clock 36, endpoint 300702035 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨160012857106, 618475290624⟩, 36, [], 36⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160012857106 618475290624 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 67857 (mod 262144): B = 160095432466 (mod 618475290624), clock 36, endpoint 2707714919 + 10460353203 z. -/
def route387 : Chain :=
  ⟨⟨160095432466, 618475290624⟩, 36, [], 36⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160095432466 618475290624 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 67914 (mod 262144): B = 160229912338 (mod 618475290624), clock 36, endpoint 301109933 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨160229912338, 618475290624⟩, 36, [], 36⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160229912338 618475290624 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 68023 (mod 262144): B = 160487075602 (mod 618475290624), clock 36, endpoint 2714338829 + 10460353203 z. -/
def route389 : Chain :=
  ⟨⟨160487075602, 618475290624⟩, 36, [], 36⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160487075602 618475290624 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 68065 (mod 262144): B = 160586166034 (mod 618475290624), clock 36, endpoint 905338253 + 3486784401 z. -/
def route390 : Chain :=
  ⟨⟨160586166034, 618475290624⟩, 36, [], 36⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160586166034 618475290624 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 68128 (mod 262144): B = 160734801682 (mod 618475290624), clock 36, endpoint 302058740 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨160734801682, 618475290624⟩, 36, [], 36⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160734801682 618475290624 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 68843 (mod 262144): B = 162421698322 (mod 618475290624), clock 36, endpoint 2747059355 + 10460353203 z. -/
def route392 : Chain :=
  ⟨⟨162421698322, 618475290624⟩, 36, [], 36⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162421698322 618475290624 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 68951 (mod 262144): B = 162676502290 (mod 618475290624), clock 36, endpoint 305707655 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨162676502290, 618475290624⟩, 36, [], 36⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162676502290 618475290624 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 69210 (mod 262144): B = 163287559954 (mod 618475290624), clock 36, endpoint 2761703786 + 10460353203 z. -/
def route394 : Chain :=
  ⟨⟨163287559954, 618475290624⟩, 36, [], 36⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163287559954 618475290624 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 69334 (mod 262144): B = 163580112658 (mod 618475290624), clock 36, endpoint 922217258 + 3486784401 z. -/
def route395 : Chain :=
  ⟨⟨163580112658, 618475290624⟩, 36, [], 36⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163580112658 618475290624 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 69627 (mod 262144): B = 164271386386 (mod 618475290624), clock 36, endpoint 2778343370 + 10460353203 z. -/
def route396 : Chain :=
  ⟨⟨164271386386, 618475290624⟩, 36, [], 36⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164271386386 618475290624 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 69676 (mod 262144): B = 164386991890 (mod 618475290624), clock 36, endpoint 102974024 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨164386991890, 618475290624⟩, 36, [], 36⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164386991890 618475290624 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 69962 (mod 262144): B = 165061750546 (mod 618475290624), clock 36, endpoint 930570302 + 3486784401 z. -/
def route398 : Chain :=
  ⟨⟨165061750546, 618475290624⟩, 36, [], 36⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165061750546 618475290624 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 70143 (mod 262144): B = 165488783122 (mod 618475290624), clock 36, endpoint 310992596 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨165488783122, 618475290624⟩, 36, [], 36⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165488783122 618475290624 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 70345 (mod 262144): B = 165965360914 (mod 618475290624), clock 36, endpoint 2806993784 + 10460353203 z. -/
def route400 : Chain :=
  ⟨⟨165965360914, 618475290624⟩, 36, [], 36⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165965360914 618475290624 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 70363 (mod 262144): B = 166007828242 (mod 618475290624), clock 36, endpoint 2807712038 + 10460353203 z. -/
def route401 : Chain :=
  ⟨⟨166007828242, 618475290624⟩, 36, [], 36⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166007828242 618475290624 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 70391 (mod 262144): B = 166073888530 (mod 618475290624), clock 36, endpoint 2808829325 + 10460353203 z. -/
def route402 : Chain :=
  ⟨⟨166073888530, 618475290624⟩, 36, [], 36⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166073888530 618475290624 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 70471 (mod 262144): B = 166262632210 (mod 618475290624), clock 36, endpoint 937340525 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨166262632210, 618475290624⟩, 36, [], 36⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166262632210 618475290624 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 70478 (mod 262144): B = 166279147282 (mod 618475290624), clock 36, endpoint 312477878 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨166279147282, 618475290624⟩, 36, [], 36⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166279147282 618475290624 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 70616 (mod 262144): B = 166604730130 (mod 618475290624), clock 36, endpoint 313089725 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨166604730130, 618475290624⟩, 36, [], 36⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166604730130 618475290624 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 70747 (mod 262144): B = 166913797906 (mod 618475290624), clock 36, endpoint 8469104465 + 31381059609 z. -/
def route406 : Chain :=
  ⟨⟨166913797906, 618475290624⟩, 36, [], 36⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166913797906 618475290624 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 70840 (mod 262144): B = 167133212434 (mod 618475290624), clock 36, endpoint 942248603 + 3486784401 z. -/
def route407 : Chain :=
  ⟨⟨167133212434, 618475290624⟩, 36, [], 36⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167133212434 618475290624 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 70886 (mod 262144): B = 167241740050 (mod 618475290624), clock 36, endpoint 942860450 + 3486784401 z. -/
def route408 : Chain :=
  ⟨⟨167241740050, 618475290624⟩, 36, [], 36⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167241740050 618475290624 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 71151 (mod 262144): B = 167866953490 (mod 618475290624), clock 36, endpoint 105153914 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨167866953490, 618475290624⟩, 36, [], 36⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167866953490 618475290624 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 71401 (mod 262144): B = 168456777490 (mod 618475290624), clock 36, endpoint 316570160 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨168456777490, 618475290624⟩, 36, [], 36⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168456777490 618475290624 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 71439 (mod 262144): B = 168546430738 (mod 618475290624), clock 36, endpoint 316738640 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨168546430738, 618475290624⟩, 36, [], 36⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168546430738 618475290624 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 71442 (mod 262144): B = 168553508626 (mod 618475290624), clock 36, endpoint 2850767462 + 10460353203 z. -/
def route412 : Chain :=
  ⟨⟨168553508626, 618475290624⟩, 36, [], 36⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168553508626 618475290624 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 71473 (mod 262144): B = 168626646802 (mod 618475290624), clock 36, endpoint 2852004458 + 10460353203 z. -/
def route413 : Chain :=
  ⟨⟨168626646802, 618475290624⟩, 36, [], 36⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168626646802 618475290624 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 71547 (mod 262144): B = 168801234706 (mod 618475290624), clock 36, endpoint 2854957286 + 10460353203 z. -/
def route414 : Chain :=
  ⟨⟨168801234706, 618475290624⟩, 36, [], 36⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168801234706 618475290624 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 71570 (mod 262144): B = 168855498514 (mod 618475290624), clock 36, endpoint 8567625170 + 31381059609 z. -/
def route415 : Chain :=
  ⟨⟨168855498514, 618475290624⟩, 36, [], 36⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168855498514 618475290624 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 71822 (mod 262144): B = 169450041106 (mod 618475290624), clock 36, endpoint 955310213 + 3486784401 z. -/
def route416 : Chain :=
  ⟨⟨169450041106, 618475290624⟩, 36, [], 36⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169450041106 618475290624 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 72124 (mod 262144): B = 170162548498 (mod 618475290624), clock 36, endpoint 319775708 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨170162548498, 618475290624⟩, 36, [], 36⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170162548498 618475290624 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 72209 (mod 262144): B = 170363088658 (mod 618475290624), clock 36, endpoint 960457709 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨170363088658, 618475290624⟩, 36, [], 36⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170363088658 618475290624 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 72225 (mod 262144): B = 170400837394 (mod 618475290624), clock 36, endpoint 2882011574 + 10460353203 z. -/
def route419 : Chain :=
  ⟨⟨170400837394, 618475290624⟩, 36, [], 36⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170400837394 618475290624 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 72519 (mod 262144): B = 171094470418 (mod 618475290624), clock 36, endpoint 2893743083 + 10460353203 z. -/
def route420 : Chain :=
  ⟨⟨171094470418, 618475290624⟩, 36, [], 36⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171094470418 618475290624 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 72546 (mod 262144): B = 171158171410 (mod 618475290624), clock 36, endpoint 2894820464 + 10460353203 z. -/
def route421 : Chain :=
  ⟨⟨171158171410, 618475290624⟩, 36, [], 36⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171158171410 618475290624 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 72595 (mod 262144): B = 171273776914 (mod 618475290624), clock 36, endpoint 321863969 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨171273776914, 618475290624⟩, 36, [], 36⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171273776914 618475290624 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 72833 (mod 262144): B = 171835289362 (mod 618475290624), clock 36, endpoint 2906272649 + 10460353203 z. -/
def route423 : Chain :=
  ⟨⟨171835289362, 618475290624⟩, 36, [], 36⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171835289362 618475290624 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 73041 (mod 262144): B = 172326022930 (mod 618475290624), clock 36, endpoint 971524163 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨172326022930, 618475290624⟩, 36, [], 36⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172326022930 618475290624 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 73449 (mod 262144): B = 173288615698 (mod 618475290624), clock 36, endpoint 976950983 + 3486784401 z. -/
def route425 : Chain :=
  ⟨⟨173288615698, 618475290624⟩, 36, [], 36⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173288615698 618475290624 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 73594 (mod 262144): B = 173630713618 (mod 618475290624), clock 36, endpoint 326293211 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨173630713618, 618475290624⟩, 36, [], 36⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173630713618 618475290624 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 73615 (mod 262144): B = 173680258834 (mod 618475290624), clock 36, endpoint 108795440 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨173680258834, 618475290624⟩, 36, [], 36⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173680258834 618475290624 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 73658 (mod 262144): B = 173781708562 (mod 618475290624), clock 36, endpoint 108858989 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨173781708562, 618475290624⟩, 36, [], 36⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173781708562 618475290624 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 73698 (mod 262144): B = 173876080402 (mod 618475290624), clock 36, endpoint 980262938 + 3486784401 z. -/
def route429 : Chain :=
  ⟨⟨173876080402, 618475290624⟩, 36, [], 36⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173876080402 618475290624 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 73889 (mod 262144): B = 174326705938 (mod 618475290624), clock 36, endpoint 327601145 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨174326705938, 618475290624⟩, 36, [], 36⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174326705938 618475290624 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 73927 (mod 262144): B = 174416359186 (mod 618475290624), clock 36, endpoint 327769625 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨174416359186, 618475290624⟩, 36, [], 36⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174416359186 618475290624 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 74103 (mod 262144): B = 174831595282 (mod 618475290624), clock 36, endpoint 328549952 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨174831595282, 618475290624⟩, 36, [], 36⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174831595282 618475290624 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 74234 (mod 262144): B = 175140663058 (mod 618475290624), clock 36, endpoint 8886530594 + 31381059609 z. -/
def route433 : Chain :=
  ⟨⟨175140663058, 618475290624⟩, 36, [], 36⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175140663058 618475290624 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 74363 (mod 262144): B = 175445012242 (mod 618475290624), clock 36, endpoint 8901973082 + 31381059609 z. -/
def route434 : Chain :=
  ⟨⟨175445012242, 618475290624⟩, 36, [], 36⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175445012242 618475290624 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 74398 (mod 262144): B = 175527587602 (mod 618475290624), clock 36, endpoint 329857886 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨175527587602, 618475290624⟩, 36, [], 36⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175527587602 618475290624 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 74436 (mod 262144): B = 175617240850 (mod 618475290624), clock 36, endpoint 330026366 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨175617240850, 618475290624⟩, 36, [], 36⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175617240850 618475290624 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 74491 (mod 262144): B = 175747002130 (mod 618475290624), clock 36, endpoint 2972431955 + 10460353203 z. -/
def route437 : Chain :=
  ⟨⟨175747002130, 618475290624⟩, 36, [], 36⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175747002130 618475290624 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 74697 (mod 262144): B = 176233017106 (mod 618475290624), clock 36, endpoint 993550664 + 3486784401 z. -/
def route438 : Chain :=
  ⟨⟨176233017106, 618475290624⟩, 36, [], 36⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176233017106 618475290624 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 75110 (mod 262144): B = 177207406354 (mod 618475290624), clock 36, endpoint 333014663 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨177207406354, 618475290624⟩, 36, [], 36⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177207406354 618475290624 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 75480 (mod 262144): B = 178080345874 (mod 618475290624), clock 36, endpoint 111551708 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨178080345874, 618475290624⟩, 36, [], 36⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178080345874 618475290624 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 75675 (mod 262144): B = 178540408594 (mod 618475290624), clock 36, endpoint 3019677203 + 10460353203 z. -/
def route441 : Chain :=
  ⟨⟨178540408594, 618475290624⟩, 36, [], 36⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178540408594 618475290624 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 75857 (mod 262144): B = 178969800466 (mod 618475290624), clock 36, endpoint 3026939564 + 10460353203 z. -/
def route442 : Chain :=
  ⟨⟨178969800466, 618475290624⟩, 36, [], 36⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178969800466 618475290624 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 75899 (mod 262144): B = 179068890898 (mod 618475290624), clock 36, endpoint 1009538498 + 3486784401 z. -/
def route443 : Chain :=
  ⟨⟨179068890898, 618475290624⟩, 36, [], 36⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179068890898 618475290624 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 76184 (mod 262144): B = 179741290258 (mod 618475290624), clock 36, endpoint 112592144 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨179741290258, 618475290624⟩, 36, [], 36⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179741290258 618475290624 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 76446 (mod 262144): B = 180359425810 (mod 618475290624), clock 36, endpoint 1016814161 + 3486784401 z. -/
def route445 : Chain :=
  ⟨⟨180359425810, 618475290624⟩, 36, [], 36⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180359425810 618475290624 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 76655 (mod 262144): B = 180852518674 (mod 618475290624), clock 36, endpoint 113288231 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨180852518674, 618475290624⟩, 36, [], 36⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180852518674 618475290624 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 76798 (mod 262144): B = 181189898002 (mod 618475290624), clock 36, endpoint 1021496123 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨181189898002, 618475290624⟩, 36, [], 36⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181189898002 618475290624 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 76967 (mod 262144): B = 181588619026 (mod 618475290624), clock 36, endpoint 27641087858 + 94143178827 z. -/
def route448 : Chain :=
  ⟨⟨181588619026, 618475290624⟩, 36, [], 36⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181588619026 618475290624 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 77164 (mod 262144): B = 182053400338 (mod 618475290624), clock 36, endpoint 114040478 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨182053400338, 618475290624⟩, 36, [], 36⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182053400338 618475290624 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 77185 (mod 262144): B = 182102945554 (mod 618475290624), clock 36, endpoint 1026643619 + 3486784401 z. -/
def route450 : Chain :=
  ⟨⟨182102945554, 618475290624⟩, 36, [], 36⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182102945554 618475290624 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 77194 (mod 262144): B = 182124179218 (mod 618475290624), clock 36, endpoint 1026763328 + 3486784401 z. -/
def route451 : Chain :=
  ⟨⟨182124179218, 618475290624⟩, 36, [], 36⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182124179218 618475290624 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 77239 (mod 262144): B = 182230347538 (mod 618475290624), clock 36, endpoint 3082085621 + 10460353203 z. -/
def route452 : Chain :=
  ⟨⟨182230347538, 618475290624⟩, 36, [], 36⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182230347538 618475290624 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 77459 (mod 262144): B = 182749392658 (mod 618475290624), clock 36, endpoint 114476456 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨182749392658, 618475290624⟩, 36, [], 36⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182749392658 618475290624 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 77592 (mod 262144): B = 183063179026 (mod 618475290624), clock 36, endpoint 114673016 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨183063179026, 618475290624⟩, 36, [], 36⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183063179026 618475290624 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 77654 (mod 262144): B = 183209455378 (mod 618475290624), clock 36, endpoint 114764645 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨183209455378, 618475290624⟩, 36, [], 36⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183209455378 618475290624 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 77809 (mod 262144): B = 183575146258 (mod 618475290624), clock 36, endpoint 3104830379 + 10460353203 z. -/
def route456 : Chain :=
  ⟨⟨183575146258, 618475290624⟩, 36, [], 36⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183575146258 618475290624 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 78865 (mod 262144): B = 186066562834 (mod 618475290624), clock 36, endpoint 349663115 + 1162261467 z. -/
def route457 : Chain :=
  ⟨⟨186066562834, 618475290624⟩, 36, [], 36⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186066562834 618475290624 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 79084 (mod 262144): B = 186583248658 (mod 618475290624), clock 36, endpoint 1051902269 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨186583248658, 618475290624⟩, 36, [], 36⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186583248658 618475290624 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 79506 (mod 262144): B = 187578871570 (mod 618475290624), clock 36, endpoint 1057515302 + 3486784401 z. -/
def route459 : Chain :=
  ⟨⟨187578871570, 618475290624⟩, 36, [], 36⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187578871570 618475290624 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 79512 (mod 262144): B = 187593027346 (mod 618475290624), clock 36, endpoint 3172785329 + 10460353203 z. -/
def route460 : Chain :=
  ⟨⟨187593027346, 618475290624⟩, 36, [], 36⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187593027346 618475290624 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 79596 (mod 262144): B = 187791208210 (mod 618475290624), clock 36, endpoint 352904132 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨187791208210, 618475290624⟩, 36, [], 36⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187791208210 618475290624 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 79617 (mod 262144): B = 187840753426 (mod 618475290624), clock 36, endpoint 1058991716 + 3486784401 z. -/
def route462 : Chain :=
  ⟨⟨187840753426, 618475290624⟩, 36, [], 36⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187840753426 618475290624 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 79649 (mod 262144): B = 187916250898 (mod 618475290624), clock 36, endpoint 3178252046 + 10460353203 z. -/
def route463 : Chain :=
  ⟨⟨187916250898, 618475290624⟩, 36, [], 36⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187916250898 618475290624 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 79744 (mod 262144): B = 188140384018 (mod 618475290624), clock 36, endpoint 39284480 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨188140384018, 618475290624⟩, 36, [], 36⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188140384018 618475290624 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 79803 (mod 262144): B = 188279582482 (mod 618475290624), clock 36, endpoint 3184397120 + 10460353203 z. -/
def route465 : Chain :=
  ⟨⟨188279582482, 618475290624⟩, 36, [], 36⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188279582482 618475290624 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 79985 (mod 262144): B = 188708974354 (mod 618475290624), clock 36, endpoint 3191659481 + 10460353203 z. -/
def route466 : Chain :=
  ⟨⟨188708974354, 618475290624⟩, 36, [], 36⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188708974354 618475290624 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 80067 (mod 262144): B = 188902436626 (mod 618475290624), clock 36, endpoint 354992393 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨188902436626, 618475290624⟩, 36, [], 36⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188902436626 618475290624 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 80086 (mod 262144): B = 188947263250 (mod 618475290624), clock 36, endpoint 355076633 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨188947263250, 618475290624⟩, 36, [], 36⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188947263250 618475290624 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 80246 (mod 262144): B = 189324750610 (mod 618475290624), clock 36, endpoint 1067358062 + 3486784401 z. -/
def route469 : Chain :=
  ⟨⟨189324750610, 618475290624⟩, 36, [], 36⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189324750610 618475290624 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 80385 (mod 262144): B = 189652692754 (mod 618475290624), clock 36, endpoint 1069206905 + 3486784401 z. -/
def route470 : Chain :=
  ⟨⟨189652692754, 618475290624⟩, 36, [], 36⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189652692754 618475290624 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 80394 (mod 262144): B = 189673926418 (mod 618475290624), clock 36, endpoint 1069326614 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨189673926418, 618475290624⟩, 36, [], 36⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189673926418 618475290624 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 80423 (mod 262144): B = 189742346002 (mod 618475290624), clock 36, endpoint 1069712345 + 3486784401 z. -/
def route472 : Chain :=
  ⟨⟨189742346002, 618475290624⟩, 36, [], 36⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189742346002 618475290624 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 80986 (mod 262144): B = 191070629650 (mod 618475290624), clock 36, endpoint 1077200822 + 3486784401 z. -/
def route473 : Chain :=
  ⟨⟨191070629650, 618475290624⟩, 36, [], 36⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191070629650 618475290624 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 81058 (mod 262144): B = 191240498962 (mod 618475290624), clock 36, endpoint 359386166 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨191240498962, 618475290624⟩, 36, [], 36⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191240498962 618475290624 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 81162 (mod 262144): B = 191485865746 (mod 618475290624), clock 36, endpoint 1079541803 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨191485865746, 618475290624⟩, 36, [], 36⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191485865746 618475290624 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 81172 (mod 262144): B = 191509458706 (mod 618475290624), clock 36, endpoint 359891606 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨191509458706, 618475290624⟩, 36, [], 36⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191509458706 618475290624 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 81208 (mod 262144): B = 191594393362 (mod 618475290624), clock 36, endpoint 9721382852 + 31381059609 z. -/
def route477 : Chain :=
  ⟨⟨191594393362, 618475290624⟩, 36, [], 36⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191594393362 618475290624 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 81399 (mod 262144): B = 192045018898 (mod 618475290624), clock 36, endpoint 360898049 + 1162261467 z. -/
def route478 : Chain :=
  ⟨⟨192045018898, 618475290624⟩, 36, [], 36⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192045018898 618475290624 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 81495 (mod 262144): B = 192271511314 (mod 618475290624), clock 36, endpoint 1083971045 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨192271511314, 618475290624⟩, 36, [], 36⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192271511314 618475290624 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 81624 (mod 262144): B = 192575860498 (mod 618475290624), clock 36, endpoint 361895627 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨192575860498, 618475290624⟩, 36, [], 36⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192575860498 618475290624 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 81938 (mod 262144): B = 193316679442 (mod 618475290624), clock 36, endpoint 9808770593 + 31381059609 z. -/
def route481 : Chain :=
  ⟨⟨193316679442, 618475290624⟩, 36, [], 36⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193316679442 618475290624 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 81994 (mod 262144): B = 193448800018 (mod 618475290624), clock 36, endpoint 1090608257 + 3486784401 z. -/
def route482 : Chain :=
  ⟨⟨193448800018, 618475290624⟩, 36, [], 36⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193448800018 618475290624 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 82026 (mod 262144): B = 193524297490 (mod 618475290624), clock 36, endpoint 3273101669 + 10460353203 z. -/
def route483 : Chain :=
  ⟨⟨193524297490, 618475290624⟩, 36, [], 36⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193524297490 618475290624 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 82076 (mod 262144): B = 193642262290 (mod 618475290624), clock 36, endpoint 363899648 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨193642262290, 618475290624⟩, 36, [], 36⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193642262290 618475290624 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 82140 (mod 262144): B = 193793257234 (mod 618475290624), clock 36, endpoint 121394468 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨193793257234, 618475290624⟩, 36, [], 36⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193793257234 618475290624 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 82257 (mod 262144): B = 194069294866 (mod 618475290624), clock 36, endpoint 29540873522 + 94143178827 z. -/
def route486 : Chain :=
  ⟨⟨194069294866, 618475290624⟩, 36, [], 36⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194069294866 618475290624 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 82470 (mod 262144): B = 194571824914 (mod 618475290624), clock 36, endpoint 3290818637 + 10460353203 z. -/
def route487 : Chain :=
  ⟨⟨194571824914, 618475290624⟩, 36, [], 36⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194571824914 618475290624 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 82471 (mod 262144): B = 194574184210 (mod 618475290624), clock 36, endpoint 3290858543 + 10460353203 z. -/
def route488 : Chain :=
  ⟨⟨194574184210, 618475290624⟩, 36, [], 36⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194574184210 618475290624 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 82574 (mod 262144): B = 194817191698 (mod 618475290624), clock 36, endpoint 366107618 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨194817191698, 618475290624⟩, 36, [], 36⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194817191698 618475290624 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 83401 (mod 262144): B = 196768329490 (mod 618475290624), clock 36, endpoint 1109322803 + 3486784401 z. -/
def route490 : Chain :=
  ⟨⟨196768329490, 618475290624⟩, 36, [], 36⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196768329490 618475290624 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 83603 (mod 262144): B = 197244907282 (mod 618475290624), clock 36, endpoint 370669871 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨197244907282, 618475290624⟩, 36, [], 36⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197244907282 618475290624 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 83626 (mod 262144): B = 197299171090 (mod 618475290624), clock 36, endpoint 3336946598 + 10460353203 z. -/
def route492 : Chain :=
  ⟨⟨197299171090, 618475290624⟩, 36, [], 36⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197299171090 618475290624 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 83898 (mod 262144): B = 197940899602 (mod 618475290624), clock 36, endpoint 371977805 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨197940899602, 618475290624⟩, 36, [], 36⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197940899602 618475290624 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 84664 (mod 262144): B = 199748120338 (mod 618475290624), clock 36, endpoint 375374000 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨199748120338, 618475290624⟩, 36, [], 36⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199748120338 618475290624 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 84982 (mod 262144): B = 200498376466 (mod 618475290624), clock 36, endpoint 1130351726 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨200498376466, 618475290624⟩, 36, [], 36⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200498376466 618475290624 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 85062 (mod 262144): B = 200687120146 (mod 618475290624), clock 36, endpoint 377138603 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨200687120146, 618475290624⟩, 36, [], 36⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200687120146 618475290624 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 85118 (mod 262144): B = 200819240722 (mod 618475290624), clock 36, endpoint 125795630 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨200819240722, 618475290624⟩, 36, [], 36⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200819240722 618475290624 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 85273 (mod 262144): B = 201184931602 (mod 618475290624), clock 36, endpoint 3402666974 + 10460353203 z. -/
def route498 : Chain :=
  ⟨⟨201184931602, 618475290624⟩, 36, [], 36⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201184931602 618475290624 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 85449 (mod 262144): B = 201600167698 (mod 618475290624), clock 36, endpoint 3409689917 + 10460353203 z. -/
def route499 : Chain :=
  ⟨⟨201600167698, 618475290624⟩, 36, [], 36⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201600167698 618475290624 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 85841 (mod 262144): B = 202525011730 (mod 618475290624), clock 36, endpoint 10275995765 + 31381059609 z. -/
def route500 : Chain :=
  ⟨⟨202525011730, 618475290624⟩, 36, [], 36⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202525011730 618475290624 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 86042 (mod 262144): B = 202999230226 (mod 618475290624), clock 36, endpoint 381483605 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨202999230226, 618475290624⟩, 36, [], 36⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202999230226 618475290624 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 86138 (mod 262144): B = 203225722642 (mod 618475290624), clock 36, endpoint 1145727713 + 3486784401 z. -/
def route502 : Chain :=
  ⟨⟨203225722642, 618475290624⟩, 36, [], 36⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203225722642 618475290624 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 86225 (mod 262144): B = 203430981394 (mod 618475290624), clock 36, endpoint 3440654705 + 10460353203 z. -/
def route503 : Chain :=
  ⟨⟨203430981394, 618475290624⟩, 36, [], 36⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203430981394 618475290624 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 86433 (mod 262144): B = 203921714962 (mod 618475290624), clock 36, endpoint 10346863637 + 31381059609 z. -/
def route504 : Chain :=
  ⟨⟨203921714962, 618475290624⟩, 36, [], 36⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203921714962 618475290624 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 86471 (mod 262144): B = 204011368210 (mod 618475290624), clock 36, endpoint 1150156955 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨204011368210, 618475290624⟩, 36, [], 36⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204011368210 618475290624 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 86600 (mod 262144): B = 204315717394 (mod 618475290624), clock 36, endpoint 383957597 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨204315717394, 618475290624⟩, 36, [], 36⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204315717394 618475290624 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 86712 (mod 262144): B = 204579958546 (mod 618475290624), clock 36, endpoint 1153362503 + 3486784401 z. -/
def route507 : Chain :=
  ⟨⟨204579958546, 618475290624⟩, 36, [], 36⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204579958546 618475290624 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 86884 (mod 262144): B = 204985757458 (mod 618475290624), clock 36, endpoint 385216760 + 1162261467 z. -/
def route508 : Chain :=
  ⟨⟨204985757458, 618475290624⟩, 36, [], 36⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204985757458 618475290624 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 86980 (mod 262144): B = 205212249874 (mod 618475290624), clock 36, endpoint 1156927178 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨205212249874, 618475290624⟩, 36, [], 36⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205212249874 618475290624 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 87002 (mod 262144): B = 205264154386 (mod 618475290624), clock 36, endpoint 3471659399 + 10460353203 z. -/
def route510 : Chain :=
  ⟨⟨205264154386, 618475290624⟩, 36, [], 36⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205264154386 618475290624 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 87097 (mod 262144): B = 205488287506 (mod 618475290624), clock 36, endpoint 128720378 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨205488287506, 618475290624⟩, 36, [], 36⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205488287506 618475290624 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 87217 (mod 262144): B = 205771403026 (mod 618475290624), clock 36, endpoint 10440715682 + 31381059609 z. -/
def route512 : Chain :=
  ⟨⟨205771403026, 618475290624⟩, 36, [], 36⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205771403026 618475290624 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 87316 (mod 262144): B = 206004973330 (mod 618475290624), clock 36, endpoint 1161396326 + 3486784401 z. -/
def route513 : Chain :=
  ⟨⟨206004973330, 618475290624⟩, 36, [], 36⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206004973330 618475290624 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 87451 (mod 262144): B = 206323478290 (mod 618475290624), clock 36, endpoint 1163191961 + 3486784401 z. -/
def route514 : Chain :=
  ⟨⟨206323478290, 618475290624⟩, 36, [], 36⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206323478290 618475290624 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 87550 (mod 262144): B = 206557048594 (mod 618475290624), clock 36, endpoint 388169588 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨206557048594, 618475290624⟩, 36, [], 36⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206557048594 618475290624 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 87818 (mod 262144): B = 207189339922 (mod 618475290624), clock 36, endpoint 389357813 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨207189339922, 618475290624⟩, 36, [], 36⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207189339922 618475290624 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 88417 (mod 262144): B = 208602558226 (mod 618475290624), clock 36, endpoint 3528122258 + 10460353203 z. -/
def route517 : Chain :=
  ⟨⟨208602558226, 618475290624⟩, 36, [], 36⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208602558226 618475290624 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 88527 (mod 262144): B = 208862080786 (mod 618475290624), clock 36, endpoint 1177503866 + 3486784401 z. -/
def route518 : Chain :=
  ⟨⟨208862080786, 618475290624⟩, 36, [], 36⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208862080786 618475290624 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 88641 (mod 262144): B = 209131040530 (mod 618475290624), clock 36, endpoint 393006728 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨209131040530, 618475290624⟩, 36, [], 36⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209131040530 618475290624 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 89372 (mod 262144): B = 210855685906 (mod 618475290624), clock 36, endpoint 396247745 + 1162261467 z. -/
def route520 : Chain :=
  ⟨⟨210855685906, 618475290624⟩, 36, [], 36⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210855685906 618475290624 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 89376 (mod 262144): B = 210865123090 (mod 618475290624), clock 36, endpoint 1188796439 + 3486784401 z. -/
def route521 : Chain :=
  ⟨⟨210865123090, 618475290624⟩, 36, [], 36⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210865123090 618475290624 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 89809 (mod 262144): B = 211886698258 (mod 618475290624), clock 36, endpoint 10751002040 + 31381059609 z. -/
def route522 : Chain :=
  ⟨⟨211886698258, 618475290624⟩, 36, [], 36⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211886698258 618475290624 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 89958 (mod 262144): B = 212238233362 (mod 618475290624), clock 36, endpoint 1196537636 + 3486784401 z. -/
def route523 : Chain :=
  ⟨⟨212238233362, 618475290624⟩, 36, [], 36⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212238233362 618475290624 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 90038 (mod 262144): B = 212426977042 (mod 618475290624), clock 36, endpoint 399200573 + 1162261467 z. -/
def route524 : Chain :=
  ⟨⟨212426977042, 618475290624⟩, 36, [], 36⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212426977042 618475290624 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 90094 (mod 262144): B = 212559097618 (mod 618475290624), clock 36, endpoint 133149620 + 387420489 z. -/
def route525 : Chain :=
  ⟨⟨212559097618, 618475290624⟩, 36, [], 36⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212559097618 618475290624 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 90142 (mod 262144): B = 212672343826 (mod 618475290624), clock 36, endpoint 97117786964 + 282429536481 z. -/
def route526 : Chain :=
  ⟨⟨212672343826, 618475290624⟩, 36, [], 36⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212672343826 618475290624 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 90406 (mod 262144): B = 213295197970 (mod 618475290624), clock 36, endpoint 3607489487 + 10460353203 z. -/
def route527 : Chain :=
  ⟨⟨213295197970, 618475290624⟩, 36, [], 36⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213295197970 618475290624 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 90628 (mod 262144): B = 213818961682 (mod 618475290624), clock 36, endpoint 3616347971 + 10460353203 z. -/
def route528 : Chain :=
  ⟨⟨213818961682, 618475290624⟩, 36, [], 36⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213818961682 618475290624 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 90689 (mod 262144): B = 213962878738 (mod 618475290624), clock 36, endpoint 1206260687 + 3486784401 z. -/
def route529 : Chain :=
  ⟨⟨213962878738, 618475290624⟩, 36, [], 36⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213962878738 618475290624 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 90785 (mod 262144): B = 214189371154 (mod 618475290624), clock 36, endpoint 3622612754 + 10460353203 z. -/
def route530 : Chain :=
  ⟨⟨214189371154, 618475290624⟩, 36, [], 36⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214189371154 618475290624 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 90834 (mod 262144): B = 214304976658 (mod 618475290624), clock 36, endpoint 402729779 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨214304976658, 618475290624⟩, 36, [], 36⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214304976658 618475290624 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 90865 (mod 262144): B = 214378114834 (mod 618475290624), clock 36, endpoint 1208601668 + 3486784401 z. -/
def route532 : Chain :=
  ⟨⟨214378114834, 618475290624⟩, 36, [], 36⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214378114834 618475290624 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 90938 (mod 262144): B = 214550343442 (mod 618475290624), clock 36, endpoint 1209572642 + 3486784401 z. -/
def route533 : Chain :=
  ⟨⟨214550343442, 618475290624⟩, 36, [], 36⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214550343442 618475290624 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 91056 (mod 262144): B = 214828740370 (mod 618475290624), clock 36, endpoint 44857118 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨214828740370, 618475290624⟩, 36, [], 36⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214828740370 618475290624 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 91112 (mod 262144): B = 214960860946 (mod 618475290624), clock 36, endpoint 134654114 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨214960860946, 618475290624⟩, 36, [], 36⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214960860946 618475290624 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 91305 (mod 262144): B = 215416205074 (mod 618475290624), clock 36, endpoint 404818040 + 1162261467 z. -/
def route536 : Chain :=
  ⟨⟨215416205074, 618475290624⟩, 36, [], 36⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215416205074 618475290624 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 91386 (mod 262144): B = 215607308050 (mod 618475290624), clock 36, endpoint 32819350547 + 94143178827 z. -/
def route537 : Chain :=
  ⟨⟨215607308050, 618475290624⟩, 36, [], 36⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215607308050 618475290624 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 91564 (mod 262144): B = 216027262738 (mod 618475290624), clock 36, endpoint 135322121 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨216027262738, 618475290624⟩, 36, [], 36⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216027262738 618475290624 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 91619 (mod 262144): B = 216157024018 (mod 618475290624), clock 36, endpoint 406210214 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨216157024018, 618475290624⟩, 36, [], 36⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216157024018 618475290624 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 91761 (mod 262144): B = 216492044050 (mod 618475290624), clock 36, endpoint 1220519387 + 3486784401 z. -/
def route540 : Chain :=
  ⟨⟨216492044050, 618475290624⟩, 36, [], 36⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216492044050 618475290624 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 91852 (mod 262144): B = 216706739986 (mod 618475290624), clock 36, endpoint 407243261 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨216706739986, 618475290624⟩, 36, [], 36⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216706739986 618475290624 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 92180 (mod 262144): B = 217480589074 (mod 618475290624), clock 36, endpoint 408697508 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨217480589074, 618475290624⟩, 36, [], 36⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217480589074 618475290624 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 92507 (mod 262144): B = 218252078866 (mod 618475290624), clock 36, endpoint 410147318 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨218252078866, 618475290624⟩, 36, [], 36⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218252078866 618475290624 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 92520 (mod 262144): B = 218282749714 (mod 618475290624), clock 36, endpoint 136734986 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨218282749714, 618475290624⟩, 36, [], 36⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218282749714 618475290624 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 92712 (mod 262144): B = 218735734546 (mod 618475290624), clock 36, endpoint 45672914 + 129140163 z. -/
def route545 : Chain :=
  ⟨⟨218735734546, 618475290624⟩, 36, [], 36⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218735734546 618475290624 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 92832 (mod 262144): B = 219018850066 (mod 618475290624), clock 36, endpoint 411588263 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨219018850066, 618475290624⟩, 36, [], 36⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219018850066 618475290624 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 92842 (mod 262144): B = 219042443026 (mod 618475290624), clock 36, endpoint 3704693390 + 10460353203 z. -/
def route547 : Chain :=
  ⟨⟨219042443026, 618475290624⟩, 36, [], 36⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219042443026 618475290624 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 92913 (mod 262144): B = 219209953042 (mod 618475290624), clock 36, endpoint 3707526512 + 10460353203 z. -/
def route548 : Chain :=
  ⟨⟨219209953042, 618475290624⟩, 36, [], 36⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219209953042 618475290624 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 93084 (mod 262144): B = 219613392658 (mod 618475290624), clock 36, endpoint 412705550 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨219613392658, 618475290624⟩, 36, [], 36⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219613392658 618475290624 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 93353 (mod 262144): B = 220248043282 (mod 618475290624), clock 36, endpoint 1241694623 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨220248043282, 618475290624⟩, 36, [], 36⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220248043282 618475290624 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 93467 (mod 262144): B = 220517003026 (mod 618475290624), clock 36, endpoint 3729632816 + 10460353203 z. -/
def route551 : Chain :=
  ⟨⟨220517003026, 618475290624⟩, 36, [], 36⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220517003026 618475290624 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 93705 (mod 262144): B = 221078515474 (mod 618475290624), clock 36, endpoint 1246376585 + 3486784401 z. -/
def route552 : Chain :=
  ⟨⟨221078515474, 618475290624⟩, 36, [], 36⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221078515474 618475290624 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 93990 (mod 262144): B = 221750914834 (mod 618475290624), clock 36, endpoint 1250167376 + 3486784401 z. -/
def route553 : Chain :=
  ⟨⟨221750914834, 618475290624⟩, 36, [], 36⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221750914834 618475290624 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 94440 (mod 262144): B = 222812598034 (mod 618475290624), clock 36, endpoint 3768458519 + 10460353203 z. -/
def route554 : Chain :=
  ⟨⟨222812598034, 618475290624⟩, 36, [], 36⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222812598034 618475290624 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 94609 (mod 262144): B = 223211319058 (mod 618475290624), clock 36, endpoint 101930457611 + 282429536481 z. -/
def route555 : Chain :=
  ⟨⟨223211319058, 618475290624⟩, 36, [], 36⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223211319058 618475290624 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 94838 (mod 262144): B = 223751597842 (mod 618475290624), clock 36, endpoint 420482216 + 1162261467 z. -/
def route556 : Chain :=
  ⟨⟨223751597842, 618475290624⟩, 36, [], 36⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223751597842 618475290624 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 94842 (mod 262144): B = 223761035026 (mod 618475290624), clock 36, endpoint 1261499852 + 3486784401 z. -/
def route557 : Chain :=
  ⟨⟨223761035026, 618475290624⟩, 36, [], 36⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223761035026 618475290624 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 95146 (mod 262144): B = 224478261010 (mod 618475290624), clock 36, endpoint 1265543363 + 3486784401 z. -/
def route558 : Chain :=
  ⟨⟨224478261010, 618475290624⟩, 36, [], 36⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224478261010 618475290624 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 95313 (mod 262144): B = 224872263442 (mod 618475290624), clock 36, endpoint 1267764635 + 3486784401 z. -/
def route559 : Chain :=
  ⟨⟨224872263442, 618475290624⟩, 36, [], 36⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224872263442 618475290624 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 95384 (mod 262144): B = 225039773458 (mod 618475290624), clock 36, endpoint 140967668 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨225039773458, 618475290624⟩, 36, [], 36⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225039773458 618475290624 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 95761 (mod 262144): B = 225929228050 (mod 618475290624), clock 36, endpoint 3821170484 + 10460353203 z. -/
def route561 : Chain :=
  ⟨⟨225929228050, 618475290624⟩, 36, [], 36⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225929228050 618475290624 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 96090 (mod 262144): B = 226705436434 (mod 618475290624), clock 36, endpoint 1278099533 + 3486784401 z. -/
def route562 : Chain :=
  ⟨⟨226705436434, 618475290624⟩, 36, [], 36⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226705436434 618475290624 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 96105 (mod 262144): B = 226740825874 (mod 618475290624), clock 36, endpoint 426099683 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨226740825874, 618475290624⟩, 36, [], 36⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226740825874 618475290624 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 96177 (mod 262144): B = 226910695186 (mod 618475290624), clock 36, endpoint 3837770165 + 10460353203 z. -/
def route564 : Chain :=
  ⟨⟨226910695186, 618475290624⟩, 36, [], 36⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226910695186 618475290624 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 96327 (mod 262144): B = 227264589586 (mod 618475290624), clock 36, endpoint 427083959 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨227264589586, 618475290624⟩, 36, [], 36⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227264589586 618475290624 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 96540 (mod 262144): B = 227767119634 (mod 618475290624), clock 36, endpoint 142676111 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨227767119634, 618475290624⟩, 36, [], 36⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227767119634 618475290624 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 96890 (mod 262144): B = 228592873234 (mod 618475290624), clock 36, endpoint 3866221064 + 10460353203 z. -/
def route567 : Chain :=
  ⟨⟨228592873234, 618475290624⟩, 36, [], 36⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228592873234 618475290624 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 97068 (mod 262144): B = 229012827922 (mod 618475290624), clock 36, endpoint 143456438 + 387420489 z. -/
def route568 : Chain :=
  ⟨⟨229012827922, 618475290624⟩, 36, [], 36⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229012827922 618475290624 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 97337 (mod 262144): B = 229647478546 (mod 618475290624), clock 36, endpoint 431561972 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨229647478546, 618475290624⟩, 36, [], 36⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229647478546 618475290624 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 97633 (mod 262144): B = 230345830162 (mod 618475290624), clock 36, endpoint 3895869050 + 10460353203 z. -/
def route570 : Chain :=
  ⟨⟨230345830162, 618475290624⟩, 36, [], 36⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230345830162 618475290624 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 98153 (mod 262144): B = 231572664082 (mod 618475290624), clock 36, endpoint 1305539552 + 3486784401 z. -/
def route571 : Chain :=
  ⟨⟨231572664082, 618475290624⟩, 36, [], 36⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231572664082 618475290624 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 98176 (mod 262144): B = 231626927890 (mod 618475290624), clock 36, endpoint 145093943 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨231626927890, 618475290624⟩, 36, [], 36⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231626927890 618475290624 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 98329 (mod 262144): B = 231987900178 (mod 618475290624), clock 36, endpoint 1307880533 + 3486784401 z. -/
def route573 : Chain :=
  ⟨⟨231987900178, 618475290624⟩, 36, [], 36⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231987900178 618475290624 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 98762 (mod 262144): B = 233009475346 (mod 618475290624), clock 36, endpoint 11822758886 + 31381059609 z. -/
def route574 : Chain :=
  ⟨⟨233009475346, 618475290624⟩, 36, [], 36⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233009475346 618475290624 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 98983 (mod 262144): B = 233530879762 (mod 618475290624), clock 36, endpoint 438859802 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨233530879762, 618475290624⟩, 36, [], 36⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233530879762 618475290624 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 99004 (mod 262144): B = 233580424978 (mod 618475290624), clock 36, endpoint 146317637 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨233580424978, 618475290624⟩, 36, [], 36⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233580424978 618475290624 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 99047 (mod 262144): B = 233681874706 (mod 618475290624), clock 36, endpoint 146381186 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨233681874706, 618475290624⟩, 36, [], 36⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233681874706 618475290624 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 99083 (mod 262144): B = 233766809362 (mod 618475290624), clock 36, endpoint 439303169 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨233766809362, 618475290624⟩, 36, [], 36⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233766809362 618475290624 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 99556 (mod 262144): B = 234882756370 (mod 618475290624), clock 36, endpoint 147133433 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨234882756370, 618475290624⟩, 36, [], 36⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234882756370 618475290624 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 99680 (mod 262144): B = 235175309074 (mod 618475290624), clock 36, endpoint 1325850221 + 3486784401 z. -/
def route580 : Chain :=
  ⟨⟨235175309074, 618475290624⟩, 36, [], 36⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235175309074 618475290624 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 99738 (mod 262144): B = 235312148242 (mod 618475290624), clock 36, endpoint 3979865036 + 10460353203 z. -/
def route581 : Chain :=
  ⟨⟨235312148242, 618475290624⟩, 36, [], 36⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235312148242 618475290624 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 99787 (mod 262144): B = 235427753746 (mod 618475290624), clock 36, endpoint 442424477 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨235427753746, 618475290624⟩, 36, [], 36⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235427753746 618475290624 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 99858 (mod 262144): B = 235595263762 (mod 618475290624), clock 36, endpoint 3984653405 + 10460353203 z. -/
def route583 : Chain :=
  ⟨⟨235595263762, 618475290624⟩, 36, [], 36⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235595263762 618475290624 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 100011 (mod 262144): B = 235956236050 (mod 618475290624), clock 36, endpoint 1330252859 + 3486784401 z. -/
def route584 : Chain :=
  ⟨⟨235956236050, 618475290624⟩, 36, [], 36⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235956236050 618475290624 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 100046 (mod 262144): B = 236038811410 (mod 618475290624), clock 36, endpoint 147857600 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨236038811410, 618475290624⟩, 36, [], 36⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236038811410 618475290624 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 100362 (mod 262144): B = 236784348946 (mod 618475290624), clock 36, endpoint 12014293673 + 31381059609 z. -/
def route586 : Chain :=
  ⟨⟨236784348946, 618475290624⟩, 36, [], 36⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236784348946 618475290624 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 100377 (mod 262144): B = 236819738386 (mod 618475290624), clock 36, endpoint 4005363107 + 10460353203 z. -/
def route587 : Chain :=
  ⟨⟨236819738386, 618475290624⟩, 36, [], 36⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236819738386 618475290624 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 100574 (mod 262144): B = 237284519698 (mod 618475290624), clock 36, endpoint 148637927 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨237284519698, 618475290624⟩, 36, [], 36⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237284519698 618475290624 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 101007 (mod 262144): B = 238306094866 (mod 618475290624), clock 36, endpoint 149277854 + 387420489 z. -/
def route589 : Chain :=
  ⟨⟨238306094866, 618475290624⟩, 36, [], 36⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238306094866 618475290624 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 101121 (mod 262144): B = 238575054610 (mod 618475290624), clock 36, endpoint 1345016999 + 3486784401 z. -/
def route590 : Chain :=
  ⟨⟨238575054610, 618475290624⟩, 36, [], 36⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238575054610 618475290624 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 101131 (mod 262144): B = 238598647570 (mod 618475290624), clock 36, endpoint 1345150010 + 3486784401 z. -/
def route591 : Chain :=
  ⟨⟨238598647570, 618475290624⟩, 36, [], 36⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238598647570 618475290624 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 101150 (mod 262144): B = 238643474194 (mod 618475290624), clock 36, endpoint 1345402730 + 3486784401 z. -/
def route592 : Chain :=
  ⟨⟨238643474194, 618475290624⟩, 36, [], 36⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238643474194 618475290624 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 101414 (mod 262144): B = 239266328338 (mod 618475290624), clock 36, endpoint 449638067 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨239266328338, 618475290624⟩, 36, [], 36⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239266328338 618475290624 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 101528 (mod 262144): B = 239535288082 (mod 618475290624), clock 36, endpoint 450143507 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨239535288082, 618475290624⟩, 36, [], 36⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239535288082 618475290624 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 101988 (mod 262144): B = 240620564242 (mod 618475290624), clock 36, endpoint 452182997 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨240620564242, 618475290624⟩, 36, [], 36⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240620564242 618475290624 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 102306 (mod 262144): B = 241370820370 (mod 618475290624), clock 36, endpoint 1360778717 + 3486784401 z. -/
def route596 : Chain :=
  ⟨⟨241370820370, 618475290624⟩, 36, [], 36⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241370820370 618475290624 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 102346 (mod 262144): B = 241465192210 (mod 618475290624), clock 36, endpoint 4083932270 + 10460353203 z. -/
def route597 : Chain :=
  ⟨⟨241465192210, 618475290624⟩, 36, [], 36⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241465192210 618475290624 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 102472 (mod 262144): B = 241762463506 (mod 618475290624), clock 36, endpoint 151442966 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨241762463506, 618475290624⟩, 36, [], 36⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241762463506 618475290624 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 102555 (mod 262144): B = 241958285074 (mod 618475290624), clock 36, endpoint 1364090672 + 3486784401 z. -/
def route599 : Chain :=
  ⟨⟨241958285074, 618475290624⟩, 36, [], 36⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241958285074 618475290624 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 102762 (mod 262144): B = 242446659346 (mod 618475290624), clock 36, endpoint 36904787561 + 94143178827 z. -/
def route600 : Chain :=
  ⟨⟨242446659346, 618475290624⟩, 36, [], 36⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242446659346 618475290624 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 102968 (mod 262144): B = 242932674322 (mod 618475290624), clock 36, endpoint 456527999 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨242932674322, 618475290624⟩, 36, [], 36⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242932674322 618475290624 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 103351 (mod 262144): B = 243836284690 (mod 618475290624), clock 36, endpoint 4124034866 + 10460353203 z. -/
def route602 : Chain :=
  ⟨⟨243836284690, 618475290624⟩, 36, [], 36⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243836284690 618475290624 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 103495 (mod 262144): B = 244176023314 (mod 618475290624), clock 36, endpoint 152954849 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨244176023314, 618475290624⟩, 36, [], 36⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244176023314 618475290624 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 103641 (mod 262144): B = 244520480530 (mod 618475290624), clock 36, endpoint 4135606760 + 10460353203 z. -/
def route604 : Chain :=
  ⟨⟨244520480530, 618475290624⟩, 36, [], 36⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244520480530 618475290624 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 103791 (mod 262144): B = 244874374930 (mod 618475290624), clock 36, endpoint 460176914 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨244874374930, 618475290624⟩, 36, [], 36⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244874374930 618475290624 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 104353 (mod 262144): B = 246200299282 (mod 618475290624), clock 36, endpoint 4164017753 + 10460353203 z. -/
def route606 : Chain :=
  ⟨⟨246200299282, 618475290624⟩, 36, [], 36⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246200299282 618475290624 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 104354 (mod 262144): B = 246202658578 (mod 618475290624), clock 36, endpoint 4164057659 + 10460353203 z. -/
def route607 : Chain :=
  ⟨⟨246202658578, 618475290624⟩, 36, [], 36⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246202658578 618475290624 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 104435 (mod 262144): B = 246393761554 (mod 618475290624), clock 36, endpoint 1389096602 + 3486784401 z. -/
def route608 : Chain :=
  ⟨⟨246393761554, 618475290624⟩, 36, [], 36⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246393761554 618475290624 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 104457 (mod 262144): B = 246445666066 (mod 618475290624), clock 36, endpoint 463129742 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨246445666066, 618475290624⟩, 36, [], 36⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246445666066 618475290624 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 104476 (mod 262144): B = 246490492690 (mod 618475290624), clock 36, endpoint 463213982 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨246490492690, 618475290624⟩, 36, [], 36⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246490492690 618475290624 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 104532 (mod 262144): B = 246622613266 (mod 618475290624), clock 36, endpoint 154487423 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨246622613266, 618475290624⟩, 36, [], 36⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246622613266 618475290624 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 104714 (mod 262144): B = 247052005138 (mod 618475290624), clock 36, endpoint 4178422766 + 10460353203 z. -/
def route612 : Chain :=
  ⟨⟨247052005138, 618475290624⟩, 36, [], 36⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247052005138 618475290624 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 104867 (mod 262144): B = 247412977426 (mod 618475290624), clock 36, endpoint 1394842646 + 3486784401 z. -/
def route613 : Chain :=
  ⟨⟨247412977426, 618475290624⟩, 36, [], 36⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247412977426 618475290624 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 105272 (mod 262144): B = 248368492306 (mod 618475290624), clock 36, endpoint 466743188 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨248368492306, 618475290624⟩, 36, [], 36⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248368492306 618475290624 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 105474 (mod 262144): B = 248845070098 (mod 618475290624), clock 36, endpoint 155879597 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨248845070098, 618475290624⟩, 36, [], 36⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248845070098 618475290624 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 105617 (mod 262144): B = 249182449426 (mod 618475290624), clock 36, endpoint 1404818417 + 3486784401 z. -/
def route616 : Chain :=
  ⟨⟨249182449426, 618475290624⟩, 36, [], 36⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249182449426 618475290624 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 105762 (mod 262144): B = 249524547346 (mod 618475290624), clock 36, endpoint 468915689 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨249524547346, 618475290624⟩, 36, [], 36⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249524547346 618475290624 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 106042 (mod 262144): B = 250185150226 (mod 618475290624), clock 36, endpoint 1410471353 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨250185150226, 618475290624⟩, 36, [], 36⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250185150226 618475290624 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 106203 (mod 262144): B = 250564996882 (mod 618475290624), clock 36, endpoint 4237838453 + 10460353203 z. -/
def route619 : Chain :=
  ⟨⟨250564996882, 618475290624⟩, 36, [], 36⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250564996882 618475290624 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 106279 (mod 262144): B = 250744303378 (mod 618475290624), clock 36, endpoint 471207899 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨250744303378, 618475290624⟩, 36, [], 36⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250744303378 618475290624 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 106474 (mod 262144): B = 251204366098 (mod 618475290624), clock 36, endpoint 4248652187 + 10460353203 z. -/
def route621 : Chain :=
  ⟨⟨251204366098, 618475290624⟩, 36, [], 36⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251204366098 618475290624 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 106619 (mod 262144): B = 251546464018 (mod 618475290624), clock 36, endpoint 4254438134 + 10460353203 z. -/
def route622 : Chain :=
  ⟨⟨251546464018, 618475290624⟩, 36, [], 36⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251546464018 618475290624 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 106635 (mod 262144): B = 251584212754 (mod 618475290624), clock 36, endpoint 1418358863 + 3486784401 z. -/
def route623 : Chain :=
  ⟨⟨251584212754, 618475290624⟩, 36, [], 36⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251584212754 618475290624 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 106654 (mod 262144): B = 251629039378 (mod 618475290624), clock 36, endpoint 1418611583 + 3486784401 z. -/
def route624 : Chain :=
  ⟨⟨251629039378, 618475290624⟩, 36, [], 36⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251629039378 618475290624 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 106698 (mod 262144): B = 251732848402 (mod 618475290624), clock 36, endpoint 1419196826 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨251732848402, 618475290624⟩, 36, [], 36⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251732848402 618475290624 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 106769 (mod 262144): B = 251900358418 (mod 618475290624), clock 36, endpoint 473380400 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨251900358418, 618475290624⟩, 36, [], 36⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251900358418 618475290624 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 106780 (mod 262144): B = 251926310674 (mod 618475290624), clock 36, endpoint 473429171 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨251926310674, 618475290624⟩, 36, [], 36⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251926310674 618475290624 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 106806 (mod 262144): B = 251987652370 (mod 618475290624), clock 36, endpoint 157848149 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨251987652370, 618475290624⟩, 36, [], 36⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251987652370 618475290624 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 106865 (mod 262144): B = 252126850834 (mod 618475290624), clock 36, endpoint 1421418098 + 3486784401 z. -/
def route629 : Chain :=
  ⟨⟨252126850834, 618475290624⟩, 36, [], 36⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252126850834 618475290624 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 106945 (mod 262144): B = 252315594514 (mod 618475290624), clock 36, endpoint 474160727 + 1162261467 z. -/
def route630 : Chain :=
  ⟨⟨252315594514, 618475290624⟩, 36, [], 36⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252315594514 618475290624 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 107049 (mod 262144): B = 252560961298 (mod 618475290624), clock 36, endpoint 115333104386 + 282429536481 z. -/
def route631 : Chain :=
  ⟨⟨252560961298, 618475290624⟩, 36, [], 36⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252560961298 618475290624 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 107144 (mod 262144): B = 252785094418 (mod 618475290624), clock 36, endpoint 1425129086 + 3486784401 z. -/
def route632 : Chain :=
  ⟨⟨252785094418, 618475290624⟩, 36, [], 36⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252785094418 618475290624 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 107174 (mod 262144): B = 252855873298 (mod 618475290624), clock 36, endpoint 4276584344 + 10460353203 z. -/
def route633 : Chain :=
  ⟨⟨252855873298, 618475290624⟩, 36, [], 36⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252855873298 618475290624 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 107768 (mod 262144): B = 254257295122 (mod 618475290624), clock 36, endpoint 477809642 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨254257295122, 618475290624⟩, 36, [], 36⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254257295122 618475290624 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 107910 (mod 262144): B = 254592315154 (mod 618475290624), clock 36, endpoint 1435317671 + 3486784401 z. -/
def route635 : Chain :=
  ⟨⟨254592315154, 618475290624⟩, 36, [], 36⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254592315154 618475290624 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 109074 (mod 262144): B = 257338535698 (mod 618475290624), clock 36, endpoint 4352400197 + 10460353203 z. -/
def route636 : Chain :=
  ⟨⟨257338535698, 618475290624⟩, 36, [], 36⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257338535698 618475290624 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 109294 (mod 262144): B = 257857580818 (mod 618475290624), clock 36, endpoint 161525144 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨257857580818, 618475290624⟩, 36, [], 36⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257857580818 618475290624 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 109747 (mod 262144): B = 258926341906 (mod 618475290624), clock 36, endpoint 486583886 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨258926341906, 618475290624⟩, 36, [], 36⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258926341906 618475290624 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 109991 (mod 262144): B = 259502010130 (mod 618475290624), clock 36, endpoint 487665704 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨259502010130, 618475290624⟩, 36, [], 36⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259502010130 618475290624 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 110312 (mod 262144): B = 260259344146 (mod 618475290624), clock 36, endpoint 163029638 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨260259344146, 618475290624⟩, 36, [], 36⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260259344146 618475290624 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 110922 (mod 262144): B = 261698514706 (mod 618475290624), clock 36, endpoint 491793455 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨261698514706, 618475290624⟩, 36, [], 36⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261698514706 618475290624 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 110978 (mod 262144): B = 261830635282 (mod 618475290624), clock 36, endpoint 164013914 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨261830635282, 618475290624⟩, 36, [], 36⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261830635282 618475290624 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 111016 (mod 262144): B = 261920288530 (mod 618475290624), clock 36, endpoint 164070074 + 387420489 z. -/
def route643 : Chain :=
  ⟨⟨261920288530, 618475290624⟩, 36, [], 36⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261920288530 618475290624 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 111033 (mod 262144): B = 261960396562 (mod 618475290624), clock 36, endpoint 492285593 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨261960396562, 618475290624⟩, 36, [], 36⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261960396562 618475290624 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 111431 (mod 262144): B = 262899396370 (mod 618475290624), clock 36, endpoint 494050196 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨262899396370, 618475290624⟩, 36, [], 36⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262899396370 618475290624 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 111468 (mod 262144): B = 262986690322 (mod 618475290624), clock 36, endpoint 164738081 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨262986690322, 618475290624⟩, 36, [], 36⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262986690322 618475290624 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 111562 (mod 262144): B = 263208464146 (mod 618475290624), clock 36, endpoint 4451679062 + 10460353203 z. -/
def route647 : Chain :=
  ⟨⟨263208464146, 618475290624⟩, 36, [], 36⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263208464146 618475290624 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 111706 (mod 262144): B = 263548202770 (mod 618475290624), clock 36, endpoint 4457425106 + 10460353203 z. -/
def route648 : Chain :=
  ⟨⟨263548202770, 618475290624⟩, 36, [], 36⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263548202770 618475290624 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 111745 (mod 262144): B = 263640215314 (mod 618475290624), clock 36, endpoint 495442370 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨263640215314, 618475290624⟩, 36, [], 36⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263640215314 618475290624 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 112118 (mod 262144): B = 264520232722 (mod 618475290624), clock 36, endpoint 1491288392 + 3486784401 z. -/
def route650 : Chain :=
  ⟨⟨264520232722, 618475290624⟩, 36, [], 36⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264520232722 618475290624 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 112516 (mod 262144): B = 265459232530 (mod 618475290624), clock 36, endpoint 1496582201 + 3486784401 z. -/
def route651 : Chain :=
  ⟨⟨265459232530, 618475290624⟩, 36, [], 36⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265459232530 618475290624 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 112736 (mod 262144): B = 265978277650 (mod 618475290624), clock 36, endpoint 499836143 + 1162261467 z. -/
def route652 : Chain :=
  ⟨⟨265978277650, 618475290624⟩, 36, [], 36⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265978277650 618475290624 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 112748 (mod 262144): B = 266006589202 (mod 618475290624), clock 36, endpoint 1499668040 + 3486784401 z. -/
def route653 : Chain :=
  ⟨⟨266006589202, 618475290624⟩, 36, [], 36⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266006589202 618475290624 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 112886 (mod 262144): B = 266332172050 (mod 618475290624), clock 36, endpoint 1501503581 + 3486784401 z. -/
def route654 : Chain :=
  ⟨⟨266332172050, 618475290624⟩, 36, [], 36⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266332172050 618475290624 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 113080 (mod 262144): B = 266789875474 (mod 618475290624), clock 36, endpoint 1504083980 + 3486784401 z. -/
def route655 : Chain :=
  ⟨⟨266789875474, 618475290624⟩, 36, [], 36⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266789875474 618475290624 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 113081 (mod 262144): B = 266792234770 (mod 618475290624), clock 36, endpoint 1504097282 + 3486784401 z. -/
def route656 : Chain :=
  ⟨⟨266792234770, 618475290624⟩, 36, [], 36⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266792234770 618475290624 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 113182 (mod 262144): B = 267030523666 (mod 618475290624), clock 36, endpoint 1505440685 + 3486784401 z. -/
def route657 : Chain :=
  ⟨⟨267030523666, 618475290624⟩, 36, [], 36⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267030523666 618475290624 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 113402 (mod 262144): B = 267549568786 (mod 618475290624), clock 36, endpoint 502788971 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨267549568786, 618475290624⟩, 36, [], 36⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267549568786 618475290624 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 113403 (mod 262144): B = 267551928082 (mod 618475290624), clock 36, endpoint 13575421901 + 31381059609 z. -/
def route659 : Chain :=
  ⟨⟨267551928082, 618475290624⟩, 36, [], 36⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267551928082 618475290624 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 113447 (mod 262144): B = 267655737106 (mod 618475290624), clock 36, endpoint 167662829 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨267655737106, 618475290624⟩, 36, [], 36⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267655737106 618475290624 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 113735 (mod 262144): B = 268335214354 (mod 618475290624), clock 36, endpoint 504265385 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨268335214354, 618475290624⟩, 36, [], 36⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268335214354 618475290624 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 114409 (mod 262144): B = 269925379858 (mod 618475290624), clock 36, endpoint 507253682 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨269925379858, 618475290624⟩, 36, [], 36⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269925379858 618475290624 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 114570 (mod 262144): B = 270305226514 (mod 618475290624), clock 36, endpoint 1523902511 + 3486784401 z. -/
def route663 : Chain :=
  ⟨⟨270305226514, 618475290624⟩, 36, [], 36⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270305226514 618475290624 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 114912 (mod 262144): B = 271112105746 (mod 618475290624), clock 36, endpoint 169827941 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨271112105746, 618475290624⟩, 36, [], 36⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271112105746 618475290624 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 114936 (mod 262144): B = 271168728850 (mod 618475290624), clock 36, endpoint 169863410 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨271168728850, 618475290624⟩, 36, [], 36⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271168728850 618475290624 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 115059 (mod 262144): B = 271458922258 (mod 618475290624), clock 36, endpoint 1530406712 + 3486784401 z. -/
def route666 : Chain :=
  ⟨⟨271458922258, 618475290624⟩, 36, [], 36⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271458922258 618475290624 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 115082 (mod 262144): B = 271513186066 (mod 618475290624), clock 36, endpoint 4592137907 + 10460353203 z. -/
def route667 : Chain :=
  ⟨⟨271513186066, 618475290624⟩, 36, [], 36⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271513186066 618475290624 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 115224 (mod 262144): B = 271848206098 (mod 618475290624), clock 36, endpoint 510867128 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨271848206098, 618475290624⟩, 36, [], 36⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271848206098 618475290624 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 115232 (mod 262144): B = 271867080466 (mod 618475290624), clock 36, endpoint 510902597 + 1162261467 z. -/
def route669 : Chain :=
  ⟨⟨271867080466, 618475290624⟩, 36, [], 36⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271867080466 618475290624 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 116444 (mod 262144): B = 274726547218 (mod 618475290624), clock 36, endpoint 172092071 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨274726547218, 618475290624⟩, 36, [], 36⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274726547218 618475290624 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 116456 (mod 262144): B = 274754858770 (mod 618475290624), clock 36, endpoint 516329417 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨274754858770, 618475290624⟩, 36, [], 36⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274754858770 618475290624 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 116721 (mod 262144): B = 275380072210 (mod 618475290624), clock 36, endpoint 517504340 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨275380072210, 618475290624⟩, 36, [], 36⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275380072210 618475290624 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 116758 (mod 262144): B = 275467366162 (mod 618475290624), clock 36, endpoint 172556129 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨275467366162, 618475290624⟩, 36, [], 36⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275467366162 618475290624 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 117406 (mod 262144): B = 276996189970 (mod 618475290624), clock 36, endpoint 520541408 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨276996189970, 618475290624⟩, 36, [], 36⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276996189970 618475290624 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 117452 (mod 262144): B = 277104717586 (mod 618475290624), clock 36, endpoint 520745357 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨277104717586, 618475290624⟩, 36, [], 36⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277104717586 618475290624 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 117649 (mod 262144): B = 277569498898 (mod 618475290624), clock 36, endpoint 1564856372 + 3486784401 z. -/
def route676 : Chain :=
  ⟨⟨277569498898, 618475290624⟩, 36, [], 36⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277569498898 618475290624 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 117720 (mod 262144): B = 277737008914 (mod 618475290624), clock 36, endpoint 521933582 + 1162261467 z. -/
def route677 : Chain :=
  ⟨⟨277737008914, 618475290624⟩, 36, [], 36⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277737008914 618475290624 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 117724 (mod 262144): B = 277746446098 (mod 618475290624), clock 36, endpoint 1565853950 + 3486784401 z. -/
def route678 : Chain :=
  ⟨⟨277746446098, 618475290624⟩, 36, [], 36⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277746446098 618475290624 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 117816 (mod 262144): B = 277963501330 (mod 618475290624), clock 36, endpoint 1567077644 + 3486784401 z. -/
def route679 : Chain :=
  ⟨⟨277963501330, 618475290624⟩, 36, [], 36⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277963501330 618475290624 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 118057 (mod 262144): B = 278532091666 (mod 618475290624), clock 36, endpoint 1570283192 + 3486784401 z. -/
def route680 : Chain :=
  ⟨⟨278532091666, 618475290624⟩, 36, [], 36⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278532091666 618475290624 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 118171 (mod 262144): B = 278801051410 (mod 618475290624), clock 36, endpoint 4715398523 + 10460353203 z. -/
def route681 : Chain :=
  ⟨⟨278801051410, 618475290624⟩, 36, [], 36⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278801051410 618475290624 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 118282 (mod 262144): B = 279062933266 (mod 618475290624), clock 36, endpoint 4719827765 + 10460353203 z. -/
def route682 : Chain :=
  ⟨⟨279062933266, 618475290624⟩, 36, [], 36⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279062933266 618475290624 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 118306 (mod 262144): B = 279119556370 (mod 618475290624), clock 36, endpoint 1573595147 + 3486784401 z. -/
def route683 : Chain :=
  ⟨⟨279119556370, 618475290624⟩, 36, [], 36⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279119556370 618475290624 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 118310 (mod 262144): B = 279128993554 (mod 618475290624), clock 36, endpoint 4720945052 + 10460353203 z. -/
def route684 : Chain :=
  ⟨⟨279128993554, 618475290624⟩, 36, [], 36⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279128993554 618475290624 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 118543 (mod 262144): B = 279678709522 (mod 618475290624), clock 36, endpoint 525582497 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨279678709522, 618475290624⟩, 36, [], 36⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279678709522 618475290624 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 118583 (mod 262144): B = 279773081362 (mod 618475290624), clock 36, endpoint 1577279531 + 3486784401 z. -/
def route686 : Chain :=
  ⟨⟨279773081362, 618475290624⟩, 36, [], 36⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279773081362 618475290624 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 119228 (mod 262144): B = 281294827282 (mod 618475290624), clock 36, endpoint 528619565 + 1162261467 z. -/
def route687 : Chain :=
  ⟨⟨281294827282, 618475290624⟩, 36, [], 36⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281294827282 618475290624 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 119351 (mod 262144): B = 281585020690 (mod 618475290624), clock 36, endpoint 1587494720 + 3486784401 z. -/
def route688 : Chain :=
  ⟨⟨281585020690, 618475290624⟩, 36, [], 36⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281585020690 618475290624 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 119584 (mod 262144): B = 282134736658 (mod 618475290624), clock 36, endpoint 1590593861 + 3486784401 z. -/
def route689 : Chain :=
  ⟨⟨282134736658, 618475290624⟩, 36, [], 36⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282134736658 618475290624 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 119699 (mod 262144): B = 282406055698 (mod 618475290624), clock 36, endpoint 530707826 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨282406055698, 618475290624⟩, 36, [], 36⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282406055698 618475290624 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 119799 (mod 262144): B = 282641985298 (mod 618475290624), clock 36, endpoint 4780360739 + 10460353203 z. -/
def route691 : Chain :=
  ⟨⟨282641985298, 618475290624⟩, 36, [], 36⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282641985298 618475290624 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 120026 (mod 262144): B = 283177545490 (mod 618475290624), clock 36, endpoint 1596472913 + 3486784401 z. -/
def route692 : Chain :=
  ⟨⟨283177545490, 618475290624⟩, 36, [], 36⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283177545490 618475290624 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 120200 (mod 262144): B = 283588062994 (mod 618475290624), clock 36, endpoint 532929098 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨283588062994, 618475290624⟩, 36, [], 36⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283588062994 618475290624 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 120248 (mod 262144): B = 283701309202 (mod 618475290624), clock 36, endpoint 1599425741 + 3486784401 z. -/
def route694 : Chain :=
  ⟨⟨283701309202, 618475290624⟩, 36, [], 36⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283701309202 618475290624 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 120315 (mod 262144): B = 283859382034 (mod 618475290624), clock 36, endpoint 14402852183 + 31381059609 z. -/
def route695 : Chain :=
  ⟨⟨283859382034, 618475290624⟩, 36, [], 36⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283859382034 618475290624 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 120698 (mod 262144): B = 284762992402 (mod 618475290624), clock 36, endpoint 535137068 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨284762992402, 618475290624⟩, 36, [], 36⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284762992402 618475290624 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 120790 (mod 262144): B = 284980047634 (mod 618475290624), clock 36, endpoint 4819904696 + 10460353203 z. -/
def route697 : Chain :=
  ⟨⟨284980047634, 618475290624⟩, 36, [], 36⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284980047634 618475290624 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 121207 (mod 262144): B = 285963874066 (mod 618475290624), clock 36, endpoint 537393809 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨285963874066, 618475290624⟩, 36, [], 36⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285963874066 618475290624 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 121383 (mod 262144): B = 286379110162 (mod 618475290624), clock 36, endpoint 538174136 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨286379110162, 618475290624⟩, 36, [], 36⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286379110162 618475290624 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 121410 (mod 262144): B = 286442811154 (mod 618475290624), clock 36, endpoint 538293845 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨286442811154, 618475290624⟩, 36, [], 36⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286442811154 618475290624 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 121708 (mod 262144): B = 287145881362 (mod 618475290624), clock 36, endpoint 539615081 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨287145881362, 618475290624⟩, 36, [], 36⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287145881362 618475290624 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 121793 (mod 262144): B = 287346421522 (mod 618475290624), clock 36, endpoint 1619975828 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨287346421522, 618475290624⟩, 36, [], 36⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287346421522 618475290624 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 122065 (mod 262144): B = 287988150034 (mod 618475290624), clock 36, endpoint 4870781120 + 10460353203 z. -/
def route703 : Chain :=
  ⟨⟨287988150034, 618475290624⟩, 36, [], 36⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287988150034 618475290624 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 122072 (mod 262144): B = 288004665106 (mod 618475290624), clock 36, endpoint 1623686816 + 3486784401 z. -/
def route704 : Chain :=
  ⟨⟨288004665106, 618475290624⟩, 36, [], 36⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288004665106 618475290624 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 122126 (mod 262144): B = 288132067090 (mod 618475290624), clock 36, endpoint 1624405070 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨288132067090, 618475290624⟩, 36, [], 36⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288132067090 618475290624 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 122191 (mod 262144): B = 288285421330 (mod 618475290624), clock 36, endpoint 1625269637 + 3486784401 z. -/
def route706 : Chain :=
  ⟨⟨288285421330, 618475290624⟩, 36, [], 36⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288285421330 618475290624 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 122241 (mod 262144): B = 288403386130 (mod 618475290624), clock 36, endpoint 4877804063 + 10460353203 z. -/
def route707 : Chain :=
  ⟨⟨288403386130, 618475290624⟩, 36, [], 36⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288403386130 618475290624 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 122299 (mod 262144): B = 288540225298 (mod 618475290624), clock 36, endpoint 4880118440 + 10460353203 z. -/
def route708 : Chain :=
  ⟨⟨288540225298, 618475290624⟩, 36, [], 36⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288540225298 618475290624 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 122376 (mod 262144): B = 288721891090 (mod 618475290624), clock 36, endpoint 180858926 + 387420489 z. -/
def route709 : Chain :=
  ⟨⟨288721891090, 618475290624⟩, 36, [], 36⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288721891090 618475290624 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 123278 (mod 262144): B = 290849976082 (mod 618475290624), clock 36, endpoint 4919183561 + 10460353203 z. -/
def route710 : Chain :=
  ⟨⟨290849976082, 618475290624⟩, 36, [], 36⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290849976082 618475290624 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 123432 (mod 262144): B = 291213307666 (mod 618475290624), clock 36, endpoint 182419580 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨291213307666, 618475290624⟩, 36, [], 36⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291213307666 618475290624 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 123561 (mod 262144): B = 291517656850 (mod 618475290624), clock 36, endpoint 1643492045 + 3486784401 z. -/
def route712 : Chain :=
  ⟨⟨291517656850, 618475290624⟩, 36, [], 36⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291517656850 618475290624 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 123687 (mod 262144): B = 291814928146 (mod 618475290624), clock 36, endpoint 548389325 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨291814928146, 618475290624⟩, 36, [], 36⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291814928146 618475290624 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 124185 (mod 262144): B = 292989857554 (mod 618475290624), clock 36, endpoint 550597295 + 1162261467 z. -/
def route714 : Chain :=
  ⟨⟨292989857554, 618475290624⟩, 36, [], 36⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292989857554 618475290624 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 124222 (mod 262144): B = 293077151506 (mod 618475290624), clock 36, endpoint 183587114 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨293077151506, 618475290624⟩, 36, [], 36⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293077151506 618475290624 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 124361 (mod 262144): B = 293405093650 (mod 618475290624), clock 36, endpoint 551377622 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨293405093650, 618475290624⟩, 36, [], 36⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293405093650 618475290624 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 124442 (mod 262144): B = 293596196626 (mod 618475290624), clock 36, endpoint 4965630743 + 10460353203 z. -/
def route717 : Chain :=
  ⟨⟨293596196626, 618475290624⟩, 36, [], 36⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293596196626 618475290624 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 124715 (mod 262144): B = 294240284434 (mod 618475290624), clock 36, endpoint 1658841428 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨294240284434, 618475290624⟩, 36, [], 36⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294240284434 618475290624 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 124888 (mod 262144): B = 294648442642 (mod 618475290624), clock 36, endpoint 184571390 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨294648442642, 618475290624⟩, 36, [], 36⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294648442642 618475290624 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 125176 (mod 262144): B = 295327919890 (mod 618475290624), clock 36, endpoint 554991068 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨295327919890, 618475290624⟩, 36, [], 36⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295327919890 618475290624 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 125240 (mod 262144): B = 295478914834 (mod 618475290624), clock 36, endpoint 185091608 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨295478914834, 618475290624⟩, 36, [], 36⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295478914834 618475290624 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 125332 (mod 262144): B = 295695970066 (mod 618475290624), clock 36, endpoint 20580842 + 43046721 z. -/
def route722 : Chain :=
  ⟨⟨295695970066, 618475290624⟩, 36, [], 36⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295695970066 618475290624 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 125770 (mod 262144): B = 296729341714 (mod 618475290624), clock 36, endpoint 1672874012 + 3486784401 z. -/
def route723 : Chain :=
  ⟨⟨296729341714, 618475290624⟩, 36, [], 36⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296729341714 618475290624 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 125825 (mod 262144): B = 296859102994 (mod 618475290624), clock 36, endpoint 1673605568 + 3486784401 z. -/
def route724 : Chain :=
  ⟨⟨296859102994, 618475290624⟩, 36, [], 36⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296859102994 618475290624 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 126065 (mod 262144): B = 297425334034 (mod 618475290624), clock 36, endpoint 15091180328 + 31381059609 z. -/
def route725 : Chain :=
  ⟨⟨297425334034, 618475290624⟩, 36, [], 36⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297425334034 618475290624 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 126396 (mod 262144): B = 298206261010 (mod 618475290624), clock 36, endpoint 186800051 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨298206261010, 618475290624⟩, 36, [], 36⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298206261010 618475290624 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 126491 (mod 262144): B = 298430394130 (mod 618475290624), clock 36, endpoint 1682464052 + 3486784401 z. -/
def route727 : Chain :=
  ⟨⟨298430394130, 618475290624⟩, 36, [], 36⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298430394130 618475290624 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 126551 (mod 262144): B = 298571951890 (mod 618475290624), clock 36, endpoint 5049786341 + 10460353203 z. -/
def route728 : Chain :=
  ⟨⟨298571951890, 618475290624⟩, 36, [], 36⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298571951890 618475290624 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 126602 (mod 262144): B = 298692275986 (mod 618475290624), clock 36, endpoint 1683940466 + 3486784401 z. -/
def route729 : Chain :=
  ⟨⟨298692275986, 618475290624⟩, 36, [], 36⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298692275986 618475290624 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 126684 (mod 262144): B = 298885738258 (mod 618475290624), clock 36, endpoint 561677051 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨298885738258, 618475290624⟩, 36, [], 36⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298885738258 618475290624 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 126924 (mod 262144): B = 299451969298 (mod 618475290624), clock 36, endpoint 187580378 + 387420489 z. -/
def route731 : Chain :=
  ⟨⟨299451969298, 618475290624⟩, 36, [], 36⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299451969298 618475290624 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 127018 (mod 262144): B = 299673743122 (mod 618475290624), clock 36, endpoint 1689473693 + 3486784401 z. -/
def route732 : Chain :=
  ⟨⟨299673743122, 618475290624⟩, 36, [], 36⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299673743122 618475290624 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 127499 (mod 262144): B = 300808564498 (mod 618475290624), clock 36, endpoint 1695871487 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨300808564498, 618475290624⟩, 36, [], 36⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300808564498 618475290624 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 127607 (mod 262144): B = 301063368466 (mod 618475290624), clock 36, endpoint 565769333 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨301063368466, 618475290624⟩, 36, [], 36⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301063368466 618475290624 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 127672 (mod 262144): B = 301216722706 (mod 618475290624), clock 36, endpoint 566057522 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨301216722706, 618475290624⟩, 36, [], 36⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301216722706 618475290624 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 128162 (mod 262144): B = 302372777746 (mod 618475290624), clock 36, endpoint 568230023 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨302372777746, 618475290624⟩, 36, [], 36⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302372777746 618475290624 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 128254 (mod 262144): B = 302589832978 (mod 618475290624), clock 36, endpoint 5117741291 + 10460353203 z. -/
def route737 : Chain :=
  ⟨⟨302589832978, 618475290624⟩, 36, [], 36⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302589832978 618475290624 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 129180 (mod 262144): B = 304774541074 (mod 618475290624), clock 36, endpoint 572743505 + 1162261467 z. -/
def route738 : Chain :=
  ⟨⟨304774541074, 618475290624⟩, 36, [], 36⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304774541074 618475290624 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 129257 (mod 262144): B = 304956206866 (mod 618475290624), clock 36, endpoint 1719254693 + 3486784401 z. -/
def route739 : Chain :=
  ⟨⟨304956206866, 618475290624⟩, 36, [], 36⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304956206866 618475290624 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 129318 (mod 262144): B = 305100123922 (mod 618475290624), clock 36, endpoint 573355352 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨305100123922, 618475290624⟩, 36, [], 36⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305100123922 618475290624 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 129655 (mod 262144): B = 305895206674 (mod 618475290624), clock 36, endpoint 1724548502 + 3486784401 z. -/
def route741 : Chain :=
  ⟨⟨305895206674, 618475290624⟩, 36, [], 36⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305895206674 618475290624 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 130038 (mod 262144): B = 306798817042 (mod 618475290624), clock 36, endpoint 5188928384 + 10460353203 z. -/
def route742 : Chain :=
  ⟨⟨306798817042, 618475290624⟩, 36, [], 36⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306798817042 618475290624 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 130089 (mod 262144): B = 306919141138 (mod 618475290624), clock 36, endpoint 1730321147 + 3486784401 z. -/
def route743 : Chain :=
  ⟨⟨306919141138, 618475290624⟩, 36, [], 36⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306919141138 618475290624 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 130152 (mod 262144): B = 307067776786 (mod 618475290624), clock 36, endpoint 577053038 + 1162261467 z. -/
def route744 : Chain :=
  ⟨⟨307067776786, 618475290624⟩, 36, [], 36⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307067776786 618475290624 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 130336 (mod 262144): B = 307501887250 (mod 618475290624), clock 36, endpoint 577868834 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨307501887250, 618475290624⟩, 36, [], 36⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307501887250 618475290624 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 130417 (mod 262144): B = 307692990226 (mod 618475290624), clock 36, endpoint 5204051651 + 10460353203 z. -/
def route746 : Chain :=
  ⟨⟨307692990226, 618475290624⟩, 36, [], 36⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307692990226 618475290624 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 130903 (mod 262144): B = 308839608082 (mod 618475290624), clock 36, endpoint 1741148183 + 3486784401 z. -/
def route747 : Chain :=
  ⟨⟨308839608082, 618475290624⟩, 36, [], 36⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308839608082 618475290624 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 130907 (mod 262144): B = 308849045266 (mod 618475290624), clock 36, endpoint 5223604160 + 10460353203 z. -/
def route748 : Chain :=
  ⟨⟨308849045266, 618475290624⟩, 36, [], 36⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308849045266 618475290624 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 130968 (mod 262144): B = 308992962322 (mod 618475290624), clock 36, endpoint 15678114752 + 31381059609 z. -/
def route749 : Chain :=
  ⟨⟨308992962322, 618475290624⟩, 36, [], 36⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308992962322 618475290624 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 131348 (mod 262144): B = 309889494802 (mod 618475290624), clock 36, endpoint 194118572 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨309889494802, 618475290624⟩, 36, [], 36⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309889494802 618475290624 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 131372 (mod 262144): B = 309946117906 (mod 618475290624), clock 36, endpoint 194154041 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨309946117906, 618475290624⟩, 36, [], 36⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309946117906 618475290624 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 131462 (mod 262144): B = 310158454546 (mod 618475290624), clock 36, endpoint 5245750370 + 10460353203 z. -/
def route752 : Chain :=
  ⟨⟨310158454546, 618475290624⟩, 36, [], 36⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310158454546 618475290624 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 131527 (mod 262144): B = 310311808786 (mod 618475290624), clock 36, endpoint 5248344071 + 10460353203 z. -/
def route753 : Chain :=
  ⟨⟨310311808786, 618475290624⟩, 36, [], 36⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310311808786 618475290624 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 131649 (mod 262144): B = 310599642898 (mod 618475290624), clock 36, endpoint 583690250 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨310599642898, 618475290624⟩, 36, [], 36⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310599642898 618475290624 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 131735 (mod 262144): B = 310802542354 (mod 618475290624), clock 36, endpoint 1752214637 + 3486784401 z. -/
def route755 : Chain :=
  ⟨⟨310802542354, 618475290624⟩, 36, [], 36⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310802542354 618475290624 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 131798 (mod 262144): B = 310951178002 (mod 618475290624), clock 36, endpoint 584350868 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨310951178002, 618475290624⟩, 36, [], 36⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310951178002 618475290624 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 131825 (mod 262144): B = 311014878994 (mod 618475290624), clock 36, endpoint 584470577 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨311014878994, 618475290624⟩, 36, [], 36⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311014878994 618475290624 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 131994 (mod 262144): B = 311413600018 (mod 618475290624), clock 36, endpoint 1755659603 + 3486784401 z. -/
def route758 : Chain :=
  ⟨⟨311413600018, 618475290624⟩, 36, [], 36⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311413600018 618475290624 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 132017 (mod 262144): B = 311467863826 (mod 618475290624), clock 36, endpoint 5267896580 + 10460353203 z. -/
def route759 : Chain :=
  ⟨⟨311467863826, 618475290624⟩, 36, [], 36⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311467863826 618475290624 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 132036 (mod 262144): B = 311512690450 (mod 618475290624), clock 36, endpoint 5268654740 + 10460353203 z. -/
def route760 : Chain :=
  ⟨⟨311512690450, 618475290624⟩, 36, [], 36⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311512690450 618475290624 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 132433 (mod 262144): B = 312449330962 (mod 618475290624), clock 36, endpoint 5284496261 + 10460353203 z. -/
def route761 : Chain :=
  ⟨⟨312449330962, 618475290624⟩, 36, [], 36⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312449330962 618475290624 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 133295 (mod 262144): B = 314483044114 (mod 618475290624), clock 36, endpoint 590988080 + 1162261467 z. -/
def route762 : Chain :=
  ⟨⟨314483044114, 618475290624⟩, 36, [], 36⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314483044114 618475290624 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 133351 (mod 262144): B = 314615164690 (mod 618475290624), clock 36, endpoint 197078789 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨314615164690, 618475290624⟩, 36, [], 36⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314615164690 618475290624 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 133622 (mod 262144): B = 315254533906 (mod 618475290624), clock 36, endpoint 1777313675 + 3486784401 z. -/
def route764 : Chain :=
  ⟨⟨315254533906, 618475290624⟩, 36, [], 36⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315254533906 618475290624 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 133860 (mod 262144): B = 315816046354 (mod 618475290624), clock 36, endpoint 197831036 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨315816046354, 618475290624⟩, 36, [], 36⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315816046354 618475290624 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 134286 (mod 262144): B = 316821106450 (mod 618475290624), clock 36, endpoint 595381853 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨316821106450, 618475290624⟩, 36, [], 36⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316821106450 618475290624 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 134313 (mod 262144): B = 316884807442 (mod 618475290624), clock 36, endpoint 595501562 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨316884807442, 618475290624⟩, 36, [], 36⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316884807442 618475290624 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 134631 (mod 262144): B = 317635063570 (mod 618475290624), clock 36, endpoint 1790734412 + 3486784401 z. -/
def route768 : Chain :=
  ⟨⟨317635063570, 618475290624⟩, 36, [], 36⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317635063570 618475290624 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 135014 (mod 262144): B = 318538673938 (mod 618475290624), clock 36, endpoint 5387486114 + 10460353203 z. -/
def route769 : Chain :=
  ⟨⟨318538673938, 618475290624⟩, 36, [], 36⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318538673938 618475290624 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 135128 (mod 262144): B = 318807633682 (mod 618475290624), clock 36, endpoint 599115008 + 1162261467 z. -/
def route770 : Chain :=
  ⟨⟨318807633682, 618475290624⟩, 36, [], 36⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318807633682 618475290624 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 135186 (mod 262144): B = 318944472850 (mod 618475290624), clock 36, endpoint 5394349442 + 10460353203 z. -/
def route771 : Chain :=
  ⟨⟨318944472850, 618475290624⟩, 36, [], 36⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 318944472850 618475290624 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 135330 (mod 262144): B = 319284211474 (mod 618475290624), clock 36, endpoint 200003537 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨319284211474, 618475290624⟩, 36, [], 36⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319284211474 618475290624 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 135404 (mod 262144): B = 319458799378 (mod 618475290624), clock 36, endpoint 600338702 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨319458799378, 618475290624⟩, 36, [], 36⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319458799378 618475290624 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 135802 (mod 262144): B = 320397799186 (mod 618475290624), clock 36, endpoint 602103305 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨320397799186, 618475290624⟩, 36, [], 36⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320397799186 618475290624 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 135879 (mod 262144): B = 320579464978 (mod 618475290624), clock 36, endpoint 1807334093 + 3486784401 z. -/
def route775 : Chain :=
  ⟨⟨320579464978, 618475290624⟩, 36, [], 36⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320579464978 618475290624 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 136438 (mod 262144): B = 321898311442 (mod 618475290624), clock 36, endpoint 5444308100 + 10460353203 z. -/
def route776 : Chain :=
  ⟨⟨321898311442, 618475290624⟩, 36, [], 36⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321898311442 618475290624 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 136636 (mod 262144): B = 322365452050 (mod 618475290624), clock 36, endpoint 605800991 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨322365452050, 618475290624⟩, 36, [], 36⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322365452050 618475290624 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 136662 (mod 262144): B = 322426793746 (mod 618475290624), clock 36, endpoint 201972089 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨322426793746, 618475290624⟩, 36, [], 36⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322426793746 618475290624 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 136711 (mod 262144): B = 322542399250 (mod 618475290624), clock 36, endpoint 1818400547 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨322542399250, 618475290624⟩, 36, [], 36⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322542399250 618475290624 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 136876 (mod 262144): B = 322931683090 (mod 618475290624), clock 36, endpoint 202288358 + 387420489 z. -/
def route780 : Chain :=
  ⟨⟨322931683090, 618475290624⟩, 36, [], 36⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322931683090 618475290624 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 137366 (mod 262144): B = 324087738130 (mod 618475290624), clock 36, endpoint 203012525 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨324087738130, 618475290624⟩, 36, [], 36⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324087738130 618475290624 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 138114 (mod 262144): B = 325852491538 (mod 618475290624), clock 36, endpoint 612353963 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨325852491538, 618475290624⟩, 36, [], 36⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325852491538 618475290624 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 138273 (mod 262144): B = 326227619602 (mod 618475290624), clock 36, endpoint 5517530252 + 10460353203 z. -/
def route783 : Chain :=
  ⟨⟨326227619602, 618475290624⟩, 36, [], 36⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326227619602 618475290624 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 138459 (mod 262144): B = 326666448658 (mod 618475290624), clock 36, endpoint 1841650742 + 3486784401 z. -/
def route784 : Chain :=
  ⟨⟨326666448658, 618475290624⟩, 36, [], 36⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326666448658 618475290624 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 138784 (mod 262144): B = 327433219858 (mod 618475290624), clock 36, endpoint 1845973577 + 3486784401 z. -/
def route785 : Chain :=
  ⟨⟨327433219858, 618475290624⟩, 36, [], 36⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327433219858 618475290624 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 138836 (mod 262144): B = 327555903250 (mod 618475290624), clock 36, endpoint 205185026 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨327555903250, 618475290624⟩, 36, [], 36⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327555903250 618475290624 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 138848 (mod 262144): B = 327584214802 (mod 618475290624), clock 36, endpoint 615608282 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨327584214802, 618475290624⟩, 36, [], 36⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327584214802 618475290624 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 138956 (mod 262144): B = 327839018770 (mod 618475290624), clock 36, endpoint 616087118 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨327839018770, 618475290624⟩, 36, [], 36⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327839018770 618475290624 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 139009 (mod 262144): B = 327964061458 (mod 618475290624), clock 36, endpoint 5546898920 + 10460353203 z. -/
def route789 : Chain :=
  ⟨⟨327964061458, 618475290624⟩, 36, [], 36⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327964061458 618475290624 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 139113 (mod 262144): B = 328209428242 (mod 618475290624), clock 36, endpoint 616783205 + 1162261467 z. -/
def route790 : Chain :=
  ⟨⟨328209428242, 618475290624⟩, 36, [], 36⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328209428242 618475290624 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 139150 (mod 262144): B = 328296722194 (mod 618475290624), clock 36, endpoint 205649084 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨328296722194, 618475290624⟩, 36, [], 36⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328296722194 618475290624 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 139262 (mod 262144): B = 328560963346 (mod 618475290624), clock 36, endpoint 617443823 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨328560963346, 618475290624⟩, 36, [], 36⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328560963346 618475290624 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 139289 (mod 262144): B = 328624664338 (mod 618475290624), clock 36, endpoint 617563532 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨328624664338, 618475290624⟩, 36, [], 36⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328624664338 618475290624 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 139345 (mod 262144): B = 328756784914 (mod 618475290624), clock 36, endpoint 5560306355 + 10460353203 z. -/
def route794 : Chain :=
  ⟨⟨328756784914, 618475290624⟩, 36, [], 36⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328756784914 618475290624 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 139393 (mod 262144): B = 328870031122 (mod 618475290624), clock 36, endpoint 16686665111 + 31381059609 z. -/
def route795 : Chain :=
  ⟨⟨328870031122, 618475290624⟩, 36, [], 36⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328870031122 618475290624 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 139481 (mod 262144): B = 329077649170 (mod 618475290624), clock 36, endpoint 5565733175 + 10460353203 z. -/
def route796 : Chain :=
  ⟨⟨329077649170, 618475290624⟩, 36, [], 36⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329077649170 618475290624 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 139607 (mod 262144): B = 329374920466 (mod 618475290624), clock 36, endpoint 1856920322 + 3486784401 z. -/
def route797 : Chain :=
  ⟨⟨329374920466, 618475290624⟩, 36, [], 36⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329374920466 618475290624 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 139745 (mod 262144): B = 329700503314 (mod 618475290624), clock 36, endpoint 1858755863 + 3486784401 z. -/
def route798 : Chain :=
  ⟨⟨329700503314, 618475290624⟩, 36, [], 36⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329700503314 618475290624 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 139854 (mod 262144): B = 329957666578 (mod 618475290624), clock 36, endpoint 206689520 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨329957666578, 618475290624⟩, 36, [], 36⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329957666578 618475290624 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 140087 (mod 262144): B = 330507382546 (mod 618475290624), clock 36, endpoint 1863304814 + 3486784401 z. -/
def route800 : Chain :=
  ⟨⟨330507382546, 618475290624⟩, 36, [], 36⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330507382546 618475290624 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 140116 (mod 262144): B = 330575802130 (mod 618475290624), clock 36, endpoint 1863690545 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨330575802130, 618475290624⟩, 36, [], 36⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330575802130 618475290624 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 140193 (mod 262144): B = 330757467922 (mod 618475290624), clock 36, endpoint 5594144168 + 10460353203 z. -/
def route802 : Chain :=
  ⟨⟨330757467922, 618475290624⟩, 36, [], 36⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330757467922 618475290624 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 140855 (mod 262144): B = 332319321874 (mod 618475290624), clock 36, endpoint 1873520003 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨332319321874, 618475290624⟩, 36, [], 36⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332319321874 618475290624 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 140870 (mod 262144): B = 332354711314 (mod 618475290624), clock 36, endpoint 624573173 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨332354711314, 618475290624⟩, 36, [], 36⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332354711314 618475290624 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 141129 (mod 262144): B = 332965768978 (mod 618475290624), clock 36, endpoint 208573832 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨332965768978, 618475290624⟩, 36, [], 36⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332965768978 618475290624 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 141262 (mod 262144): B = 333279555346 (mod 618475290624), clock 36, endpoint 208770392 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨333279555346, 618475290624⟩, 36, [], 36⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333279555346 618475290624 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 141336 (mod 262144): B = 333454143250 (mod 618475290624), clock 36, endpoint 626639267 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨333454143250, 618475290624⟩, 36, [], 36⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333454143250 618475290624 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 141612 (mod 262144): B = 334105308946 (mod 618475290624), clock 36, endpoint 627862961 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨334105308946, 618475290624⟩, 36, [], 36⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334105308946 618475290624 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 141655 (mod 262144): B = 334206758674 (mod 618475290624), clock 36, endpoint 5652482474 + 10460353203 z. -/
def route809 : Chain :=
  ⟨⟨334206758674, 618475290624⟩, 36, [], 36⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334206758674 618475290624 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 141798 (mod 262144): B = 334544138002 (mod 618475290624), clock 36, endpoint 1886062871 + 3486784401 z. -/
def route810 : Chain :=
  ⟨⟨334544138002, 618475290624⟩, 36, [], 36⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334544138002 618475290624 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 141976 (mod 262144): B = 334964092690 (mod 618475290624), clock 36, endpoint 1888430456 + 3486784401 z. -/
def route811 : Chain :=
  ⟨⟨334964092690, 618475290624⟩, 36, [], 36⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334964092690 618475290624 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 142091 (mod 262144): B = 335235411730 (mod 618475290624), clock 36, endpoint 629986691 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨335235411730, 618475290624⟩, 36, [], 36⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335235411730 618475290624 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 142095 (mod 262144): B = 335244848914 (mod 618475290624), clock 36, endpoint 1890013277 + 3486784401 z. -/
def route813 : Chain :=
  ⟨⟨335244848914, 618475290624⟩, 36, [], 36⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335244848914 618475290624 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 142110 (mod 262144): B = 335280238354 (mod 618475290624), clock 36, endpoint 630070931 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨335280238354, 618475290624⟩, 36, [], 36⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335280238354 618475290624 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 142390 (mod 262144): B = 335940841234 (mod 618475290624), clock 36, endpoint 17045433713 + 31381059609 z. -/
def route815 : Chain :=
  ⟨⟨335940841234, 618475290624⟩, 36, [], 36⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335940841234 618475290624 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 142424 (mod 262144): B = 336021057298 (mod 618475290624), clock 36, endpoint 631463105 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨336021057298, 618475290624⟩, 36, [], 36⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336021057298 618475290624 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 142520 (mod 262144): B = 336247549714 (mod 618475290624), clock 36, endpoint 1895666213 + 3486784401 z. -/
def route817 : Chain :=
  ⟨⟨336247549714, 618475290624⟩, 36, [], 36⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336247549714 618475290624 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 142566 (mod 262144): B = 336356077330 (mod 618475290624), clock 36, endpoint 1896278060 + 3486784401 z. -/
def route818 : Chain :=
  ⟨⟨336356077330, 618475290624⟩, 36, [], 36⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336356077330 618475290624 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 142806 (mod 262144): B = 336922308370 (mod 618475290624), clock 36, endpoint 633156770 + 1162261467 z. -/
def route819 : Chain :=
  ⟨⟨336922308370, 618475290624⟩, 36, [], 36⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336922308370 618475290624 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 142918 (mod 262144): B = 337186549522 (mod 618475290624), clock 36, endpoint 1900960022 + 3486784401 z. -/
def route820 : Chain :=
  ⟨⟨337186549522, 618475290624⟩, 36, [], 36⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337186549522 618475290624 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 142956 (mod 262144): B = 337276202770 (mod 618475290624), clock 36, endpoint 1901465462 + 3486784401 z. -/
def route821 : Chain :=
  ⟨⟨337276202770, 618475290624⟩, 36, [], 36⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337276202770 618475290624 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 143137 (mod 262144): B = 337703235346 (mod 618475290624), clock 36, endpoint 5711618837 + 10460353203 z. -/
def route822 : Chain :=
  ⟨⟨337703235346, 618475290624⟩, 36, [], 36⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337703235346 618475290624 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 143182 (mod 262144): B = 337809403666 (mod 618475290624), clock 36, endpoint 5713414481 + 10460353203 z. -/
def route823 : Chain :=
  ⟨⟨337809403666, 618475290624⟩, 36, [], 36⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337809403666 618475290624 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 143266 (mod 262144): B = 338007584530 (mod 618475290624), clock 36, endpoint 635196260 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨338007584530, 618475290624⟩, 36, [], 36⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338007584530 618475290624 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 143287 (mod 262144): B = 338057129746 (mod 618475290624), clock 36, endpoint 1905868100 + 3486784401 z. -/
def route825 : Chain :=
  ⟨⟨338057129746, 618475290624⟩, 36, [], 36⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338057129746 618475290624 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 143530 (mod 262144): B = 338630438674 (mod 618475290624), clock 36, endpoint 17181902243 + 31381059609 z. -/
def route826 : Chain :=
  ⟨⟨338630438674, 618475290624⟩, 36, [], 36⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338630438674 618475290624 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 143591 (mod 262144): B = 338774355730 (mod 618475290624), clock 36, endpoint 636637205 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨338774355730, 618475290624⟩, 36, [], 36⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338774355730 618475290624 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 144100 (mod 262144): B = 339975237394 (mod 618475290624), clock 36, endpoint 638893946 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨339975237394, 618475290624⟩, 36, [], 36⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339975237394 618475290624 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 144126 (mod 262144): B = 340036579090 (mod 618475290624), clock 36, endpoint 213003074 + 387420489 z. -/
def route829 : Chain :=
  ⟨⟨340036579090, 618475290624⟩, 36, [], 36⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340036579090 618475290624 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 144240 (mod 262144): B = 340305538834 (mod 618475290624), clock 36, endpoint 213171554 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨340305538834, 618475290624⟩, 36, [], 36⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340305538834 618475290624 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 144552 (mod 262144): B = 341041639186 (mod 618475290624), clock 36, endpoint 640897967 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨341041639186, 618475290624⟩, 36, [], 36⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341041639186 618475290624 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 144583 (mod 262144): B = 341114777362 (mod 618475290624), clock 36, endpoint 1923106232 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨341114777362, 618475290624⟩, 36, [], 36⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341114777362 618475290624 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 144728 (mod 262144): B = 341456875282 (mod 618475290624), clock 36, endpoint 641678294 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨341456875282, 618475290624⟩, 36, [], 36⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341456875282 618475290624 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 144739 (mod 262144): B = 341482827538 (mod 618475290624), clock 36, endpoint 1925181191 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨341482827538, 618475290624⟩, 36, [], 36⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341482827538 618475290624 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 144830 (mod 262144): B = 341697523474 (mod 618475290624), clock 36, endpoint 214043510 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨341697523474, 618475290624⟩, 36, [], 36⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341697523474 618475290624 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 144847 (mod 262144): B = 341737631506 (mod 618475290624), clock 36, endpoint 642205901 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨341737631506, 618475290624⟩, 36, [], 36⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341737631506 618475290624 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 144992 (mod 262144): B = 342079729426 (mod 618475290624), clock 36, endpoint 1928546354 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨342079729426, 618475290624⟩, 36, [], 36⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342079729426 618475290624 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 145092 (mod 262144): B = 342315659026 (mod 618475290624), clock 36, endpoint 1929876455 + 3486784401 z. -/
def route838 : Chain :=
  ⟨⟨342315659026, 618475290624⟩, 36, [], 36⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342315659026 618475290624 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 145286 (mod 262144): B = 342773362450 (mod 618475290624), clock 36, endpoint 5797370558 + 10460353203 z. -/
def route839 : Chain :=
  ⟨⟨342773362450, 618475290624⟩, 36, [], 36⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342773362450 618475290624 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 145294 (mod 262144): B = 342792236818 (mod 618475290624), clock 36, endpoint 644187755 + 1162261467 z. -/
def route840 : Chain :=
  ⟨⟨342792236818, 618475290624⟩, 36, [], 36⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342792236818 618475290624 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 145514 (mod 262144): B = 343311281938 (mod 618475290624), clock 36, endpoint 5806468460 + 10460353203 z. -/
def route841 : Chain :=
  ⟨⟨343311281938, 618475290624⟩, 36, [], 36⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343311281938 618475290624 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 145532 (mod 262144): B = 343353749266 (mod 618475290624), clock 36, endpoint 645242969 + 1162261467 z. -/
def route842 : Chain :=
  ⟨⟨343353749266, 618475290624⟩, 36, [], 36⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343353749266 618475290624 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 145570 (mod 262144): B = 343443402514 (mod 618475290624), clock 36, endpoint 645411449 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨343443402514, 618475290624⟩, 36, [], 36⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343443402514 618475290624 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 145655 (mod 262144): B = 343643942674 (mod 618475290624), clock 36, endpoint 1937364932 + 3486784401 z. -/
def route844 : Chain :=
  ⟨⟨343643942674, 618475290624⟩, 36, [], 36⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343643942674 618475290624 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 145846 (mod 262144): B = 344094568210 (mod 618475290624), clock 36, endpoint 646635143 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨344094568210, 618475290624⟩, 36, [], 36⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344094568210 618475290624 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 145896 (mod 262144): B = 344212533010 (mod 618475290624), clock 36, endpoint 17465134322 + 31381059609 z. -/
def route846 : Chain :=
  ⟨⟨344212533010, 618475290624⟩, 36, [], 36⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344212533010 618475290624 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 146022 (mod 262144): B = 344509804306 (mod 618475290624), clock 36, endpoint 647415470 + 1162261467 z. -/
def route847 : Chain :=
  ⟨⟨344509804306, 618475290624⟩, 36, [], 36⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344509804306 618475290624 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 146087 (mod 262144): B = 344663158546 (mod 618475290624), clock 36, endpoint 647703659 + 1162261467 z. -/
def route848 : Chain :=
  ⟨⟨344663158546, 618475290624⟩, 36, [], 36⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344663158546 618475290624 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 146219 (mod 262144): B = 344974585618 (mod 618475290624), clock 36, endpoint 1944866711 + 3486784401 z. -/
def route849 : Chain :=
  ⟨⟨344974585618, 618475290624⟩, 36, [], 36⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344974585618 618475290624 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 146312 (mod 262144): B = 345194000146 (mod 618475290624), clock 36, endpoint 648701237 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨345194000146, 618475290624⟩, 36, [], 36⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345194000146 618475290624 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 146319 (mod 262144): B = 345210515218 (mod 618475290624), clock 36, endpoint 216244091 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨345210515218, 618475290624⟩, 36, [], 36⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345210515218 618475290624 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 146577 (mod 262144): B = 345819213586 (mod 618475290624), clock 36, endpoint 649876160 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨345819213586, 618475290624⟩, 36, [], 36⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345819213586 618475290624 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 146593 (mod 262144): B = 345856962322 (mod 618475290624), clock 36, endpoint 52645714958 + 94143178827 z. -/
def route853 : Chain :=
  ⟨⟨345856962322, 618475290624⟩, 36, [], 36⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345856962322 618475290624 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 146631 (mod 262144): B = 345946615570 (mod 618475290624), clock 36, endpoint 5851040204 + 10460353203 z. -/
def route854 : Chain :=
  ⟨⟨345946615570, 618475290624⟩, 36, [], 36⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345946615570 618475290624 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 147104 (mod 262144): B = 347062562578 (mod 618475290624), clock 36, endpoint 217404236 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨347062562578, 618475290624⟩, 36, [], 36⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347062562578 618475290624 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 147140 (mod 262144): B = 347147497234 (mod 618475290624), clock 36, endpoint 5871350873 + 10460353203 z. -/
def route856 : Chain :=
  ⟨⟨347147497234, 618475290624⟩, 36, [], 36⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347147497234 618475290624 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 147335 (mod 262144): B = 347607559954 (mod 618475290624), clock 36, endpoint 653236886 + 1162261467 z. -/
def route857 : Chain :=
  ⟨⟨347607559954, 618475290624⟩, 36, [], 36⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347607559954 618475290624 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 147480 (mod 262144): B = 347949657874 (mod 618475290624), clock 36, endpoint 1961639309 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨347949657874, 618475290624⟩, 36, [], 36⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347949657874 618475290624 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 147580 (mod 262144): B = 348185587474 (mod 618475290624), clock 36, endpoint 1962969410 + 3486784401 z. -/
def route859 : Chain :=
  ⟨⟨348185587474, 618475290624⟩, 36, [], 36⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348185587474 618475290624 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 147745 (mod 262144): B = 348574871314 (mod 618475290624), clock 36, endpoint 1965164078 + 3486784401 z. -/
def route860 : Chain :=
  ⟨⟨348574871314, 618475290624⟩, 36, [], 36⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348574871314 618475290624 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 147894 (mod 262144): B = 348926406418 (mod 618475290624), clock 36, endpoint 1967145932 + 3486784401 z. -/
def route861 : Chain :=
  ⟨⟨348926406418, 618475290624⟩, 36, [], 36⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348926406418 618475290624 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 147932 (mod 262144): B = 349016059666 (mod 618475290624), clock 36, endpoint 1967651372 + 3486784401 z. -/
def route862 : Chain :=
  ⟨⟨349016059666, 618475290624⟩, 36, [], 36⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349016059666 618475290624 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 148151 (mod 262144): B = 349532745490 (mod 618475290624), clock 36, endpoint 5911692884 + 10460353203 z. -/
def route863 : Chain :=
  ⟨⟨349532745490, 618475290624⟩, 36, [], 36⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349532745490 618475290624 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 149076 (mod 262144): B = 351715094290 (mod 618475290624), clock 36, endpoint 660955916 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨351715094290, 618475290624⟩, 36, [], 36⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351715094290 618475290624 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 149383 (mod 262144): B = 352439398162 (mod 618475290624), clock 36, endpoint 1986951161 + 3486784401 z. -/
def route865 : Chain :=
  ⟨⟨352439398162, 618475290624⟩, 36, [], 36⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352439398162 618475290624 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 150122 (mod 262144): B = 354182917906 (mod 618475290624), clock 36, endpoint 1996780619 + 3486784401 z. -/
def route866 : Chain :=
  ⟨⟨354182917906, 618475290624⟩, 36, [], 36⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354182917906 618475290624 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 150262 (mod 262144): B = 354513219346 (mod 618475290624), clock 36, endpoint 5995928288 + 10460353203 z. -/
def route867 : Chain :=
  ⟨⟨354513219346, 618475290624⟩, 36, [], 36⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354513219346 618475290624 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 150270 (mod 262144): B = 354532093714 (mod 618475290624), clock 36, endpoint 666249725 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨354532093714, 618475290624⟩, 36, [], 36⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354532093714 618475290624 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 150404 (mod 262144): B = 354848239378 (mod 618475290624), clock 36, endpoint 6001594526 + 10460353203 z. -/
def route869 : Chain :=
  ⟨⟨354848239378, 618475290624⟩, 36, [], 36⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354848239378 618475290624 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 150418 (mod 262144): B = 354881269522 (mod 618475290624), clock 36, endpoint 2000717723 + 3486784401 z. -/
def route870 : Chain :=
  ⟨⟨354881269522, 618475290624⟩, 36, [], 36⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354881269522 618475290624 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 150490 (mod 262144): B = 355051138834 (mod 618475290624), clock 36, endpoint 6005026190 + 10460353203 z. -/
def route871 : Chain :=
  ⟨⟨355051138834, 618475290624⟩, 36, [], 36⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355051138834 618475290624 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 150922 (mod 262144): B = 356070354706 (mod 618475290624), clock 36, endpoint 6022264322 + 10460353203 z. -/
def route872 : Chain :=
  ⟨⟨356070354706, 618475290624⟩, 36, [], 36⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356070354706 618475290624 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 151121 (mod 262144): B = 356539854610 (mod 618475290624), clock 36, endpoint 2010068345 + 3486784401 z. -/
def route873 : Chain :=
  ⟨⟨356539854610, 618475290624⟩, 36, [], 36⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356539854610 618475290624 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 151186 (mod 262144): B = 356693208850 (mod 618475290624), clock 36, endpoint 2010932912 + 3486784401 z. -/
def route874 : Chain :=
  ⟨⟨356693208850, 618475290624⟩, 36, [], 36⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356693208850 618475290624 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 151238 (mod 262144): B = 356815892242 (mod 618475290624), clock 36, endpoint 223513841 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨356815892242, 618475290624⟩, 36, [], 36⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356815892242 618475290624 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 151569 (mod 262144): B = 357596819218 (mod 618475290624), clock 36, endpoint 54432734528 + 94143178827 z. -/
def route876 : Chain :=
  ⟨⟨357596819218, 618475290624⟩, 36, [], 36⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357596819218 618475290624 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 152342 (mod 262144): B = 359420555026 (mod 618475290624), clock 36, endpoint 18236780093 + 31381059609 z. -/
def route877 : Chain :=
  ⟨⟨359420555026, 618475290624⟩, 36, [], 36⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359420555026 618475290624 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 152399 (mod 262144): B = 359555034898 (mod 618475290624), clock 36, endpoint 2027067059 + 3486784401 z. -/
def route878 : Chain :=
  ⟨⟨359555034898, 618475290624⟩, 36, [], 36⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359555034898 618475290624 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 152456 (mod 262144): B = 359689514770 (mod 618475290624), clock 36, endpoint 2027825219 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨359689514770, 618475290624⟩, 36, [], 36⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359689514770 618475290624 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 153239 (mod 262144): B = 361536843538 (mod 618475290624), clock 36, endpoint 2038239920 + 3486784401 z. -/
def route880 : Chain :=
  ⟨⟨361536843538, 618475290624⟩, 36, [], 36⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361536843538 618475290624 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 153248 (mod 262144): B = 361558077202 (mod 618475290624), clock 36, endpoint 679453211 + 1162261467 z. -/
def route881 : Chain :=
  ⟨⟨361558077202, 618475290624⟩, 36, [], 36⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361558077202 618475290624 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 153398 (mod 262144): B = 361911971602 (mod 618475290624), clock 36, endpoint 2040354785 + 3486784401 z. -/
def route882 : Chain :=
  ⟨⟨361911971602, 618475290624⟩, 36, [], 36⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361911971602 618475290624 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 153674 (mod 262144): B = 362563137298 (mod 618475290624), clock 36, endpoint 2044025867 + 3486784401 z. -/
def route883 : Chain :=
  ⟨⟨362563137298, 618475290624⟩, 36, [], 36⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362563137298 618475290624 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 153708 (mod 262144): B = 362643353362 (mod 618475290624), clock 36, endpoint 681492701 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨362643353362, 618475290624⟩, 36, [], 36⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362643353362 618475290624 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 154041 (mod 262144): B = 363428998930 (mod 618475290624), clock 36, endpoint 682969115 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨363428998930, 618475290624⟩, 36, [], 36⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363428998930 618475290624 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 154078 (mod 262144): B = 363516292882 (mod 618475290624), clock 36, endpoint 227711054 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨363516292882, 618475290624⟩, 36, [], 36⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363516292882 618475290624 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 154122 (mod 262144): B = 363620101906 (mod 618475290624), clock 36, endpoint 6149954180 + 10460353203 z. -/
def route887 : Chain :=
  ⟨⟨363620101906, 618475290624⟩, 36, [], 36⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363620101906 618475290624 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 154538 (mod 262144): B = 364601569042 (mod 618475290624), clock 36, endpoint 6166553861 + 10460353203 z. -/
def route888 : Chain :=
  ⟨⟨364601569042, 618475290624⟩, 36, [], 36⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364601569042 618475290624 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 154619 (mod 262144): B = 364792672018 (mod 618475290624), clock 36, endpoint 6169786010 + 10460353203 z. -/
def route889 : Chain :=
  ⟨⟨364792672018, 618475290624⟩, 36, [], 36⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364792672018 618475290624 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 155098 (mod 262144): B = 365922774802 (mod 618475290624), clock 36, endpoint 2062966529 + 3486784401 z. -/
def route890 : Chain :=
  ⟨⟨365922774802, 618475290624⟩, 36, [], 36⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365922774802 618475290624 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 155530 (mod 262144): B = 366941990674 (mod 618475290624), clock 36, endpoint 689570858 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨366941990674, 618475290624⟩, 36, [], 36⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366941990674 618475290624 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 155886 (mod 262144): B = 367781900050 (mod 618475290624), clock 36, endpoint 2073447740 + 3486784401 z. -/
def route892 : Chain :=
  ⟨⟨367781900050, 618475290624⟩, 36, [], 36⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367781900050 618475290624 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 155955 (mod 262144): B = 367944691474 (mod 618475290624), clock 36, endpoint 691455170 + 1162261467 z. -/
def route893 : Chain :=
  ⟨⟨367944691474, 618475290624⟩, 36, [], 36⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367944691474 618475290624 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 156169 (mod 262144): B = 368449580818 (mod 618475290624), clock 36, endpoint 692403977 + 1162261467 z. -/
def route894 : Chain :=
  ⟨⟨368449580818, 618475290624⟩, 36, [], 36⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368449580818 618475290624 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 156252 (mod 262144): B = 368645402386 (mod 618475290624), clock 36, endpoint 230923991 + 387420489 z. -/
def route895 : Chain :=
  ⟨⟨368645402386, 618475290624⟩, 36, [], 36⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368645402386 618475290624 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 156264 (mod 262144): B = 368673713938 (mod 618475290624), clock 36, endpoint 692825177 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨368673713938, 618475290624⟩, 36, [], 36⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368673713938 618475290624 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 156502 (mod 262144): B = 369235226386 (mod 618475290624), clock 36, endpoint 693880391 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨369235226386, 618475290624⟩, 36, [], 36⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369235226386 618475290624 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 156640 (mod 262144): B = 369560809234 (mod 618475290624), clock 36, endpoint 6250430144 + 10460353203 z. -/
def route898 : Chain :=
  ⟨⟨369560809234, 618475290624⟩, 36, [], 36⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369560809234 618475290624 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 156904 (mod 262144): B = 370183663378 (mod 618475290624), clock 36, endpoint 2086988186 + 3486784401 z. -/
def route899 : Chain :=
  ⟨⟨370183663378, 618475290624⟩, 36, [], 36⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370183663378 618475290624 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 156954 (mod 262144): B = 370301628178 (mod 618475290624), clock 36, endpoint 695884412 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨370301628178, 618475290624⟩, 36, [], 36⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370301628178 618475290624 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 156955 (mod 262144): B = 370303987474 (mod 618475290624), clock 36, endpoint 6262999607 + 10460353203 z. -/
def route901 : Chain :=
  ⟨⟨370303987474, 618475290624⟩, 36, [], 36⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370303987474 618475290624 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 157137 (mod 262144): B = 370733379346 (mod 618475290624), clock 36, endpoint 6270261968 + 10460353203 z. -/
def route902 : Chain :=
  ⟨⟨370733379346, 618475290624⟩, 36, [], 36⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370733379346 618475290624 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 157217 (mod 262144): B = 370922123026 (mod 618475290624), clock 36, endpoint 6273454214 + 10460353203 z. -/
def route903 : Chain :=
  ⟨⟨370922123026, 618475290624⟩, 36, [], 36⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370922123026 618475290624 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 157796 (mod 262144): B = 372288155410 (mod 618475290624), clock 36, endpoint 699617567 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨372288155410, 618475290624⟩, 36, [], 36⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372288155410 618475290624 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 158003 (mod 262144): B = 372776529682 (mod 618475290624), clock 36, endpoint 2101606013 + 3486784401 z. -/
def route905 : Chain :=
  ⟨⟨372776529682, 618475290624⟩, 36, [], 36⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372776529682 618475290624 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 158215 (mod 262144): B = 373276700434 (mod 618475290624), clock 36, endpoint 2104425830 + 3486784401 z. -/
def route906 : Chain :=
  ⟨⟨373276700434, 618475290624⟩, 36, [], 36⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373276700434 618475290624 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 158455 (mod 262144): B = 373842931474 (mod 618475290624), clock 36, endpoint 18968562686 + 31381059609 z. -/
def route907 : Chain :=
  ⟨⟨373842931474, 618475290624⟩, 36, [], 36⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373842931474 618475290624 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 158684 (mod 262144): B = 374383210258 (mod 618475290624), clock 36, endpoint 703554671 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨374383210258, 618475290624⟩, 36, [], 36⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374383210258 618475290624 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 158740 (mod 262144): B = 374515330834 (mod 618475290624), clock 36, endpoint 234600986 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨374515330834, 618475290624⟩, 36, [], 36⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374515330834 618475290624 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 158886 (mod 262144): B = 374859788050 (mod 618475290624), clock 36, endpoint 6340052456 + 10460353203 z. -/
def route910 : Chain :=
  ⟨⟨374859788050, 618475290624⟩, 36, [], 36⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374859788050 618475290624 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 159002 (mod 262144): B = 375133466386 (mod 618475290624), clock 36, endpoint 2114893739 + 3486784401 z. -/
def route911 : Chain :=
  ⟨⟨375133466386, 618475290624⟩, 36, [], 36⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375133466386 618475290624 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 159017 (mod 262144): B = 375168855826 (mod 618475290624), clock 36, endpoint 705031085 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨375168855826, 618475290624⟩, 36, [], 36⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375168855826 618475290624 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 159054 (mod 262144): B = 375256149778 (mod 618475290624), clock 36, endpoint 235065044 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨375256149778, 618475290624⟩, 36, [], 36⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375256149778 618475290624 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 159806 (mod 262144): B = 377030340370 (mod 618475290624), clock 36, endpoint 19130289878 + 31381059609 z. -/
def route914 : Chain :=
  ⟨⟨377030340370, 618475290624⟩, 36, [], 36⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377030340370 618475290624 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 159844 (mod 262144): B = 377119993618 (mod 618475290624), clock 36, endpoint 2126093204 + 3486784401 z. -/
def route915 : Chain :=
  ⟨⟨377119993618, 618475290624⟩, 36, [], 36⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377119993618 618475290624 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 159921 (mod 262144): B = 377301659410 (mod 618475290624), clock 36, endpoint 6381352145 + 10460353203 z. -/
def route916 : Chain :=
  ⟨⟨377301659410, 618475290624⟩, 36, [], 36⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377301659410 618475290624 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 160506 (mod 262144): B = 378681847570 (mod 618475290624), clock 36, endpoint 711632828 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨378681847570, 618475290624⟩, 36, [], 36⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378681847570 618475290624 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 160522 (mod 262144): B = 378719596306 (mod 618475290624), clock 36, endpoint 57648005066 + 94143178827 z. -/
def route918 : Chain :=
  ⟨⟨378719596306, 618475290624⟩, 36, [], 36⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378719596306 618475290624 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 161153 (mod 262144): B = 380208312082 (mod 618475290624), clock 36, endpoint 714501416 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨380208312082, 618475290624⟩, 36, [], 36⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380208312082 618475290624 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 161228 (mod 262144): B = 380385259282 (mod 618475290624), clock 36, endpoint 238277981 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨380385259282, 618475290624⟩, 36, [], 36⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380385259282 618475290624 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 161249 (mod 262144): B = 380434804498 (mod 618475290624), clock 36, endpoint 2144781146 + 3486784401 z. -/
def route921 : Chain :=
  ⟨⟨380434804498, 618475290624⟩, 36, [], 36⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380434804498 618475290624 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 161276 (mod 262144): B = 380498505490 (mod 618475290624), clock 36, endpoint 173756362133 + 282429536481 z. -/
def route922 : Chain :=
  ⟨⟨380498505490, 618475290624⟩, 36, [], 36⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380498505490 618475290624 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 161563 (mod 262144): B = 381175623442 (mod 618475290624), clock 36, endpoint 2148957668 + 3486784401 z. -/
def route923 : Chain :=
  ⟨⟨381175623442, 618475290624⟩, 36, [], 36⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381175623442 618475290624 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 162081 (mod 262144): B = 382397738770 (mod 618475290624), clock 36, endpoint 2155847600 + 3486784401 z. -/
def route924 : Chain :=
  ⟨⟨382397738770, 618475290624⟩, 36, [], 36⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382397738770 618475290624 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 162408 (mod 262144): B = 383169228562 (mod 618475290624), clock 36, endpoint 2160197039 + 3486784401 z. -/
def route925 : Chain :=
  ⟨⟨383169228562, 618475290624⟩, 36, [], 36⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383169228562 618475290624 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 162872 (mod 262144): B = 384263941906 (mod 618475290624), clock 36, endpoint 6499106138 + 10460353203 z. -/
def route926 : Chain :=
  ⟨⟨384263941906, 618475290624⟩, 36, [], 36⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384263941906 618475290624 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 163151 (mod 262144): B = 384922185490 (mod 618475290624), clock 36, endpoint 723359900 + 1162261467 z. -/
def route927 : Chain :=
  ⟨⟨384922185490, 618475290624⟩, 36, [], 36⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384922185490 618475290624 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 163302 (mod 262144): B = 385278439186 (mod 618475290624), clock 36, endpoint 2172088154 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨385278439186, 618475290624⟩, 36, [], 36⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385278439186 618475290624 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 163350 (mod 262144): B = 385391685394 (mod 618475290624), clock 36, endpoint 2172726605 + 3486784401 z. -/
def route929 : Chain :=
  ⟨⟨385391685394, 618475290624⟩, 36, [], 36⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385391685394 618475290624 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 163362 (mod 262144): B = 385419996946 (mod 618475290624), clock 36, endpoint 6518658647 + 10460353203 z. -/
def route930 : Chain :=
  ⟨⟨385419996946, 618475290624⟩, 36, [], 36⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385419996946 618475290624 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 163419 (mod 262144): B = 385554476818 (mod 618475290624), clock 36, endpoint 724548125 + 1162261467 z. -/
def route931 : Chain :=
  ⟨⟨385554476818, 618475290624⟩, 36, [], 36⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385554476818 618475290624 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 163966 (mod 262144): B = 386845011730 (mod 618475290624), clock 36, endpoint 726973346 + 1162261467 z. -/
def route932 : Chain :=
  ⟨⟨386845011730, 618475290624⟩, 36, [], 36⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386845011730 618475290624 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 164070 (mod 262144): B = 387090378514 (mod 618475290624), clock 36, endpoint 2182303343 + 3486784401 z. -/
def route933 : Chain :=
  ⟨⟨387090378514, 618475290624⟩, 36, [], 36⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387090378514 618475290624 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 164104 (mod 262144): B = 387170594578 (mod 618475290624), clock 36, endpoint 6548266739 + 10460353203 z. -/
def route934 : Chain :=
  ⟨⟨387170594578, 618475290624⟩, 36, [], 36⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387170594578 618475290624 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 164458 (mod 262144): B = 388005785362 (mod 618475290624), clock 36, endpoint 2187464141 + 3486784401 z. -/
def route935 : Chain :=
  ⟨⟨388005785362, 618475290624⟩, 36, [], 36⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388005785362 618475290624 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 164839 (mod 262144): B = 388904677138 (mod 618475290624), clock 36, endpoint 2192531834 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨388904677138, 618475290624⟩, 36, [], 36⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388904677138 618475290624 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 165198 (mod 262144): B = 389751664402 (mod 618475290624), clock 36, endpoint 732435635 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨389751664402, 618475290624⟩, 36, [], 36⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389751664402 618475290624 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 165467 (mod 262144): B = 390386315026 (mod 618475290624), clock 36, endpoint 2200884878 + 3486784401 z. -/
def route938 : Chain :=
  ⟨⟨390386315026, 618475290624⟩, 36, [], 36⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390386315026 618475290624 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 165976 (mod 262144): B = 391587196690 (mod 618475290624), clock 36, endpoint 2207655101 + 3486784401 z. -/
def route939 : Chain :=
  ⟨⟨391587196690, 618475290624⟩, 36, [], 36⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391587196690 618475290624 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 166234 (mod 262144): B = 392195895058 (mod 618475290624), clock 36, endpoint 2211086765 + 3486784401 z. -/
def route940 : Chain :=
  ⟨⟨392195895058, 618475290624⟩, 36, [], 36⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392195895058 618475290624 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 166391 (mod 262144): B = 392566304530 (mod 618475290624), clock 36, endpoint 2213175026 + 3486784401 z. -/
def route941 : Chain :=
  ⟨⟨392566304530, 618475290624⟩, 36, [], 36⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392566304530 618475290624 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 166454 (mod 262144): B = 392714940178 (mod 618475290624), clock 36, endpoint 738004331 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨392714940178, 618475290624⟩, 36, [], 36⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392714940178 618475290624 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 166849 (mod 262144): B = 393646862098 (mod 618475290624), clock 36, endpoint 6657800690 + 10460353203 z. -/
def route943 : Chain :=
  ⟨⟨393646862098, 618475290624⟩, 36, [], 36⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393646862098 618475290624 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 166906 (mod 262144): B = 393781341970 (mod 618475290624), clock 36, endpoint 740008352 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨393781341970, 618475290624⟩, 36, [], 36⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393781341970 618475290624 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 167008 (mod 262144): B = 394021990162 (mod 618475290624), clock 36, endpoint 246820196 + 387420489 z. -/
def route945 : Chain :=
  ⟨⟨394021990162, 618475290624⟩, 36, [], 36⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394021990162 618475290624 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 167385 (mod 262144): B = 394911444754 (mod 618475290624), clock 36, endpoint 6679188740 + 10460353203 z. -/
def route946 : Chain :=
  ⟨⟨394911444754, 618475290624⟩, 36, [], 36⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394911444754 618475290624 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 167714 (mod 262144): B = 395687653138 (mod 618475290624), clock 36, endpoint 2230772285 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨395687653138, 618475290624⟩, 36, [], 36⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395687653138 618475290624 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 167718 (mod 262144): B = 395697090322 (mod 618475290624), clock 36, endpoint 6692476466 + 10460353203 z. -/
def route948 : Chain :=
  ⟨⟨395697090322, 618475290624⟩, 36, [], 36⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395697090322 618475290624 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 168024 (mod 262144): B = 396419034898 (mod 618475290624), clock 36, endpoint 6704686811 + 10460353203 z. -/
def route949 : Chain :=
  ⟨⟨396419034898, 618475290624⟩, 36, [], 36⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396419034898 618475290624 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 168546 (mod 262144): B = 397650587410 (mod 618475290624), clock 36, endpoint 2241838739 + 3486784401 z. -/
def route950 : Chain :=
  ⟨⟨397650587410, 618475290624⟩, 36, [], 36⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397650587410 618475290624 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 168824 (mod 262144): B = 398306471698 (mod 618475290624), clock 36, endpoint 2245536425 + 3486784401 z. -/
def route951 : Chain :=
  ⟨⟨398306471698, 618475290624⟩, 36, [], 36⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398306471698 618475290624 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 168942 (mod 262144): B = 398584868626 (mod 618475290624), clock 36, endpoint 749035316 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨398584868626, 618475290624⟩, 36, [], 36⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398584868626 618475290624 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 168950 (mod 262144): B = 398603742994 (mod 618475290624), clock 36, endpoint 749070785 + 1162261467 z. -/
def route953 : Chain :=
  ⟨⟨398603742994, 618475290624⟩, 36, [], 36⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398603742994 618475290624 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 168954 (mod 262144): B = 398613180178 (mod 618475290624), clock 36, endpoint 2247265559 + 3486784401 z. -/
def route954 : Chain :=
  ⟨⟨398613180178, 618475290624⟩, 36, [], 36⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398613180178 618475290624 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 169099 (mod 262144): B = 398955278098 (mod 618475290624), clock 36, endpoint 749731403 + 1162261467 z. -/
def route955 : Chain :=
  ⟨⟨398955278098, 618475290624⟩, 36, [], 36⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398955278098 618475290624 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 169286 (mod 262144): B = 399396466450 (mod 618475290624), clock 36, endpoint 2251681499 + 3486784401 z. -/
def route956 : Chain :=
  ⟨⟨399396466450, 618475290624⟩, 36, [], 36⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399396466450 618475290624 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 169434 (mod 262144): B = 399745642258 (mod 618475290624), clock 36, endpoint 2253650051 + 3486784401 z. -/
def route957 : Chain :=
  ⟨⟨399745642258, 618475290624⟩, 36, [], 36⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399745642258 618475290624 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 169496 (mod 262144): B = 399891918610 (mod 618475290624), clock 36, endpoint 250497191 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨399891918610, 618475290624⟩, 36, [], 36⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399891918610 618475290624 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 170024 (mod 262144): B = 401137626898 (mod 618475290624), clock 36, endpoint 251277518 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨401137626898, 618475290624⟩, 36, [], 36⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401137626898 618475290624 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 170041 (mod 262144): B = 401177734930 (mod 618475290624), clock 36, endpoint 6785171327 + 10460353203 z. -/
def route960 : Chain :=
  ⟨⟨401177734930, 618475290624⟩, 36, [], 36⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401177734930 618475290624 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 170202 (mod 262144): B = 401557581586 (mod 618475290624), clock 36, endpoint 2263865240 + 3486784401 z. -/
def route961 : Chain :=
  ⟨⟨401557581586, 618475290624⟩, 36, [], 36⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401557581586 618475290624 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 170289 (mod 262144): B = 401762840338 (mod 618475290624), clock 36, endpoint 6795067286 + 10460353203 z. -/
def route962 : Chain :=
  ⟨⟨401762840338, 618475290624⟩, 36, [], 36⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401762840338 618475290624 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 170324 (mod 262144): B = 401845415698 (mod 618475290624), clock 36, endpoint 2265487967 + 3486784401 z. -/
def route963 : Chain :=
  ⟨⟨401845415698, 618475290624⟩, 36, [], 36⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401845415698 618475290624 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 170615 (mod 262144): B = 402531970834 (mod 618475290624), clock 36, endpoint 756452855 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨402531970834, 618475290624⟩, 36, [], 36⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402531970834 618475290624 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 170814 (mod 262144): B = 403001470738 (mod 618475290624), clock 36, endpoint 2272005470 + 3486784401 z. -/
def route965 : Chain :=
  ⟨⟨403001470738, 618475290624⟩, 36, [], 36⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403001470738 618475290624 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 170826 (mod 262144): B = 403029782290 (mod 618475290624), clock 36, endpoint 6816495242 + 10460353203 z. -/
def route966 : Chain :=
  ⟨⟨403029782290, 618475290624⟩, 36, [], 36⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403029782290 618475290624 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 170902 (mod 262144): B = 403209088786 (mod 618475290624), clock 36, endpoint 757725320 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨403209088786, 618475290624⟩, 36, [], 36⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403209088786 618475290624 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 170948 (mod 262144): B = 403317616402 (mod 618475290624), clock 36, endpoint 757929269 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨403317616402, 618475290624⟩, 36, [], 36⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403317616402 618475290624 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 171034 (mod 262144): B = 403520515858 (mod 618475290624), clock 36, endpoint 2274931694 + 3486784401 z. -/
def route969 : Chain :=
  ⟨⟨403520515858, 618475290624⟩, 36, [], 36⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403520515858 618475290624 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 171180 (mod 262144): B = 403864973074 (mod 618475290624), clock 36, endpoint 252985961 + 387420489 z. -/
def route970 : Chain :=
  ⟨⟨403864973074, 618475290624⟩, 36, [], 36⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403864973074 618475290624 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 171708 (mod 262144): B = 405110681362 (mod 618475290624), clock 36, endpoint 253766288 + 387420489 z. -/
def route971 : Chain :=
  ⟨⟨405110681362, 618475290624⟩, 36, [], 36⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405110681362 618475290624 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 171922 (mod 262144): B = 405615570706 (mod 618475290624), clock 36, endpoint 2286743006 + 3486784401 z. -/
def route972 : Chain :=
  ⟨⟨405615570706, 618475290624⟩, 36, [], 36⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405615570706 618475290624 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 172284 (mod 262144): B = 406469635858 (mod 618475290624), clock 36, endpoint 2291557979 + 3486784401 z. -/
def route973 : Chain :=
  ⟨⟨406469635858, 618475290624⟩, 36, [], 36⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406469635858 618475290624 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 172690 (mod 262144): B = 407427510034 (mod 618475290624), clock 36, endpoint 2296958195 + 3486784401 z. -/
def route974 : Chain :=
  ⟨⟨407427510034, 618475290624⟩, 36, [], 36⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407427510034 618475290624 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 172699 (mod 262144): B = 407448743698 (mod 618475290624), clock 36, endpoint 2297077904 + 3486784401 z. -/
def route975 : Chain :=
  ⟨⟨407448743698, 618475290624⟩, 36, [], 36⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407448743698 618475290624 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 173152 (mod 262144): B = 408517504786 (mod 618475290624), clock 36, endpoint 767701091 + 1162261467 z. -/
def route976 : Chain :=
  ⟨⟨408517504786, 618475290624⟩, 36, [], 36⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408517504786 618475290624 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 173159 (mod 262144): B = 408534019858 (mod 618475290624), clock 36, endpoint 255910709 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨408534019858, 618475290624⟩, 36, [], 36⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408534019858 618475290624 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 173739 (mod 262144): B = 409902411538 (mod 618475290624), clock 36, endpoint 6932732915 + 10460353203 z. -/
def route978 : Chain :=
  ⟨⟨409902411538, 618475290624⟩, 36, [], 36⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409902411538 618475290624 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 173873 (mod 262144): B = 410218557202 (mod 618475290624), clock 36, endpoint 20814239783 + 31381059609 z. -/
def route979 : Chain :=
  ⟨⟨410218557202, 618475290624⟩, 36, [], 36⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410218557202 618475290624 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 173926 (mod 262144): B = 410343599890 (mod 618475290624), clock 36, endpoint 771132755 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨410343599890, 618475290624⟩, 36, [], 36⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410343599890 618475290624 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 174262 (mod 262144): B = 411136323346 (mod 618475290624), clock 36, endpoint 2317867409 + 3486784401 z. -/
def route981 : Chain :=
  ⟨⟨411136323346, 618475290624⟩, 36, [], 36⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411136323346 618475290624 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 174313 (mod 262144): B = 411256647442 (mod 618475290624), clock 36, endpoint 6955637285 + 10460353203 z. -/
def route982 : Chain :=
  ⟨⟨411256647442, 618475290624⟩, 36, [], 36⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411256647442 618475290624 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 174314 (mod 262144): B = 411259006738 (mod 618475290624), clock 36, endpoint 20867031557 + 31381059609 z. -/
def route983 : Chain :=
  ⟨⟨411259006738, 618475290624⟩, 36, [], 36⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411259006738 618475290624 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 174472 (mod 262144): B = 411631775506 (mod 618475290624), clock 36, endpoint 257851181 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨411631775506, 618475290624⟩, 36, [], 36⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411631775506 618475290624 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 174849 (mod 262144): B = 412521230098 (mod 618475290624), clock 36, endpoint 6977025335 + 10460353203 z. -/
def route985 : Chain :=
  ⟨⟨412521230098, 618475290624⟩, 36, [], 36⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412521230098 618475290624 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 175000 (mod 262144): B = 412877483794 (mod 618475290624), clock 36, endpoint 258631508 + 387420489 z. -/
def route986 : Chain :=
  ⟨⟨412877483794, 618475290624⟩, 36, [], 36⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412877483794 618475290624 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 175122 (mod 262144): B = 413165317906 (mod 618475290624), clock 36, endpoint 2329306292 + 3486784401 z. -/
def route987 : Chain :=
  ⟨⟨413165317906, 618475290624⟩, 36, [], 36⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413165317906 618475290624 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 175178 (mod 262144): B = 413297438482 (mod 618475290624), clock 36, endpoint 2330051150 + 3486784401 z. -/
def route988 : Chain :=
  ⟨⟨413297438482, 618475290624⟩, 36, [], 36⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413297438482 618475290624 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 175591 (mod 262144): B = 414271827730 (mod 618475290624), clock 36, endpoint 778514825 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨414271827730, 618475290624⟩, 36, [], 36⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414271827730 618475290624 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 175640 (mod 262144): B = 414387433234 (mod 618475290624), clock 36, endpoint 778732076 + 1162261467 z. -/
def route990 : Chain :=
  ⟨⟨414387433234, 618475290624⟩, 36, [], 36⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414387433234 618475290624 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 175751 (mod 262144): B = 414649315090 (mod 618475290624), clock 36, endpoint 2337672638 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨414649315090, 618475290624⟩, 36, [], 36⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414649315090 618475290624 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 175899 (mod 262144): B = 414998490898 (mod 618475290624), clock 36, endpoint 2339641190 + 3486784401 z. -/
def route992 : Chain :=
  ⟨⟨414998490898, 618475290624⟩, 36, [], 36⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414998490898 618475290624 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 175928 (mod 262144): B = 415066910482 (mod 618475290624), clock 36, endpoint 2340026921 + 3486784401 z. -/
def route993 : Chain :=
  ⟨⟨415066910482, 618475290624⟩, 36, [], 36⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415066910482 618475290624 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 176168 (mod 262144): B = 415633141522 (mod 618475290624), clock 36, endpoint 781073057 + 1162261467 z. -/
def route994 : Chain :=
  ⟨⟨415633141522, 618475290624⟩, 36, [], 36⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415633141522 618475290624 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 176177 (mod 262144): B = 415654375186 (mod 618475290624), clock 36, endpoint 2343338876 + 3486784401 z. -/
def route995 : Chain :=
  ⟨⟨415654375186, 618475290624⟩, 36, [], 36⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415654375186 618475290624 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 176406 (mod 262144): B = 416194653970 (mod 618475290624), clock 36, endpoint 782128271 + 1162261467 z. -/
def route996 : Chain :=
  ⟨⟨416194653970, 618475290624⟩, 36, [], 36⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416194653970 618475290624 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 176418 (mod 262144): B = 416222965522 (mod 618475290624), clock 36, endpoint 2346544424 + 3486784401 z. -/
def route997 : Chain :=
  ⟨⟨416222965522, 618475290624⟩, 36, [], 36⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416222965522 618475290624 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 176454 (mod 262144): B = 416307900178 (mod 618475290624), clock 36, endpoint 2347023260 + 3486784401 z. -/
def route998 : Chain :=
  ⟨⟨416307900178, 618475290624⟩, 36, [], 36⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416307900178 618475290624 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 176667 (mod 262144): B = 416810430226 (mod 618475290624), clock 36, endpoint 2349856379 + 3486784401 z. -/
def route999 : Chain :=
  ⟨⟨416810430226, 618475290624⟩, 36, [], 36⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416810430226 618475290624 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 176713 (mod 262144): B = 416918957842 (mod 618475290624), clock 36, endpoint 21154214036 + 31381059609 z. -/
def route1000 : Chain :=
  ⟨⟨416918957842, 618475290624⟩, 36, [], 36⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416918957842 618475290624 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 176858 (mod 262144): B = 417261055762 (mod 618475290624), clock 36, endpoint 784132292 + 1162261467 z. -/
def route1001 : Chain :=
  ⟨⟨417261055762, 618475290624⟩, 36, [], 36⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417261055762 618475290624 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 177224 (mod 262144): B = 418124558098 (mod 618475290624), clock 36, endpoint 785755019 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨418124558098, 618475290624⟩, 36, [], 36⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418124558098 618475290624 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 177387 (mod 262144): B = 418509123346 (mod 618475290624), clock 36, endpoint 7078299353 + 10460353203 z. -/
def route1003 : Chain :=
  ⟨⟨418509123346, 618475290624⟩, 36, [], 36⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418509123346 618475290624 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 177499 (mod 262144): B = 418773364498 (mod 618475290624), clock 36, endpoint 2360922833 + 3486784401 z. -/
def route1004 : Chain :=
  ⟨⟨418773364498, 618475290624⟩, 36, [], 36⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418773364498 618475290624 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 177531 (mod 262144): B = 418848861970 (mod 618475290624), clock 36, endpoint 7084045397 + 10460353203 z. -/
def route1005 : Chain :=
  ⟨⟨418848861970, 618475290624⟩, 36, [], 36⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418848861970 618475290624 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 177610 (mod 262144): B = 419035246354 (mod 618475290624), clock 36, endpoint 2362399247 + 3486784401 z. -/
def route1006 : Chain :=
  ⟨⟨419035246354, 618475290624⟩, 36, [], 36⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419035246354 618475290624 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 177642 (mod 262144): B = 419110743826 (mod 618475290624), clock 36, endpoint 7088474639 + 10460353203 z. -/
def route1007 : Chain :=
  ⟨⟨419110743826, 618475290624⟩, 36, [], 36⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419110743826 618475290624 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 177788 (mod 262144): B = 419455201042 (mod 618475290624), clock 36, endpoint 2364766832 + 3486784401 z. -/
def route1008 : Chain :=
  ⟨⟨419455201042, 618475290624⟩, 36, [], 36⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419455201042 618475290624 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 177857 (mod 262144): B = 419617992466 (mod 618475290624), clock 36, endpoint 788561534 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨419617992466, 618475290624⟩, 36, [], 36⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419617992466 618475290624 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 177975 (mod 262144): B = 419896389394 (mod 618475290624), clock 36, endpoint 7101762365 + 10460353203 z. -/
def route1010 : Chain :=
  ⟨⟨419896389394, 618475290624⟩, 36, [], 36⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419896389394 618475290624 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 177976 (mod 262144): B = 419898748690 (mod 618475290624), clock 36, endpoint 7101802271 + 10460353203 z. -/
def route1011 : Chain :=
  ⟨⟨419898748690, 618475290624⟩, 36, [], 36⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419898748690 618475290624 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 178366 (mod 262144): B = 420818874130 (mod 618475290624), clock 36, endpoint 790818275 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨420818874130, 618475290624⟩, 36, [], 36⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420818874130 618475290624 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 178378 (mod 262144): B = 420847185682 (mod 618475290624), clock 36, endpoint 2372614436 + 3486784401 z. -/
def route1013 : Chain :=
  ⟨⟨420847185682, 618475290624⟩, 36, [], 36⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420847185682 618475290624 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 178466 (mod 262144): B = 421054803730 (mod 618475290624), clock 36, endpoint 7121354780 + 10460353203 z. -/
def route1014 : Chain :=
  ⟨⟨421054803730, 618475290624⟩, 36, [], 36⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421054803730 618475290624 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 178644 (mod 262144): B = 421474758418 (mod 618475290624), clock 36, endpoint 264016946 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨421474758418, 618475290624⟩, 36, [], 36⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421474758418 618475290624 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 178656 (mod 262144): B = 421503069970 (mod 618475290624), clock 36, endpoint 792104042 + 1162261467 z. -/
def route1016 : Chain :=
  ⟨⟨421503069970, 618475290624⟩, 36, [], 36⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421503069970 618475290624 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 178776 (mod 262144): B = 421786185490 (mod 618475290624), clock 36, endpoint 2377908245 + 3486784401 z. -/
def route1017 : Chain :=
  ⟨⟨421786185490, 618475290624⟩, 36, [], 36⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421786185490 618475290624 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 178826 (mod 262144): B = 421904150290 (mod 618475290624), clock 36, endpoint 7135719887 + 10460353203 z. -/
def route1018 : Chain :=
  ⟨⟨421904150290, 618475290624⟩, 36, [], 36⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421904150290 618475290624 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 178849 (mod 262144): B = 421958414098 (mod 618475290624), clock 36, endpoint 21409912973 + 31381059609 z. -/
def route1019 : Chain :=
  ⟨⟨421958414098, 618475290624⟩, 36, [], 36⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421958414098 618475290624 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 178894 (mod 262144): B = 422064582418 (mod 618475290624), clock 36, endpoint 793159256 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨422064582418, 618475290624⟩, 36, [], 36⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422064582418 618475290624 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 178902 (mod 262144): B = 422083456786 (mod 618475290624), clock 36, endpoint 793194725 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨422083456786, 618475290624⟩, 36, [], 36⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422083456786 618475290624 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 179131 (mod 262144): B = 422623735570 (mod 618475290624), clock 36, endpoint 7147890326 + 10460353203 z. -/
def route1022 : Chain :=
  ⟨⟨422623735570, 618475290624⟩, 36, [], 36⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422623735570 618475290624 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 179170 (mod 262144): B = 422715748114 (mod 618475290624), clock 36, endpoint 794382950 + 1162261467 z. -/
def route1023 : Chain :=
  ⟨⟨422715748114, 618475290624⟩, 36, [], 36⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422715748114 618475290624 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 179744 (mod 262144): B = 424069984018 (mod 618475290624), clock 36, endpoint 796927880 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨424069984018, 618475290624⟩, 36, [], 36⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424069984018 618475290624 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 179986 (mod 262144): B = 424640933650 (mod 618475290624), clock 36, endpoint 7182007460 + 10460353203 z. -/
def route1025 : Chain :=
  ⟨⟨424640933650, 618475290624⟩, 36, [], 36⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424640933650 618475290624 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 180169 (mod 262144): B = 425072684818 (mod 618475290624), clock 36, endpoint 798812192 + 1162261467 z. -/
def route1026 : Chain :=
  ⟨⟨425072684818, 618475290624⟩, 36, [], 36⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425072684818 618475290624 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 180244 (mod 262144): B = 425249632018 (mod 618475290624), clock 36, endpoint 88793858 + 129140163 z. -/
def route1027 : Chain :=
  ⟨⟨425249632018, 618475290624⟩, 36, [], 36⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425249632018 618475290624 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 180256 (mod 262144): B = 425277943570 (mod 618475290624), clock 36, endpoint 2397593765 + 3486784401 z. -/
def route1028 : Chain :=
  ⟨⟨425277943570, 618475290624⟩, 36, [], 36⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425277943570 618475290624 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 180428 (mod 262144): B = 425683742482 (mod 618475290624), clock 36, endpoint 266653505 + 387420489 z. -/
def route1029 : Chain :=
  ⟨⟨425683742482, 618475290624⟩, 36, [], 36⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425683742482 618475290624 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 180487 (mod 262144): B = 425822940946 (mod 618475290624), clock 36, endpoint 2400666302 + 3486784401 z. -/
def route1030 : Chain :=
  ⟨⟨425822940946, 618475290624⟩, 36, [], 36⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425822940946 618475290624 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 180567 (mod 262144): B = 426011684626 (mod 618475290624), clock 36, endpoint 800576795 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨426011684626, 618475290624⟩, 36, [], 36⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426011684626 618475290624 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 180616 (mod 262144): B = 426127290130 (mod 618475290624), clock 36, endpoint 800794046 + 1162261467 z. -/
def route1032 : Chain :=
  ⟨⟨426127290130, 618475290624⟩, 36, [], 36⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426127290130 618475290624 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 180623 (mod 262144): B = 426143805202 (mod 618475290624), clock 36, endpoint 266941694 + 387420489 z. -/
def route1033 : Chain :=
  ⟨⟨426143805202, 618475290624⟩, 36, [], 36⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426143805202 618475290624 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 181076 (mod 262144): B = 427212566290 (mod 618475290624), clock 36, endpoint 802833536 + 1162261467 z. -/
def route1034 : Chain :=
  ⟨⟨427212566290, 618475290624⟩, 36, [], 36⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427212566290 618475290624 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 181218 (mod 262144): B = 427547586322 (mod 618475290624), clock 36, endpoint 2410389353 + 3486784401 z. -/
def route1035 : Chain :=
  ⟨⟨427547586322, 618475290624⟩, 36, [], 36⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427547586322 618475290624 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 181390 (mod 262144): B = 427953385234 (mod 618475290624), clock 36, endpoint 804225710 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨427953385234, 618475290624⟩, 36, [], 36⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427953385234 618475290624 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 181430 (mod 262144): B = 428047757074 (mod 618475290624), clock 36, endpoint 2413209170 + 3486784401 z. -/
def route1037 : Chain :=
  ⟨⟨428047757074, 618475290624⟩, 36, [], 36⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428047757074 618475290624 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 181643 (mod 262144): B = 428550287122 (mod 618475290624), clock 36, endpoint 2416042289 + 3486784401 z. -/
def route1038 : Chain :=
  ⟨⟨428550287122, 618475290624⟩, 36, [], 36⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428550287122 618475290624 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 181841 (mod 262144): B = 429017427730 (mod 618475290624), clock 36, endpoint 7256027675 + 10460353203 z. -/
def route1039 : Chain :=
  ⟨⟨429017427730, 618475290624⟩, 36, [], 36⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429017427730 618475290624 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 182049 (mod 262144): B = 429508161298 (mod 618475290624), clock 36, endpoint 21792982547 + 31381059609 z. -/
def route1040 : Chain :=
  ⟨⟨429508161298, 618475290624⟩, 36, [], 36⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429508161298 618475290624 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 182217 (mod 262144): B = 429904523026 (mod 618475290624), clock 36, endpoint 2423677079 + 3486784401 z. -/
def route1041 : Chain :=
  ⟨⟨429904523026, 618475290624⟩, 36, [], 36⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429904523026 618475290624 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 183055 (mod 262144): B = 431881613074 (mod 618475290624), clock 36, endpoint 811607780 + 1162261467 z. -/
def route1042 : Chain :=
  ⟨⟨431881613074, 618475290624⟩, 36, [], 36⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431881613074 618475290624 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 183184 (mod 262144): B = 432185962258 (mod 618475290624), clock 36, endpoint 90242192 + 129140163 z. -/
def route1043 : Chain :=
  ⟨⟨432185962258, 618475290624⟩, 36, [], 36⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432185962258 618475290624 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 183254 (mod 262144): B = 432351112978 (mod 618475290624), clock 36, endpoint 2437470245 + 3486784401 z. -/
def route1044 : Chain :=
  ⟨⟨432351112978, 618475290624⟩, 36, [], 36⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432351112978 618475290624 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 183323 (mod 262144): B = 432513904402 (mod 618475290624), clock 36, endpoint 812796005 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨432513904402, 618475290624⟩, 36, [], 36⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432513904402 618475290624 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 183361 (mod 262144): B = 432603557650 (mod 618475290624), clock 36, endpoint 812964485 + 1162261467 z. -/
def route1046 : Chain :=
  ⟨⟨432603557650, 618475290624⟩, 36, [], 36⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432603557650 618475290624 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 183641 (mod 262144): B = 433264160530 (mod 618475290624), clock 36, endpoint 2442617741 + 3486784401 z. -/
def route1047 : Chain :=
  ⟨⟨433264160530, 618475290624⟩, 36, [], 36⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433264160530 618475290624 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 183798 (mod 262144): B = 433634570002 (mod 618475290624), clock 36, endpoint 2444706002 + 3486784401 z. -/
def route1048 : Chain :=
  ⟨⟨433634570002, 618475290624⟩, 36, [], 36⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433634570002 618475290624 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 183825 (mod 262144): B = 433698270994 (mod 618475290624), clock 36, endpoint 22005586163 + 31381059609 z. -/
def route1049 : Chain :=
  ⟨⟨433698270994, 618475290624⟩, 36, [], 36⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433698270994 618475290624 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 183870 (mod 262144): B = 433804439314 (mod 618475290624), clock 36, endpoint 815221226 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨433804439314, 618475290624⟩, 36, [], 36⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433804439314 618475290624 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 183878 (mod 262144): B = 433823313682 (mod 618475290624), clock 36, endpoint 815256695 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨433823313682, 618475290624⟩, 36, [], 36⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433823313682 618475290624 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 184316 (mod 262144): B = 434856685330 (mod 618475290624), clock 36, endpoint 2451595934 + 3486784401 z. -/
def route1052 : Chain :=
  ⟨⟨434856685330, 618475290624⟩, 36, [], 36⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434856685330 618475290624 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 184424 (mod 262144): B = 435111489298 (mod 618475290624), clock 36, endpoint 272559161 + 387420489 z. -/
def route1053 : Chain :=
  ⟨⟨435111489298, 618475290624⟩, 36, [], 36⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435111489298 618475290624 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 184426 (mod 262144): B = 435116207890 (mod 618475290624), clock 36, endpoint 22077531416 + 31381059609 z. -/
def route1054 : Chain :=
  ⟨⟨435116207890, 618475290624⟩, 36, [], 36⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435116207890 618475290624 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 184800 (mod 262144): B = 435998584594 (mod 618475290624), clock 36, endpoint 2458033634 + 3486784401 z. -/
def route1055 : Chain :=
  ⟨⟨435998584594, 618475290624⟩, 36, [], 36⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435998584594 618475290624 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 184862 (mod 262144): B = 436144860946 (mod 618475290624), clock 36, endpoint 2458858295 + 3486784401 z. -/
def route1056 : Chain :=
  ⟨⟨436144860946, 618475290624⟩, 36, [], 36⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436144860946 618475290624 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 185321 (mod 262144): B = 437227777810 (mod 618475290624), clock 36, endpoint 821654489 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨437227777810, 618475290624⟩, 36, [], 36⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437227777810 618475290624 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 185463 (mod 262144): B = 437562797842 (mod 618475290624), clock 36, endpoint 2466852212 + 3486784401 z. -/
def route1058 : Chain :=
  ⟨⟨437562797842, 618475290624⟩, 36, [], 36⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437562797842 618475290624 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 185543 (mod 262144): B = 437751541522 (mod 618475290624), clock 36, endpoint 822638765 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨437751541522, 618475290624⟩, 36, [], 36⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437751541522 618475290624 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 185742 (mod 262144): B = 438221041426 (mod 618475290624), clock 36, endpoint 2470563200 + 3486784401 z. -/
def route1060 : Chain :=
  ⟨⟨438221041426, 618475290624⟩, 36, [], 36⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438221041426 618475290624 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 185911 (mod 262144): B = 438619762450 (mod 618475290624), clock 36, endpoint 7418433215 + 10460353203 z. -/
def route1061 : Chain :=
  ⟨⟨438619762450, 618475290624⟩, 36, [], 36⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438619762450 618475290624 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 185913 (mod 262144): B = 438624481042 (mod 618475290624), clock 36, endpoint 274759742 + 387420489 z. -/
def route1062 : Chain :=
  ⟨⟨438624481042, 618475290624⟩, 36, [], 36⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438624481042 618475290624 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 186052 (mod 262144): B = 438952423186 (mod 618475290624), clock 36, endpoint 824895506 + 1162261467 z. -/
def route1063 : Chain :=
  ⟨⟨438952423186, 618475290624⟩, 36, [], 36⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438952423186 618475290624 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 186070 (mod 262144): B = 438994890514 (mod 618475290624), clock 36, endpoint 274991771 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨438994890514, 618475290624⟩, 36, [], 36⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438994890514 618475290624 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 186120 (mod 262144): B = 439112855314 (mod 618475290624), clock 36, endpoint 825196997 + 1162261467 z. -/
def route1065 : Chain :=
  ⟨⟨439112855314, 618475290624⟩, 36, [], 36⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439112855314 618475290624 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 186244 (mod 262144): B = 439405408018 (mod 618475290624), clock 36, endpoint 7431720941 + 10460353203 z. -/
def route1066 : Chain :=
  ⟨⟨439405408018, 618475290624⟩, 36, [], 36⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439405408018 618475290624 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 186339 (mod 262144): B = 439629541138 (mod 618475290624), clock 36, endpoint 826167971 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨439629541138, 618475290624⟩, 36, [], 36⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439629541138 618475290624 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 186366 (mod 262144): B = 439693242130 (mod 618475290624), clock 36, endpoint 826287680 + 1162261467 z. -/
def route1068 : Chain :=
  ⟨⟨439693242130, 618475290624⟩, 36, [], 36⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439693242130 618475290624 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 186410 (mod 262144): B = 439797051154 (mod 618475290624), clock 36, endpoint 7438344851 + 10460353203 z. -/
def route1069 : Chain :=
  ⟨⟨439797051154, 618475290624⟩, 36, [], 36⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439797051154 618475290624 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 186422 (mod 262144): B = 439825362706 (mod 618475290624), clock 36, endpoint 275511989 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨439825362706, 618475290624⟩, 36, [], 36⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439825362706 618475290624 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 186810 (mod 262144): B = 440740769554 (mod 618475290624), clock 36, endpoint 828256232 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨440740769554, 618475290624⟩, 36, [], 36⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440740769554 618475290624 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 187576 (mod 262144): B = 442547990290 (mod 618475290624), clock 36, endpoint 7484871845 + 10460353203 z. -/
def route1072 : Chain :=
  ⟨⟨442547990290, 618475290624⟩, 36, [], 36⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442547990290 618475290624 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 187721 (mod 262144): B = 442890088210 (mod 618475290624), clock 36, endpoint 2496885932 + 3486784401 z. -/
def route1073 : Chain :=
  ⟨⟨442890088210, 618475290624⟩, 36, [], 36⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442890088210 618475290624 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 187802 (mod 262144): B = 443081191186 (mod 618475290624), clock 36, endpoint 22481669819 + 31381059609 z. -/
def route1074 : Chain :=
  ⟨⟨443081191186, 618475290624⟩, 36, [], 36⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443081191186 618475290624 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 188160 (mod 262144): B = 443925819154 (mod 618475290624), clock 36, endpoint 92693522 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨443925819154, 618475290624⟩, 36, [], 36⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443925819154 618475290624 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 188347 (mod 262144): B = 444367007506 (mod 618475290624), clock 36, endpoint 7515637118 + 10460353203 z. -/
def route1076 : Chain :=
  ⟨⟨444367007506, 618475290624⟩, 36, [], 36⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444367007506 618475290624 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 188540 (mod 262144): B = 444822351634 (mod 618475290624), clock 36, endpoint 835926491 + 1162261467 z. -/
def route1077 : Chain :=
  ⟨⟨444822351634, 618475290624⟩, 36, [], 36⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444822351634 618475290624 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 188558 (mod 262144): B = 444864818962 (mod 618475290624), clock 36, endpoint 278668766 + 387420489 z. -/
def route1078 : Chain :=
  ⟨⟨444864818962, 618475290624⟩, 36, [], 36⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444864818962 618475290624 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 188854 (mod 262144): B = 445563170578 (mod 618475290624), clock 36, endpoint 837318665 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨445563170578, 618475290624⟩, 36, [], 36⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445563170578 618475290624 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 188858 (mod 262144): B = 445572607762 (mod 618475290624), clock 36, endpoint 2512009199 + 3486784401 z. -/
def route1080 : Chain :=
  ⟨⟨445572607762, 618475290624⟩, 36, [], 36⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445572607762 618475290624 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 188961 (mod 262144): B = 445815615250 (mod 618475290624), clock 36, endpoint 22620412829 + 31381059609 z. -/
def route1081 : Chain :=
  ⟨⟨445815615250, 618475290624⟩, 36, [], 36⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445815615250 618475290624 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 189024 (mod 262144): B = 445964250898 (mod 618475290624), clock 36, endpoint 279357464 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨445964250898, 618475290624⟩, 36, [], 36⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445964250898 618475290624 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 189329 (mod 262144): B = 446683836178 (mod 618475290624), clock 36, endpoint 2518273982 + 3486784401 z. -/
def route1083 : Chain :=
  ⟨⟨446683836178, 618475290624⟩, 36, [], 36⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446683836178 618475290624 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 189402 (mod 262144): B = 446856064786 (mod 618475290624), clock 36, endpoint 22673204606 + 31381059609 z. -/
def route1084 : Chain :=
  ⟨⟨446856064786, 618475290624⟩, 36, [], 36⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446856064786 618475290624 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 189495 (mod 262144): B = 447075479314 (mod 618475290624), clock 36, endpoint 2520481952 + 3486784401 z. -/
def route1085 : Chain :=
  ⟨⟨447075479314, 618475290624⟩, 36, [], 36⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447075479314 618475290624 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 189664 (mod 262144): B = 447474200338 (mod 618475290624), clock 36, endpoint 840909944 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨447474200338, 618475290624⟩, 36, [], 36⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447474200338 618475290624 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 189864 (mod 262144): B = 447946059538 (mod 618475290624), clock 36, endpoint 841796678 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨447946059538, 618475290624⟩, 36, [], 36⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447946059538 618475290624 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 189928 (mod 262144): B = 448097054482 (mod 618475290624), clock 36, endpoint 280693478 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨448097054482, 618475290624⟩, 36, [], 36⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448097054482 618475290624 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 190050 (mod 262144): B = 448384888594 (mod 618475290624), clock 36, endpoint 2527864022 + 3486784401 z. -/
def route1089 : Chain :=
  ⟨⟨448384888594, 618475290624⟩, 36, [], 36⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448384888594 618475290624 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 190161 (mod 262144): B = 448646770450 (mod 618475290624), clock 36, endpoint 2529340436 + 3486784401 z. -/
def route1090 : Chain :=
  ⟨⟨448646770450, 618475290624⟩, 36, [], 36⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448646770450 618475290624 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 190278 (mod 262144): B = 448922808082 (mod 618475290624), clock 36, endpoint 843632219 + 1162261467 z. -/
def route1091 : Chain :=
  ⟨⟨448922808082, 618475290624⟩, 36, [], 36⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448922808082 618475290624 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 190343 (mod 262144): B = 449076162322 (mod 618475290624), clock 36, endpoint 843920408 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨449076162322, 618475290624⟩, 36, [], 36⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449076162322 618475290624 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 190568 (mod 262144): B = 449607003922 (mod 618475290624), clock 36, endpoint 844917986 + 1162261467 z. -/
def route1093 : Chain :=
  ⟨⟨449607003922, 618475290624⟩, 36, [], 36⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449607003922 618475290624 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 190651 (mod 262144): B = 449802825490 (mod 618475290624), clock 36, endpoint 2535857939 + 3486784401 z. -/
def route1094 : Chain :=
  ⟨⟨449802825490, 618475290624⟩, 36, [], 36⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449802825490 618475290624 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 190718 (mod 262144): B = 449960898322 (mod 618475290624), clock 36, endpoint 2536749110 + 3486784401 z. -/
def route1095 : Chain :=
  ⟨⟨449960898322, 618475290624⟩, 36, [], 36⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449960898322 618475290624 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 190825 (mod 262144): B = 450213342994 (mod 618475290624), clock 36, endpoint 846057440 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨450213342994, 618475290624⟩, 36, [], 36⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450213342994 618475290624 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 191252 (mod 262144): B = 451220762386 (mod 618475290624), clock 36, endpoint 94216736 + 129140163 z. -/
def route1097 : Chain :=
  ⟨⟨451220762386, 618475290624⟩, 36, [], 36⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451220762386 618475290624 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 191386 (mod 262144): B = 451536908050 (mod 618475290624), clock 36, endpoint 7636902581 + 10460353203 z. -/
def route1098 : Chain :=
  ⟨⟨451536908050, 618475290624⟩, 36, [], 36⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451536908050 618475290624 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 191466 (mod 262144): B = 451725651730 (mod 618475290624), clock 36, endpoint 7640094827 + 10460353203 z. -/
def route1099 : Chain :=
  ⟨⟨451725651730, 618475290624⟩, 36, [], 36⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451725651730 618475290624 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 191512 (mod 262144): B = 451834179346 (mod 618475290624), clock 36, endpoint 283034459 + 387420489 z. -/
def route1100 : Chain :=
  ⟨⟨451834179346, 618475290624⟩, 36, [], 36⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451834179346 618475290624 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 191610 (mod 262144): B = 452065390354 (mod 618475290624), clock 36, endpoint 849537875 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨452065390354, 618475290624⟩, 36, [], 36⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452065390354 618475290624 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 191761 (mod 262144): B = 452421644050 (mod 618475290624), clock 36, endpoint 2550622079 + 3486784401 z. -/
def route1102 : Chain :=
  ⟨⟨452421644050, 618475290624⟩, 36, [], 36⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452421644050 618475290624 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 191832 (mod 262144): B = 452589154066 (mod 618475290624), clock 36, endpoint 850522151 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨452589154066, 618475290624⟩, 36, [], 36⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452589154066 618475290624 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 192057 (mod 262144): B = 453119995666 (mod 618475290624), clock 36, endpoint 851519729 + 1162261467 z. -/
def route1104 : Chain :=
  ⟨⟨453119995666, 618475290624⟩, 36, [], 36⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453119995666 618475290624 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 192264 (mod 262144): B = 453608369938 (mod 618475290624), clock 36, endpoint 2557312499 + 3486784401 z. -/
def route1105 : Chain :=
  ⟨⟨453608369938, 618475290624⟩, 36, [], 36⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453608369938 618475290624 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 192778 (mod 262144): B = 454821048082 (mod 618475290624), clock 36, endpoint 23077343009 + 31381059609 z. -/
def route1106 : Chain :=
  ⟨⟨454821048082, 618475290624⟩, 36, [], 36⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454821048082 618475290624 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 193194 (mod 262144): B = 455802515218 (mod 618475290624), clock 36, endpoint 23127142052 + 31381059609 z. -/
def route1107 : Chain :=
  ⟨⟨455802515218, 618475290624⟩, 36, [], 36⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455802515218 618475290624 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 193260 (mod 262144): B = 455958228754 (mod 618475290624), clock 36, endpoint 2570560319 + 3486784401 z. -/
def route1108 : Chain :=
  ⟨⟨455958228754, 618475290624⟩, 36, [], 36⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455958228754 618475290624 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 193534 (mod 262144): B = 456604675858 (mod 618475290624), clock 36, endpoint 286022756 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨456604675858, 618475290624⟩, 36, [], 36⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456604675858 618475290624 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 193574 (mod 262144): B = 456699047698 (mod 618475290624), clock 36, endpoint 2574736841 + 3486784401 z. -/
def route1110 : Chain :=
  ⟨⟨456699047698, 618475290624⟩, 36, [], 36⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456699047698 618475290624 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 193658 (mod 262144): B = 456897228562 (mod 618475290624), clock 36, endpoint 2575854128 + 3486784401 z. -/
def route1111 : Chain :=
  ⟨⟨456897228562, 618475290624⟩, 36, [], 36⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456897228562 618475290624 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 193754 (mod 262144): B = 457123720978 (mod 618475290624), clock 36, endpoint 7731393077 + 10460353203 z. -/
def route1112 : Chain :=
  ⟨⟨457123720978, 618475290624⟩, 36, [], 36⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457123720978 618475290624 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 194267 (mod 262144): B = 458334039826 (mod 618475290624), clock 36, endpoint 23255590070 + 31381059609 z. -/
def route1113 : Chain :=
  ⟨⟨458334039826, 618475290624⟩, 36, [], 36⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458334039826 618475290624 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 194412 (mod 262144): B = 458676137746 (mod 618475290624), clock 36, endpoint 7757649308 + 10460353203 z. -/
def route1114 : Chain :=
  ⟨⟨458676137746, 618475290624⟩, 36, [], 36⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458676137746 618475290624 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 194638 (mod 262144): B = 459209338642 (mod 618475290624), clock 36, endpoint 23300002208 + 31381059609 z. -/
def route1115 : Chain :=
  ⟨⟨459209338642, 618475290624⟩, 36, [], 36⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459209338642 618475290624 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 195054 (mod 262144): B = 460190805778 (mod 618475290624), clock 36, endpoint 864807455 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨460190805778, 618475290624⟩, 36, [], 36⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460190805778 618475290624 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 195254 (mod 262144): B = 460662664978 (mod 618475290624), clock 36, endpoint 865694189 + 1162261467 z. -/
def route1117 : Chain :=
  ⟨⟨460662664978, 618475290624⟩, 36, [], 36⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460662664978 618475290624 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 195356 (mod 262144): B = 460903313170 (mod 618475290624), clock 36, endpoint 288715475 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨460903313170, 618475290624⟩, 36, [], 36⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460903313170 618475290624 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 195626 (mod 262144): B = 461540323090 (mod 618475290624), clock 36, endpoint 7806091643 + 10460353203 z. -/
def route1119 : Chain :=
  ⟨⟨461540323090, 618475290624⟩, 36, [], 36⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461540323090 618475290624 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 195738 (mod 262144): B = 461804564242 (mod 618475290624), clock 36, endpoint 2603520263 + 3486784401 z. -/
def route1120 : Chain :=
  ⟨⟨461804564242, 618475290624⟩, 36, [], 36⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461804564242 618475290624 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 195867 (mod 262144): B = 462108913426 (mod 618475290624), clock 36, endpoint 23447124857 + 31381059609 z. -/
def route1121 : Chain :=
  ⟨⟨462108913426, 618475290624⟩, 36, [], 36⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462108913426 618475290624 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 196310 (mod 262144): B = 463154081554 (mod 618475290624), clock 36, endpoint 870376151 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨463154081554, 618475290624⟩, 36, [], 36⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463154081554 618475290624 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 196374 (mod 262144): B = 463305076498 (mod 618475290624), clock 36, endpoint 290219969 + 387420489 z. -/
def route1123 : Chain :=
  ⟨⟨463305076498, 618475290624⟩, 36, [], 36⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463305076498 618475290624 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 196395 (mod 262144): B = 463354621714 (mod 618475290624), clock 36, endpoint 2612259038 + 3486784401 z. -/
def route1124 : Chain :=
  ⟨⟨463354621714, 618475290624⟩, 36, [], 36⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463354621714 618475290624 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 196472 (mod 262144): B = 463536287506 (mod 618475290624), clock 36, endpoint 2613283217 + 3486784401 z. -/
def route1125 : Chain :=
  ⟨⟨463536287506, 618475290624⟩, 36, [], 36⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463536287506 618475290624 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 196488 (mod 262144): B = 463574036242 (mod 618475290624), clock 36, endpoint 290388449 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨463574036242, 618475290624⟩, 36, [], 36⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463574036242 618475290624 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 196598 (mod 262144): B = 463833558802 (mod 618475290624), clock 36, endpoint 23534632316 + 31381059609 z. -/
def route1127 : Chain :=
  ⟨⟨463833558802, 618475290624⟩, 36, [], 36⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463833558802 618475290624 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 196919 (mod 262144): B = 464590892818 (mod 618475290624), clock 36, endpoint 873076259 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨464590892818, 618475290624⟩, 36, [], 36⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464590892818 618475290624 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 197016 (mod 262144): B = 464819744530 (mod 618475290624), clock 36, endpoint 291168776 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨464819744530, 618475290624⟩, 36, [], 36⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464819744530 618475290624 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 197128 (mod 262144): B = 465083985682 (mod 618475290624), clock 36, endpoint 874002899 + 1162261467 z. -/
def route1130 : Chain :=
  ⟨⟨465083985682, 618475290624⟩, 36, [], 36⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465083985682 618475290624 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 197851 (mod 262144): B = 466789756690 (mod 618475290624), clock 36, endpoint 7894875998 + 10460353203 z. -/
def route1131 : Chain :=
  ⟨⟨466789756690, 618475290624⟩, 36, [], 36⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466789756690 618475290624 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 198226 (mod 262144): B = 467674492690 (mod 618475290624), clock 36, endpoint 2636613218 + 3486784401 z. -/
def route1132 : Chain :=
  ⟨⟨467674492690, 618475290624⟩, 36, [], 36⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467674492690 618475290624 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 198267 (mod 262144): B = 467771223826 (mod 618475290624), clock 36, endpoint 71203281113 + 94143178827 z. -/
def route1133 : Chain :=
  ⟨⟨467771223826, 618475290624⟩, 36, [], 36⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467771223826 618475290624 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 198282 (mod 262144): B = 467806613266 (mod 618475290624), clock 36, endpoint 2637358076 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨467806613266, 618475290624⟩, 36, [], 36⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467806613266 618475290624 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 198451 (mod 262144): B = 468205334290 (mod 618475290624), clock 36, endpoint 2639605949 + 3486784401 z. -/
def route1135 : Chain :=
  ⟨⟨468205334290, 618475290624⟩, 36, [], 36⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468205334290 618475290624 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 198798 (mod 262144): B = 469024010002 (mod 618475290624), clock 36, endpoint 881407136 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨469024010002, 618475290624⟩, 36, [], 36⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469024010002 618475290624 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 198963 (mod 262144): B = 469413293842 (mod 618475290624), clock 36, endpoint 882138692 + 1162261467 z. -/
def route1137 : Chain :=
  ⟨⟨469413293842, 618475290624⟩, 36, [], 36⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469413293842 618475290624 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 199114 (mod 262144): B = 469769547538 (mod 618475290624), clock 36, endpoint 2648424530 + 3486784401 z. -/
def route1138 : Chain :=
  ⟨⟨469769547538, 618475290624⟩, 36, [], 36⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469769547538 618475290624 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 199388 (mod 262144): B = 470415994642 (mod 618475290624), clock 36, endpoint 7956207038 + 10460353203 z. -/
def route1139 : Chain :=
  ⟨⟨470415994642, 618475290624⟩, 36, [], 36⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470415994642 618475290624 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 199553 (mod 262144): B = 470805278482 (mod 618475290624), clock 36, endpoint 7962791042 + 10460353203 z. -/
def route1140 : Chain :=
  ⟨⟨470805278482, 618475290624⟩, 36, [], 36⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470805278482 618475290624 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 199962 (mod 262144): B = 471770230546 (mod 618475290624), clock 36, endpoint 886567934 + 1162261467 z. -/
def route1141 : Chain :=
  ⟨⟨471770230546, 618475290624⟩, 36, [], 36⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471770230546 618475290624 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 199969 (mod 262144): B = 471786745618 (mod 618475290624), clock 36, endpoint 7979390723 + 10460353203 z. -/
def route1142 : Chain :=
  ⟨⟨471786745618, 618475290624⟩, 36, [], 36⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471786745618 618475290624 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 200219 (mod 262144): B = 472376569618 (mod 618475290624), clock 36, endpoint 7989366494 + 10460353203 z. -/
def route1143 : Chain :=
  ⟨⟨472376569618, 618475290624⟩, 36, [], 36⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472376569618 618475290624 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 200602 (mod 262144): B = 473280179986 (mod 618475290624), clock 36, endpoint 8004649373 + 10460353203 z. -/
def route1144 : Chain :=
  ⟨⟨473280179986, 618475290624⟩, 36, [], 36⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473280179986 618475290624 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 200670 (mod 262144): B = 473440612114 (mod 618475290624), clock 36, endpoint 2669120930 + 3486784401 z. -/
def route1145 : Chain :=
  ⟨⟨473440612114, 618475290624⟩, 36, [], 36⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473440612114 618475290624 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 200777 (mod 262144): B = 473693056786 (mod 618475290624), clock 36, endpoint 890181380 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨473693056786, 618475290624⟩, 36, [], 36⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473693056786 618475290624 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 200804 (mod 262144): B = 473756757778 (mod 618475290624), clock 36, endpoint 890301089 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨473756757778, 618475290624⟩, 36, [], 36⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473756757778 618475290624 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 200979 (mod 262144): B = 474169634578 (mod 618475290624), clock 36, endpoint 297025661 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨474169634578, 618475290624⟩, 36, [], 36⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474169634578 618475290624 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 201190 (mod 262144): B = 474667446034 (mod 618475290624), clock 36, endpoint 8028112385 + 10460353203 z. -/
def route1149 : Chain :=
  ⟨⟨474667446034, 618475290624⟩, 36, [], 36⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474667446034 618475290624 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 201198 (mod 262144): B = 474686320402 (mod 618475290624), clock 36, endpoint 2676143873 + 3486784401 z. -/
def route1150 : Chain :=
  ⟨⟨474686320402, 618475290624⟩, 36, [], 36⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474686320402 618475290624 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 201574 (mod 262144): B = 475573415698 (mod 618475290624), clock 36, endpoint 24130305506 + 31381059609 z. -/
def route1151 : Chain :=
  ⟨⟨475573415698, 618475290624⟩, 36, [], 36⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475573415698 618475290624 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 201713 (mod 262144): B = 475901357842 (mod 618475290624), clock 36, endpoint 2682993899 + 3486784401 z. -/
def route1152 : Chain :=
  ⟨⟨475901357842, 618475290624⟩, 36, [], 36⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475901357842 618475290624 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 201769 (mod 262144): B = 476033478418 (mod 618475290624), clock 36, endpoint 2683738757 + 3486784401 z. -/
def route1153 : Chain :=
  ⟨⟨476033478418, 618475290624⟩, 36, [], 36⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476033478418 618475290624 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 201979 (mod 262144): B = 476528930578 (mod 618475290624), clock 36, endpoint 8059595915 + 10460353203 z. -/
def route1154 : Chain :=
  ⟨⟨476528930578, 618475290624⟩, 36, [], 36⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476528930578 618475290624 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 202203 (mod 262144): B = 477057412882 (mod 618475290624), clock 36, endpoint 2689511402 + 3486784401 z. -/
def route1155 : Chain :=
  ⟨⟨477057412882, 618475290624⟩, 36, [], 36⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477057412882 618475290624 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 202311 (mod 262144): B = 477312216850 (mod 618475290624), clock 36, endpoint 298994213 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨477312216850, 618475290624⟩, 36, [], 36⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477312216850 618475290624 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 202346 (mod 262144): B = 477394792210 (mod 618475290624), clock 36, endpoint 8074240346 + 10460353203 z. -/
def route1157 : Chain :=
  ⟨⟨477394792210, 618475290624⟩, 36, [], 36⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477394792210 618475290624 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 202554 (mod 262144): B = 477885525778 (mod 618475290624), clock 36, endpoint 218228585042 + 282429536481 z. -/
def route1158 : Chain :=
  ⟨⟨477885525778, 618475290624⟩, 36, [], 36⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477885525778 618475290624 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 202679 (mod 262144): B = 478180437778 (mod 618475290624), clock 36, endpoint 8087528072 + 10460353203 z. -/
def route1159 : Chain :=
  ⟨⟨478180437778, 618475290624⟩, 36, [], 36⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478180437778 618475290624 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 203273 (mod 262144): B = 479581859602 (mod 618475290624), clock 36, endpoint 901247834 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨479581859602, 618475290624⟩, 36, [], 36⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479581859602 618475290624 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 203415 (mod 262144): B = 479916879634 (mod 618475290624), clock 36, endpoint 2705632247 + 3486784401 z. -/
def route1161 : Chain :=
  ⟨⟨479916879634, 618475290624⟩, 36, [], 36⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479916879634 618475290624 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 203610 (mod 262144): B = 480376942354 (mod 618475290624), clock 36, endpoint 2708225948 + 3486784401 z. -/
def route1162 : Chain :=
  ⟨⟨480376942354, 618475290624⟩, 36, [], 36⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480376942354 618475290624 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 203774 (mod 262144): B = 480763866898 (mod 618475290624), clock 36, endpoint 903469106 + 1162261467 z. -/
def route1163 : Chain :=
  ⟨⟨480763866898, 618475290624⟩, 36, [], 36⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480763866898 618475290624 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 203838 (mod 262144): B = 480914861842 (mod 618475290624), clock 36, endpoint 301250954 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨480914861842, 618475290624⟩, 36, [], 36⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480914861842 618475290624 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 204052 (mod 262144): B = 481419751186 (mod 618475290624), clock 36, endpoint 301567223 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨481419751186, 618475290624⟩, 36, [], 36⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481419751186 618475290624 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 204122 (mod 262144): B = 481584901906 (mod 618475290624), clock 36, endpoint 8145108218 + 10460353203 z. -/
def route1166 : Chain :=
  ⟨⟨481584901906, 618475290624⟩, 36, [], 36⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481584901906 618475290624 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 204504 (mod 262144): B = 482486152978 (mod 618475290624), clock 36, endpoint 302235230 + 387420489 z. -/
def route1167 : Chain :=
  ⟨⟨482486152978, 618475290624⟩, 36, [], 36⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482486152978 618475290624 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 204672 (mod 262144): B = 482882514706 (mod 618475290624), clock 36, endpoint 100827839 + 129140163 z. -/
def route1168 : Chain :=
  ⟨⟨482882514706, 618475290624⟩, 36, [], 36⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 482882514706 618475290624 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 204911 (mod 262144): B = 483446386450 (mod 618475290624), clock 36, endpoint 908510195 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨483446386450, 618475290624⟩, 36, [], 36⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483446386450 618475290624 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 205006 (mod 262144): B = 483670519570 (mod 618475290624), clock 36, endpoint 908931395 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨483670519570, 618475290624⟩, 36, [], 36⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483670519570 618475290624 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 205420 (mod 262144): B = 484647268114 (mod 618475290624), clock 36, endpoint 910766936 + 1162261467 z. -/
def route1171 : Chain :=
  ⟨⟨484647268114, 618475290624⟩, 36, [], 36⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484647268114 618475290624 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 205646 (mod 262144): B = 485180469010 (mod 618475290624), clock 36, endpoint 2735306840 + 3486784401 z. -/
def route1172 : Chain :=
  ⟨⟨485180469010, 618475290624⟩, 36, [], 36⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485180469010 618475290624 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 205753 (mod 262144): B = 485432913682 (mod 618475290624), clock 36, endpoint 912243350 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨485432913682, 618475290624⟩, 36, [], 36⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485432913682 618475290624 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 205761 (mod 262144): B = 485451788050 (mod 618475290624), clock 36, endpoint 912278819 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨485451788050, 618475290624⟩, 36, [], 36⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485451788050 618475290624 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 206094 (mod 262144): B = 486237433618 (mod 618475290624), clock 36, endpoint 913755233 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨486237433618, 618475290624⟩, 36, [], 36⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486237433618 618475290624 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 206246 (mod 262144): B = 486596046610 (mod 618475290624), clock 36, endpoint 8229862361 + 10460353203 z. -/
def route1176 : Chain :=
  ⟨⟨486596046610, 618475290624⟩, 36, [], 36⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486596046610 618475290624 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 206305 (mod 262144): B = 486735245074 (mod 618475290624), clock 36, endpoint 8232216644 + 10460353203 z. -/
def route1177 : Chain :=
  ⟨⟨486735245074, 618475290624⟩, 36, [], 36⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486735245074 618475290624 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 206374 (mod 262144): B = 486898036498 (mod 618475290624), clock 36, endpoint 24704909867 + 31381059609 z. -/
def route1178 : Chain :=
  ⟨⟨486898036498, 618475290624⟩, 36, [], 36⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486898036498 618475290624 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 206424 (mod 262144): B = 487016001298 (mod 618475290624), clock 36, endpoint 2745655037 + 3486784401 z. -/
def route1179 : Chain :=
  ⟨⟨487016001298, 618475290624⟩, 36, [], 36⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487016001298 618475290624 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 206427 (mod 262144): B = 487023079186 (mod 618475290624), clock 36, endpoint 915231647 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨487023079186, 618475290624⟩, 36, [], 36⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487023079186 618475290624 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 206440 (mod 262144): B = 487053750034 (mod 618475290624), clock 36, endpoint 305096429 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨487053750034, 618475290624⟩, 36, [], 36⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487053750034 618475290624 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 206464 (mod 262144): B = 487110373138 (mod 618475290624), clock 36, endpoint 305131898 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨487110373138, 618475290624⟩, 36, [], 36⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487110373138 618475290624 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 206483 (mod 262144): B = 487155199762 (mod 618475290624), clock 36, endpoint 305159978 + 387420489 z. -/
def route1183 : Chain :=
  ⟨⟨487155199762, 618475290624⟩, 36, [], 36⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487155199762 618475290624 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 206936 (mod 262144): B = 488223960850 (mod 618475290624), clock 36, endpoint 917488388 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨488223960850, 618475290624⟩, 36, [], 36⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488223960850 618475290624 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 207067 (mod 262144): B = 488533028626 (mod 618475290624), clock 36, endpoint 8262622790 + 10460353203 z. -/
def route1185 : Chain :=
  ⟨⟨488533028626, 618475290624⟩, 36, [], 36⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488533028626 618475290624 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 207105 (mod 262144): B = 488622681874 (mod 618475290624), clock 36, endpoint 2754713036 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨488622681874, 618475290624⟩, 36, [], 36⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488622681874 618475290624 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 207179 (mod 262144): B = 488797269778 (mod 618475290624), clock 36, endpoint 2755697312 + 3486784401 z. -/
def route1187 : Chain :=
  ⟨⟨488797269778, 618475290624⟩, 36, [], 36⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488797269778 618475290624 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 207322 (mod 262144): B = 489134649106 (mod 618475290624), clock 36, endpoint 8272798076 + 10460353203 z. -/
def route1188 : Chain :=
  ⟨⟨489134649106, 618475290624⟩, 36, [], 36⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489134649106 618475290624 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 207350 (mod 262144): B = 489200709394 (mod 618475290624), clock 36, endpoint 8273915363 + 10460353203 z. -/
def route1189 : Chain :=
  ⟨⟨489200709394, 618475290624⟩, 36, [], 36⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489200709394 618475290624 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 207586 (mod 262144): B = 489757503250 (mod 618475290624), clock 36, endpoint 2761110830 + 3486784401 z. -/
def route1190 : Chain :=
  ⟨⟨489757503250, 618475290624⟩, 36, [], 36⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489757503250 618475290624 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 207623 (mod 262144): B = 489844797202 (mod 618475290624), clock 36, endpoint 2761602968 + 3486784401 z. -/
def route1191 : Chain :=
  ⟨⟨489844797202, 618475290624⟩, 36, [], 36⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489844797202 618475290624 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 208312 (mod 262144): B = 491470352146 (mod 618475290624), clock 36, endpoint 8312302127 + 10460353203 z. -/
def route1192 : Chain :=
  ⟨⟨491470352146, 618475290624⟩, 36, [], 36⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491470352146 618475290624 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 208391 (mod 262144): B = 491656736530 (mod 618475290624), clock 36, endpoint 2771818157 + 3486784401 z. -/
def route1193 : Chain :=
  ⟨⟨491656736530, 618475290624⟩, 36, [], 36⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491656736530 618475290624 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 208398 (mod 262144): B = 491673251602 (mod 618475290624), clock 36, endpoint 923970422 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨491673251602, 618475290624⟩, 36, [], 36⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491673251602 618475290624 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 208502 (mod 262144): B = 491918618386 (mod 618475290624), clock 36, endpoint 2773294571 + 3486784401 z. -/
def route1195 : Chain :=
  ⟨⟨491918618386, 618475290624⟩, 36, [], 36⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491918618386 618475290624 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 208585 (mod 262144): B = 492114439954 (mod 618475290624), clock 36, endpoint 2774398556 + 3486784401 z. -/
def route1196 : Chain :=
  ⟨⟨492114439954, 618475290624⟩, 36, [], 36⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492114439954 618475290624 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 209126 (mod 262144): B = 493390819090 (mod 618475290624), clock 36, endpoint 8344783235 + 10460353203 z. -/
def route1197 : Chain :=
  ⟨⟨493390819090, 618475290624⟩, 36, [], 36⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493390819090 618475290624 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 209177 (mod 262144): B = 493511143186 (mod 618475290624), clock 36, endpoint 2782272764 + 3486784401 z. -/
def route1198 : Chain :=
  ⟨⟨493511143186, 618475290624⟩, 36, [], 36⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493511143186 618475290624 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 209480 (mod 262144): B = 494226009874 (mod 618475290624), clock 36, endpoint 309589220 + 387420489 z. -/
def route1199 : Chain :=
  ⟨⟨494226009874, 618475290624⟩, 36, [], 36⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494226009874 618475290624 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 209738 (mod 262144): B = 494834708242 (mod 618475290624), clock 36, endpoint 929911547 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨494834708242, 618475290624⟩, 36, [], 36⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494834708242 618475290624 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 209775 (mod 262144): B = 494922002194 (mod 618475290624), clock 36, endpoint 310025198 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨494922002194, 618475290624⟩, 36, [], 36⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494922002194 618475290624 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 209810 (mod 262144): B = 495004577554 (mod 618475290624), clock 36, endpoint 8372076941 + 10460353203 z. -/
def route1202 : Chain :=
  ⟨⟨495004577554, 618475290624⟩, 36, [], 36⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495004577554 618475290624 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 209889 (mod 262144): B = 495190961938 (mod 618475290624), clock 36, endpoint 2791743095 + 3486784401 z. -/
def route1203 : Chain :=
  ⟨⟨495190961938, 618475290624⟩, 36, [], 36⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495190961938 618475290624 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 209914 (mod 262144): B = 495249944338 (mod 618475290624), clock 36, endpoint 930691874 + 1162261467 z. -/
def route1204 : Chain :=
  ⟨⟨495249944338, 618475290624⟩, 36, [], 36⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495249944338 618475290624 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 210075 (mod 262144): B = 495629790994 (mod 618475290624), clock 36, endpoint 2794217087 + 3486784401 z. -/
def route1205 : Chain :=
  ⟨⟨495629790994, 618475290624⟩, 36, [], 36⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495629790994 618475290624 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 210284 (mod 262144): B = 496122883858 (mod 618475290624), clock 36, endpoint 310777445 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨496122883858, 618475290624⟩, 36, [], 36⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496122883858 618475290624 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 210396 (mod 262144): B = 496387125010 (mod 618475290624), clock 36, endpoint 932828906 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨496387125010, 618475290624⟩, 36, [], 36⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496387125010 618475290624 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 210441 (mod 262144): B = 496493293330 (mod 618475290624), clock 36, endpoint 311009474 + 387420489 z. -/
def route1208 : Chain :=
  ⟨⟨496493293330, 618475290624⟩, 36, [], 36⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496493293330 618475290624 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 210481 (mod 262144): B = 496587665170 (mod 618475290624), clock 36, endpoint 2799617303 + 3486784401 z. -/
def route1209 : Chain :=
  ⟨⟨496587665170, 618475290624⟩, 36, [], 36⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496587665170 618475290624 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 210587 (mod 262144): B = 496837750546 (mod 618475290624), clock 36, endpoint 8403081635 + 10460353203 z. -/
def route1210 : Chain :=
  ⟨⟨496837750546, 618475290624⟩, 36, [], 36⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496837750546 618475290624 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 210774 (mod 262144): B = 497278938898 (mod 618475290624), clock 36, endpoint 311501612 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨497278938898, 618475290624⟩, 36, [], 36⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497278938898 618475290624 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 210964 (mod 262144): B = 497727205138 (mod 618475290624), clock 36, endpoint 311782412 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨497727205138, 618475290624⟩, 36, [], 36⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497727205138 618475290624 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 210988 (mod 262144): B = 497783828242 (mod 618475290624), clock 36, endpoint 311817881 + 387420489 z. -/
def route1213 : Chain :=
  ⟨⟨497783828242, 618475290624⟩, 36, [], 36⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497783828242 618475290624 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 211150 (mod 262144): B = 498166034194 (mod 618475290624), clock 36, endpoint 2808515693 + 3486784401 z. -/
def route1214 : Chain :=
  ⟨⟨498166034194, 618475290624⟩, 36, [], 36⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498166034194 618475290624 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 211944 (mod 262144): B = 500039315218 (mod 618475290624), clock 36, endpoint 313230746 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨500039315218, 618475290624⟩, 36, [], 36⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500039315218 618475290624 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 212263 (mod 262144): B = 500791930642 (mod 618475290624), clock 36, endpoint 313702193 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨500791930642, 618475290624⟩, 36, [], 36⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500791930642 618475290624 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 212322 (mod 262144): B = 500931129106 (mod 618475290624), clock 36, endpoint 2824104494 + 3486784401 z. -/
def route1217 : Chain :=
  ⟨⟨500931129106, 618475290624⟩, 36, [], 36⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500931129106 618475290624 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 212396 (mod 262144): B = 501105717010 (mod 618475290624), clock 36, endpoint 313898753 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨501105717010, 618475290624⟩, 36, [], 36⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501105717010 618475290624 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 212710 (mod 262144): B = 501846535954 (mod 618475290624), clock 36, endpoint 2829265292 + 3486784401 z. -/
def route1219 : Chain :=
  ⟨⟨501846535954, 618475290624⟩, 36, [], 36⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501846535954 618475290624 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 213225 (mod 262144): B = 503061573394 (mod 618475290624), clock 36, endpoint 945371774 + 1162261467 z. -/
def route1220 : Chain :=
  ⟨⟨503061573394, 618475290624⟩, 36, [], 36⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503061573394 618475290624 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 213244 (mod 262144): B = 503106400018 (mod 618475290624), clock 36, endpoint 945456014 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨503106400018, 618475290624⟩, 36, [], 36⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503106400018 618475290624 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 213562 (mod 262144): B = 503856656146 (mod 618475290624), clock 36, endpoint 2840597768 + 3486784401 z. -/
def route1222 : Chain :=
  ⟨⟨503856656146, 618475290624⟩, 36, [], 36⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503856656146 618475290624 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 213787 (mod 262144): B = 504387497746 (mod 618475290624), clock 36, endpoint 8530771493 + 10460353203 z. -/
def route1223 : Chain :=
  ⟨⟨504387497746, 618475290624⟩, 36, [], 36⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504387497746 618475290624 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 213815 (mod 262144): B = 504453558034 (mod 618475290624), clock 36, endpoint 8531888780 + 10460353203 z. -/
def route1224 : Chain :=
  ⟨⟨504453558034, 618475290624⟩, 36, [], 36⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504453558034 618475290624 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 214148 (mod 262144): B = 505239203602 (mod 618475290624), clock 36, endpoint 8545176506 + 10460353203 z. -/
def route1225 : Chain :=
  ⟨⟨505239203602, 618475290624⟩, 36, [], 36⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505239203602 618475290624 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 214310 (mod 262144): B = 505621409554 (mod 618475290624), clock 36, endpoint 2850546935 + 3486784401 z. -/
def route1226 : Chain :=
  ⟨⟨505621409554, 618475290624⟩, 36, [], 36⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505621409554 618475290624 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 214316 (mod 262144): B = 505635565330 (mod 618475290624), clock 36, endpoint 8551880228 + 10460353203 z. -/
def route1227 : Chain :=
  ⟨⟨505635565330, 618475290624⟩, 36, [], 36⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505635565330 618475290624 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 214548 (mod 262144): B = 506182922002 (mod 618475290624), clock 36, endpoint 105693059 + 129140163 z. -/
def route1228 : Chain :=
  ⟨⟨506182922002, 618475290624⟩, 36, [], 36⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506182922002 618475290624 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 214810 (mod 262144): B = 506801057554 (mod 618475290624), clock 36, endpoint 2857197449 + 3486784401 z. -/
def route1229 : Chain :=
  ⟨⟨506801057554, 618475290624⟩, 36, [], 36⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506801057554 618475290624 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 214863 (mod 262144): B = 506926100242 (mod 618475290624), clock 36, endpoint 952634135 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨506926100242, 618475290624⟩, 36, [], 36⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506926100242 618475290624 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 215260 (mod 262144): B = 507862740754 (mod 618475290624), clock 36, endpoint 318131435 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨507862740754, 618475290624⟩, 36, [], 36⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507862740754 618475290624 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 215642 (mod 262144): B = 508763991826 (mod 618475290624), clock 36, endpoint 2868263903 + 3486784401 z. -/
def route1232 : Chain :=
  ⟨⟨508763991826, 618475290624⟩, 36, [], 36⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508763991826 618475290624 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 215753 (mod 262144): B = 509025873682 (mod 618475290624), clock 36, endpoint 2869740317 + 3486784401 z. -/
def route1233 : Chain :=
  ⟨⟨509025873682, 618475290624⟩, 36, [], 36⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509025873682 618475290624 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 215862 (mod 262144): B = 509283036946 (mod 618475290624), clock 36, endpoint 957063377 + 1162261467 z. -/
def route1234 : Chain :=
  ⟨⟨509283036946, 618475290624⟩, 36, [], 36⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509283036946 618475290624 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 215919 (mod 262144): B = 509417516818 (mod 618475290624), clock 36, endpoint 957316097 + 1162261467 z. -/
def route1235 : Chain :=
  ⟨⟨509417516818, 618475290624⟩, 36, [], 36⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509417516818 618475290624 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 215964 (mod 262144): B = 509523685138 (mod 618475290624), clock 36, endpoint 319171871 + 387420489 z. -/
def route1236 : Chain :=
  ⟨⟨509523685138, 618475290624⟩, 36, [], 36⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509523685138 618475290624 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 216203 (mod 262144): B = 510087556882 (mod 618475290624), clock 36, endpoint 958575260 + 1162261467 z. -/
def route1237 : Chain :=
  ⟨⟨510087556882, 618475290624⟩, 36, [], 36⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510087556882 618475290624 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 216214 (mod 262144): B = 510113509138 (mod 618475290624), clock 36, endpoint 958624031 + 1162261467 z. -/
def route1238 : Chain :=
  ⟨⟨510113509138, 618475290624⟩, 36, [], 36⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510113509138 618475290624 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 216295 (mod 262144): B = 510304612114 (mod 618475290624), clock 36, endpoint 8630848424 + 10460353203 z. -/
def route1239 : Chain :=
  ⟨⟨510304612114, 618475290624⟩, 36, [], 36⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510304612114 618475290624 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 216426 (mod 262144): B = 510613679890 (mod 618475290624), clock 36, endpoint 8636075723 + 10460353203 z. -/
def route1240 : Chain :=
  ⟨⟨510613679890, 618475290624⟩, 36, [], 36⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510613679890 618475290624 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 216428 (mod 262144): B = 510618398482 (mod 618475290624), clock 36, endpoint 959572838 + 1162261467 z. -/
def route1241 : Chain :=
  ⟨⟨510618398482, 618475290624⟩, 36, [], 36⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510618398482 618475290624 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 216632 (mod 262144): B = 511099694866 (mod 618475290624), clock 36, endpoint 2881431920 + 3486784401 z. -/
def route1242 : Chain :=
  ⟨⟨511099694866, 618475290624⟩, 36, [], 36⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511099694866 618475290624 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 216742 (mod 262144): B = 511359217426 (mod 618475290624), clock 36, endpoint 25946055290 + 31381059609 z. -/
def route1243 : Chain :=
  ⟨⟨511359217426, 618475290624⟩, 36, [], 36⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511359217426 618475290624 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 216804 (mod 262144): B = 511505493778 (mod 618475290624), clock 36, endpoint 8651159093 + 10460353203 z. -/
def route1244 : Chain :=
  ⟨⟨511505493778, 618475290624⟩, 36, [], 36⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511505493778 618475290624 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 216888 (mod 262144): B = 511703674642 (mod 618475290624), clock 36, endpoint 961612328 + 1162261467 z. -/
def route1245 : Chain :=
  ⟨⟨511703674642, 618475290624⟩, 36, [], 36⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511703674642 618475290624 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 216915 (mod 262144): B = 511767375634 (mod 618475290624), clock 36, endpoint 961732037 + 1162261467 z. -/
def route1246 : Chain :=
  ⟨⟨511767375634, 618475290624⟩, 36, [], 36⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511767375634 618475290624 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 216918 (mod 262144): B = 511774453522 (mod 618475290624), clock 36, endpoint 961745339 + 1162261467 z. -/
def route1247 : Chain :=
  ⟨⟨511774453522, 618475290624⟩, 36, [], 36⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511774453522 618475290624 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 217256 (mod 262144): B = 512571895570 (mod 618475290624), clock 36, endpoint 78022757540 + 94143178827 z. -/
def route1248 : Chain :=
  ⟨⟨512571895570, 618475290624⟩, 36, [], 36⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512571895570 618475290624 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 217378 (mod 262144): B = 512859729682 (mod 618475290624), clock 36, endpoint 963784829 + 1162261467 z. -/
def route1249 : Chain :=
  ⟨⟨512859729682, 618475290624⟩, 36, [], 36⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512859729682 618475290624 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 217746 (mod 262144): B = 513727950610 (mod 618475290624), clock 36, endpoint 8688747791 + 10460353203 z. -/
def route1250 : Chain :=
  ⟨⟨513727950610, 618475290624⟩, 36, [], 36⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513727950610 618475290624 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 217945 (mod 262144): B = 514197450514 (mod 618475290624), clock 36, endpoint 2898896168 + 3486784401 z. -/
def route1251 : Chain :=
  ⟨⟨514197450514, 618475290624⟩, 36, [], 36⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514197450514 618475290624 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 218238 (mod 262144): B = 514888724242 (mod 618475290624), clock 36, endpoint 322532597 + 387420489 z. -/
def route1252 : Chain :=
  ⟨⟨514888724242, 618475290624⟩, 36, [], 36⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514888724242 618475290624 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 218481 (mod 262144): B = 515462033170 (mod 618475290624), clock 36, endpoint 26154229664 + 31381059609 z. -/
def route1253 : Chain :=
  ⟨⟨515462033170, 618475290624⟩, 36, [], 36⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515462033170 618475290624 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 218726 (mod 262144): B = 516040060690 (mod 618475290624), clock 36, endpoint 78550675283 + 94143178827 z. -/
def route1254 : Chain :=
  ⟨⟨516040060690, 618475290624⟩, 36, [], 36⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516040060690 618475290624 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 218904 (mod 262144): B = 516460015378 (mod 618475290624), clock 36, endpoint 323516873 + 387420489 z. -/
def route1255 : Chain :=
  ⟨⟨516460015378, 618475290624⟩, 36, [], 36⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516460015378 618475290624 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 219055 (mod 262144): B = 516816269074 (mod 618475290624), clock 36, endpoint 2913660308 + 3486784401 z. -/
def route1256 : Chain :=
  ⟨⟨516816269074, 618475290624⟩, 36, [], 36⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516816269074 618475290624 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 219066 (mod 262144): B = 516842221330 (mod 618475290624), clock 36, endpoint 2913806621 + 3486784401 z. -/
def route1257 : Chain :=
  ⟨⟨516842221330, 618475290624⟩, 36, [], 36⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516842221330 618475290624 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 219569 (mod 262144): B = 518028947218 (mod 618475290624), clock 36, endpoint 26284473317 + 31381059609 z. -/
def route1258 : Chain :=
  ⟨⟨518028947218, 618475290624⟩, 36, [], 36⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518028947218 618475290624 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 219947 (mod 262144): B = 518920761106 (mod 618475290624), clock 36, endpoint 8776574471 + 10460353203 z. -/
def route1259 : Chain :=
  ⟨⟨518920761106, 618475290624⟩, 36, [], 36⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518920761106 618475290624 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 220134 (mod 262144): B = 519361949458 (mod 618475290624), clock 36, endpoint 976004039 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨519361949458, 618475290624⟩, 36, [], 36⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519361949458 618475290624 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 220234 (mod 262144): B = 519597879058 (mod 618475290624), clock 36, endpoint 8788026656 + 10460353203 z. -/
def route1261 : Chain :=
  ⟨⟨519597879058, 618475290624⟩, 36, [], 36⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519597879058 618475290624 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 220625 (mod 262144): B = 520520363794 (mod 618475290624), clock 36, endpoint 8803628759 + 10460353203 z. -/
def route1262 : Chain :=
  ⟨⟨520520363794, 618475290624⟩, 36, [], 36⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520520363794 618475290624 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 220681 (mod 262144): B = 520652484370 (mod 618475290624), clock 36, endpoint 978429260 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨520652484370, 618475290624⟩, 36, [], 36⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520652484370 618475290624 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 220745 (mod 262144): B = 520803479314 (mod 618475290624), clock 36, endpoint 326237672 + 387420489 z. -/
def route1264 : Chain :=
  ⟨⟨520803479314, 618475290624⟩, 36, [], 36⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520803479314 618475290624 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 221233 (mod 262144): B = 521954815762 (mod 618475290624), clock 36, endpoint 8827889834 + 10460353203 z. -/
def route1265 : Chain :=
  ⟨⟨521954815762, 618475290624⟩, 36, [], 36⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521954815762 618475290624 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 221275 (mod 262144): B = 522053906194 (mod 618475290624), clock 36, endpoint 2943188588 + 3486784401 z. -/
def route1266 : Chain :=
  ⟨⟨522053906194, 618475290624⟩, 36, [], 36⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522053906194 618475290624 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 221330 (mod 262144): B = 522183667474 (mod 618475290624), clock 36, endpoint 2943920144 + 3486784401 z. -/
def route1267 : Chain :=
  ⟨⟨522183667474, 618475290624⟩, 36, [], 36⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522183667474 618475290624 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 221404 (mod 262144): B = 522358255378 (mod 618475290624), clock 36, endpoint 981634808 + 1162261467 z. -/
def route1268 : Chain :=
  ⟨⟨522358255378, 618475290624⟩, 36, [], 36⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522358255378 618475290624 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 221780 (mod 262144): B = 523245350674 (mod 618475290624), clock 36, endpoint 8849716823 + 10460353203 z. -/
def route1269 : Chain :=
  ⟨⟨523245350674, 618475290624⟩, 36, [], 36⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523245350674 618475290624 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 221839 (mod 262144): B = 523384549138 (mod 618475290624), clock 36, endpoint 327854486 + 387420489 z. -/
def route1270 : Chain :=
  ⟨⟨523384549138, 618475290624⟩, 36, [], 36⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523384549138 618475290624 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 222107 (mod 262144): B = 524016840466 (mod 618475290624), clock 36, endpoint 2954255042 + 3486784401 z. -/
def route1271 : Chain :=
  ⟨⟨524016840466, 618475290624⟩, 36, [], 36⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524016840466 618475290624 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 222178 (mod 262144): B = 524184350482 (mod 618475290624), clock 36, endpoint 985066472 + 1162261467 z. -/
def route1272 : Chain :=
  ⟨⟨524184350482, 618475290624⟩, 36, [], 36⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524184350482 618475290624 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 222523 (mod 262144): B = 524998307602 (mod 618475290624), clock 36, endpoint 2959788269 + 3486784401 z. -/
def route1273 : Chain :=
  ⟨⟨524998307602, 618475290624⟩, 36, [], 36⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524998307602 618475290624 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 222634 (mod 262144): B = 525260189458 (mod 618475290624), clock 36, endpoint 2961264683 + 3486784401 z. -/
def route1274 : Chain :=
  ⟨⟨525260189458, 618475290624⟩, 36, [], 36⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525260189458 618475290624 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 223177 (mod 262144): B = 526541287186 (mod 618475290624), clock 36, endpoint 989495714 + 1162261467 z. -/
def route1275 : Chain :=
  ⟨⟨526541287186, 618475290624⟩, 36, [], 36⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526541287186 618475290624 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 223193 (mod 262144): B = 526579035922 (mod 618475290624), clock 36, endpoint 721394089490 + 847288609443 z. -/
def route1276 : Chain :=
  ⟨⟨526579035922, 618475290624⟩, 36, [], 36⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526579035922 618475290624 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 223210 (mod 262144): B = 526619143954 (mod 618475290624), clock 36, endpoint 26720334668 + 31381059609 z. -/
def route1277 : Chain :=
  ⟨⟨526619143954, 618475290624⟩, 36, [], 36⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526619143954 618475290624 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 223214 (mod 262144): B = 526628581138 (mod 618475290624), clock 36, endpoint 329886587 + 387420489 z. -/
def route1278 : Chain :=
  ⟨⟨526628581138, 618475290624⟩, 36, [], 36⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526628581138 618475290624 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 223371 (mod 262144): B = 526998990610 (mod 618475290624), clock 36, endpoint 330118616 + 387420489 z. -/
def route1279 : Chain :=
  ⟨⟨526998990610, 618475290624⟩, 36, [], 36⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526998990610 618475290624 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 223390 (mod 262144): B = 527043817234 (mod 618475290624), clock 36, endpoint 330146696 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨527043817234, 618475290624⟩, 36, [], 36⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527043817234 618475290624 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 223409 (mod 262144): B = 527088643858 (mod 618475290624), clock 36, endpoint 8914718936 + 10460353203 z. -/
def route1281 : Chain :=
  ⟨⟨527088643858, 618475290624⟩, 36, [], 36⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527088643858 618475290624 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 223678 (mod 262144): B = 527723294482 (mod 618475290624), clock 36, endpoint 991716986 + 1162261467 z. -/
def route1282 : Chain :=
  ⟨⟨527723294482, 618475290624⟩, 36, [], 36⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527723294482 618475290624 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 223818 (mod 262144): B = 528053595922 (mod 618475290624), clock 36, endpoint 2977013099 + 3486784401 z. -/
def route1283 : Chain :=
  ⟨⟨528053595922, 618475290624⟩, 36, [], 36⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528053595922 618475290624 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 224382 (mod 262144): B = 529384238866 (mod 618475290624), clock 36, endpoint 994838294 + 1162261467 z. -/
def route1284 : Chain :=
  ⟨⟨529384238866, 618475290624⟩, 36, [], 36⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529384238866 618475290624 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 224408 (mod 262144): B = 529445580562 (mod 618475290624), clock 36, endpoint 331651190 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨529445580562, 618475290624⟩, 36, [], 36⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529445580562 618475290624 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 224762 (mod 262144): B = 530280771346 (mod 618475290624), clock 36, endpoint 2989569269 + 3486784401 z. -/
def route1286 : Chain :=
  ⟨⟨530280771346, 618475290624⟩, 36, [], 36⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530280771346 618475290624 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 224817 (mod 262144): B = 530410532626 (mod 618475290624), clock 36, endpoint 2990300825 + 3486784401 z. -/
def route1287 : Chain :=
  ⟨⟨530410532626, 618475290624⟩, 36, [], 36⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530410532626 618475290624 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 224823 (mod 262144): B = 530424688402 (mod 618475290624), clock 36, endpoint 996793544 + 1162261467 z. -/
def route1288 : Chain :=
  ⟨⟨530424688402, 618475290624⟩, 36, [], 36⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530424688402 618475290624 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 225212 (mod 262144): B = 531342454546 (mod 618475290624), clock 36, endpoint 332839415 + 387420489 z. -/
def route1289 : Chain :=
  ⟨⟨531342454546, 618475290624⟩, 36, [], 36⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531342454546 618475290624 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 225233 (mod 262144): B = 531391999762 (mod 618475290624), clock 36, endpoint 2995834052 + 3486784401 z. -/
def route1290 : Chain :=
  ⟨⟨531391999762, 618475290624⟩, 36, [], 36⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531391999762 618475290624 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 225543 (mod 262144): B = 532123381522 (mod 618475290624), clock 36, endpoint 8999872112 + 10460353203 z. -/
def route1291 : Chain :=
  ⟨⟨532123381522, 618475290624⟩, 36, [], 36⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532123381522 618475290624 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 225594 (mod 262144): B = 532243705618 (mod 618475290624), clock 36, endpoint 3000635723 + 3486784401 z. -/
def route1292 : Chain :=
  ⟨⟨532243705618, 618475290624⟩, 36, [], 36⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532243705618 618475290624 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 225814 (mod 262144): B = 532762750738 (mod 618475290624), clock 36, endpoint 1001187317 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨532762750738, 618475290624⟩, 36, [], 36⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532762750738 618475290624 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 226417 (mod 262144): B = 534185406226 (mod 618475290624), clock 36, endpoint 3011582468 + 3486784401 z. -/
def route1294 : Chain :=
  ⟨⟨534185406226, 618475290624⟩, 36, [], 36⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534185406226 618475290624 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 226656 (mod 262144): B = 534749277970 (mod 618475290624), clock 36, endpoint 1004920472 + 1162261467 z. -/
def route1295 : Chain :=
  ⟨⟨534749277970, 618475290624⟩, 36, [], 36⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534749277970 618475290624 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 226967 (mod 262144): B = 535483019026 (mod 618475290624), clock 36, endpoint 9056694098 + 10460353203 z. -/
def route1296 : Chain :=
  ⟨⟨535483019026, 618475290624⟩, 36, [], 36⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535483019026 618475290624 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 227020 (mod 262144): B = 535608061714 (mod 618475290624), clock 36, endpoint 3019602989 + 3486784401 z. -/
def route1297 : Chain :=
  ⟨⟨535608061714, 618475290624⟩, 36, [], 36⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535608061714 618475290624 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 227089 (mod 262144): B = 535770853138 (mod 618475290624), clock 36, endpoint 1006840253 + 1162261467 z. -/
def route1298 : Chain :=
  ⟨⟨535770853138, 618475290624⟩, 36, [], 36⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535770853138 618475290624 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 227303 (mod 262144): B = 536275742482 (mod 618475290624), clock 36, endpoint 1007789060 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨536275742482, 618475290624⟩, 36, [], 36⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536275742482 618475290624 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 228203 (mod 262144): B = 538399108882 (mod 618475290624), clock 36, endpoint 9106014305 + 10460353203 z. -/
def route1300 : Chain :=
  ⟨⟨538399108882, 618475290624⟩, 36, [], 36⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538399108882 618475290624 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 228697 (mod 262144): B = 539564601106 (mod 618475290624), clock 36, endpoint 9125726429 + 10460353203 z. -/
def route1301 : Chain :=
  ⟨⟨539564601106, 618475290624⟩, 36, [], 36⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539564601106 618475290624 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 228754 (mod 262144): B = 539699080978 (mod 618475290624), clock 36, endpoint 1014222323 + 1162261467 z. -/
def route1302 : Chain :=
  ⟨⟨539699080978, 618475290624⟩, 36, [], 36⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539699080978 618475290624 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 228832 (mod 262144): B = 539883106066 (mod 618475290624), clock 36, endpoint 338189384 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨539883106066, 618475290624⟩, 36, [], 36⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539883106066 618475290624 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 229127 (mod 262144): B = 540579098386 (mod 618475290624), clock 36, endpoint 3047628251 + 3486784401 z. -/
def route1304 : Chain :=
  ⟨⟨540579098386, 618475290624⟩, 36, [], 36⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540579098386 618475290624 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 229358 (mod 262144): B = 541124095762 (mod 618475290624), clock 36, endpoint 1016900264 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨541124095762, 618475290624⟩, 36, [], 36⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541124095762 618475290624 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 229577 (mod 262144): B = 541640781586 (mod 618475290624), clock 36, endpoint 1017871238 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨541640781586, 618475290624⟩, 36, [], 36⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541640781586 618475290624 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 229646 (mod 262144): B = 541803573010 (mod 618475290624), clock 36, endpoint 3054531485 + 3486784401 z. -/
def route1307 : Chain :=
  ⟨⟨541803573010, 618475290624⟩, 36, [], 36⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541803573010 618475290624 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 229818 (mod 262144): B = 542209371922 (mod 618475290624), clock 36, endpoint 1018939754 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨542209371922, 618475290624⟩, 36, [], 36⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542209371922 618475290624 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 230136 (mod 262144): B = 542959628050 (mod 618475290624), clock 36, endpoint 3061048988 + 3486784401 z. -/
def route1309 : Chain :=
  ⟨⟨542959628050, 618475290624⟩, 36, [], 36⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542959628050 618475290624 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 230188 (mod 262144): B = 543082311442 (mod 618475290624), clock 36, endpoint 340193405 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨543082311442, 618475290624⟩, 36, [], 36⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543082311442 618475290624 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 230404 (mod 262144): B = 543591919378 (mod 618475290624), clock 36, endpoint 3064613663 + 3486784401 z. -/
def route1311 : Chain :=
  ⟨⟨543591919378, 618475290624⟩, 36, [], 36⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543591919378 618475290624 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 230519 (mod 262144): B = 543863238418 (mod 618475290624), clock 36, endpoint 9198429842 + 10460353203 z. -/
def route1312 : Chain :=
  ⟨⟨543863238418, 618475290624⟩, 36, [], 36⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543863238418 618475290624 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 230873 (mod 262144): B = 544698429202 (mod 618475290624), clock 36, endpoint 9212555531 + 10460353203 z. -/
def route1313 : Chain :=
  ⟨⟨544698429202, 618475290624⟩, 36, [], 36⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544698429202 618475290624 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 230940 (mod 262144): B = 544856502034 (mod 618475290624), clock 36, endpoint 27645687119 + 31381059609 z. -/
def route1314 : Chain :=
  ⟨⟨544856502034, 618475290624⟩, 36, [], 36⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544856502034 618475290624 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 231694 (mod 262144): B = 546635411218 (mod 618475290624), clock 36, endpoint 9245315963 + 10460353203 z. -/
def route1315 : Chain :=
  ⟨⟨546635411218, 618475290624⟩, 36, [], 36⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546635411218 618475290624 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 231943 (mod 262144): B = 547222875922 (mod 618475290624), clock 36, endpoint 9255251828 + 10460353203 z. -/
def route1316 : Chain :=
  ⟨⟨547222875922, 618475290624⟩, 36, [], 36⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547222875922 618475290624 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 232065 (mod 262144): B = 547510710034 (mod 618475290624), clock 36, endpoint 1028902223 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨547510710034, 618475290624⟩, 36, [], 36⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547510710034 618475290624 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 232167 (mod 262144): B = 547751358226 (mod 618475290624), clock 36, endpoint 343118153 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨547751358226, 618475290624⟩, 36, [], 36⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547751358226 618475290624 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 232281 (mod 262144): B = 548020317970 (mod 618475290624), clock 36, endpoint 3089579690 + 3486784401 z. -/
def route1319 : Chain :=
  ⟨⟨548020317970, 618475290624⟩, 36, [], 36⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548020317970 618475290624 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 232352 (mod 262144): B = 548187827986 (mod 618475290624), clock 36, endpoint 1030174688 + 1162261467 z. -/
def route1320 : Chain :=
  ⟨⟨548187827986, 618475290624⟩, 36, [], 36⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548187827986 618475290624 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 232505 (mod 262144): B = 548548800274 (mod 618475290624), clock 36, endpoint 3092559122 + 3486784401 z. -/
def route1321 : Chain :=
  ⟨⟨548548800274, 618475290624⟩, 36, [], 36⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548548800274 618475290624 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 232676 (mod 262144): B = 548952239890 (mod 618475290624), clock 36, endpoint 343870400 + 387420489 z. -/
def route1322 : Chain :=
  ⟨⟨548952239890, 618475290624⟩, 36, [], 36⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548952239890 618475290624 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 232769 (mod 262144): B = 549171654418 (mod 618475290624), clock 36, endpoint 1032023531 + 1162261467 z. -/
def route1323 : Chain :=
  ⟨⟨549171654418, 618475290624⟩, 36, [], 36⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549171654418 618475290624 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 232788 (mod 262144): B = 549216481042 (mod 618475290624), clock 36, endpoint 1032107771 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨549216481042, 618475290624⟩, 36, [], 36⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549216481042 618475290624 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 232871 (mod 262144): B = 549412302610 (mod 618475290624), clock 36, endpoint 344158589 + 387420489 z. -/
def route1325 : Chain :=
  ⟨⟨549412302610, 618475290624⟩, 36, [], 36⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549412302610 618475290624 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 233166 (mod 262144): B = 550108294930 (mod 618475290624), clock 36, endpoint 344594567 + 387420489 z. -/
def route1326 : Chain :=
  ⟨⟨550108294930, 618475290624⟩, 36, [], 36⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550108294930 618475290624 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 233278 (mod 262144): B = 550372536082 (mod 618475290624), clock 36, endpoint 1034280272 + 1162261467 z. -/
def route1327 : Chain :=
  ⟨⟨550372536082, 618475290624⟩, 36, [], 36⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550372536082 618475290624 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 233409 (mod 262144): B = 550681603858 (mod 618475290624), clock 36, endpoint 27941249234 + 31381059609 z. -/
def route1328 : Chain :=
  ⟨⟨550681603858, 618475290624⟩, 36, [], 36⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550681603858 618475290624 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 233611 (mod 262144): B = 551158181650 (mod 618475290624), clock 36, endpoint 1035756686 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨551158181650, 618475290624⟩, 36, [], 36⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551158181650 618475290624 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 233619 (mod 262144): B = 551177056018 (mod 618475290624), clock 36, endpoint 1035792155 + 1162261467 z. -/
def route1330 : Chain :=
  ⟨⟨551177056018, 618475290624⟩, 36, [], 36⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551177056018 618475290624 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 233630 (mod 262144): B = 551203008274 (mod 618475290624), clock 36, endpoint 1035840926 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨551203008274, 618475290624⟩, 36, [], 36⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551203008274 618475290624 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 233832 (mod 262144): B = 551679586066 (mod 618475290624), clock 36, endpoint 345578843 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨551679586066, 618475290624⟩, 36, [], 36⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551679586066 618475290624 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 234113 (mod 262144): B = 552342548242 (mod 618475290624), clock 36, endpoint 3113947172 + 3486784401 z. -/
def route1333 : Chain :=
  ⟨⟨552342548242, 618475290624⟩, 36, [], 36⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552342548242 618475290624 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 234120 (mod 262144): B = 552359063314 (mod 618475290624), clock 36, endpoint 1038013427 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨552359063314, 618475290624⟩, 36, [], 36⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552359063314 618475290624 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 234146 (mod 262144): B = 552420405010 (mod 618475290624), clock 36, endpoint 346042901 + 387420489 z. -/
def route1335 : Chain :=
  ⟨⟨552420405010, 618475290624⟩, 36, [], 36⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552420405010 618475290624 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 234514 (mod 262144): B = 553288625938 (mod 618475290624), clock 36, endpoint 9357842648 + 10460353203 z. -/
def route1336 : Chain :=
  ⟨⟨553288625938, 618475290624⟩, 36, [], 36⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553288625938 618475290624 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 234618 (mod 262144): B = 553533992722 (mod 618475290624), clock 36, endpoint 1040221397 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨553533992722, 618475290624⟩, 36, [], 36⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553533992722 618475290624 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 234662 (mod 262144): B = 553637801746 (mod 618475290624), clock 36, endpoint 9363748304 + 10460353203 z. -/
def route1338 : Chain :=
  ⟨⟨553637801746, 618475290624⟩, 36, [], 36⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553637801746 618475290624 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 234833 (mod 262144): B = 554041241362 (mod 618475290624), clock 36, endpoint 28111715192 + 31381059609 z. -/
def route1339 : Chain :=
  ⟨⟨554041241362, 618475290624⟩, 36, [], 36⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554041241362 618475290624 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 235100 (mod 262144): B = 554671173394 (mod 618475290624), clock 36, endpoint 1042358429 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨554671173394, 618475290624⟩, 36, [], 36⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554671173394 618475290624 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 235590 (mod 262144): B = 555827228434 (mod 618475290624), clock 36, endpoint 1044530930 + 1162261467 z. -/
def route1341 : Chain :=
  ⟨⟨555827228434, 618475290624⟩, 36, [], 36⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555827228434 618475290624 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 235809 (mod 262144): B = 556343914258 (mod 618475290624), clock 36, endpoint 9409517138 + 10460353203 z. -/
def route1342 : Chain :=
  ⟨⟨556343914258, 618475290624⟩, 36, [], 36⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556343914258 618475290624 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 235968 (mod 262144): B = 556719042322 (mod 618475290624), clock 36, endpoint 348735620 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨556719042322, 618475290624⟩, 36, [], 36⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 556719042322 618475290624 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 236266 (mod 262144): B = 557422112530 (mod 618475290624), clock 36, endpoint 9427752845 + 10460353203 z. -/
def route1344 : Chain :=
  ⟨⟨557422112530, 618475290624⟩, 36, [], 36⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557422112530 618475290624 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 236296 (mod 262144): B = 557492891410 (mod 618475290624), clock 36, endpoint 349220369 + 387420489 z. -/
def route1345 : Chain :=
  ⟨⟨557492891410, 618475290624⟩, 36, [], 36⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557492891410 618475290624 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 236320 (mod 262144): B = 557549514514 (mod 618475290624), clock 36, endpoint 349255838 + 387420489 z. -/
def route1346 : Chain :=
  ⟨⟨557549514514, 618475290624⟩, 36, [], 36⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557549514514 618475290624 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 236332 (mod 262144): B = 557577826066 (mod 618475290624), clock 36, endpoint 1047820718 + 1162261467 z. -/
def route1347 : Chain :=
  ⟨⟨557577826066, 618475290624⟩, 36, [], 36⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557577826066 618475290624 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 236375 (mod 262144): B = 557679275794 (mod 618475290624), clock 36, endpoint 1048011365 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨557679275794, 618475290624⟩, 36, [], 36⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557679275794 618475290624 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 237002 (mod 262144): B = 559158554386 (mod 618475290624), clock 36, endpoint 9457121513 + 10460353203 z. -/
def route1349 : Chain :=
  ⟨⟨559158554386, 618475290624⟩, 36, [], 36⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559158554386 618475290624 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 237030 (mod 262144): B = 559224614674 (mod 618475290624), clock 36, endpoint 9458238800 + 10460353203 z. -/
def route1350 : Chain :=
  ⟨⟨559224614674, 618475290624⟩, 36, [], 36⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559224614674 618475290624 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 237041 (mod 262144): B = 559250566930 (mod 618475290624), clock 36, endpoint 1050964193 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨559250566930, 618475290624⟩, 36, [], 36⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559250566930 618475290624 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 237110 (mod 262144): B = 559413358354 (mod 618475290624), clock 36, endpoint 3153810350 + 3486784401 z. -/
def route1352 : Chain :=
  ⟨⟨559413358354, 618475290624⟩, 36, [], 36⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559413358354 618475290624 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 237303 (mod 262144): B = 559868702482 (mod 618475290624), clock 36, endpoint 3156377447 + 3486784401 z. -/
def route1353 : Chain :=
  ⟨⟨559868702482, 618475290624⟩, 36, [], 36⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559868702482 618475290624 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 237386 (mod 262144): B = 560064524050 (mod 618475290624), clock 36, endpoint 28417332890 + 31381059609 z. -/
def route1354 : Chain :=
  ⟨⟨560064524050, 618475290624⟩, 36, [], 36⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560064524050 618475290624 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 237652 (mod 262144): B = 560692096786 (mod 618475290624), clock 36, endpoint 351224390 + 387420489 z. -/
def route1355 : Chain :=
  ⟨⟨560692096786, 618475290624⟩, 36, [], 36⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560692096786 618475290624 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 237895 (mod 262144): B = 561265405714 (mod 618475290624), clock 36, endpoint 28478264897 + 31381059609 z. -/
def route1356 : Chain :=
  ⟨⟨561265405714, 618475290624⟩, 36, [], 36⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561265405714 618475290624 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 238071 (mod 262144): B = 561680641810 (mod 618475290624), clock 36, endpoint 3166592636 + 3486784401 z. -/
def route1357 : Chain :=
  ⟨⟨561680641810, 618475290624⟩, 36, [], 36⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561680641810 618475290624 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 238186 (mod 262144): B = 561951960850 (mod 618475290624), clock 36, endpoint 9504366761 + 10460353203 z. -/
def route1358 : Chain :=
  ⟨⟨561951960850, 618475290624⟩, 36, [], 36⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561951960850 618475290624 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 238311 (mod 262144): B = 562246872850 (mod 618475290624), clock 36, endpoint 1056594962 + 1162261467 z. -/
def route1359 : Chain :=
  ⟨⟨562246872850, 618475290624⟩, 36, [], 36⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562246872850 618475290624 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 238423 (mod 262144): B = 562511114002 (mod 618475290624), clock 36, endpoint 3171274598 + 3486784401 z. -/
def route1360 : Chain :=
  ⟨⟨562511114002, 618475290624⟩, 36, [], 36⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562511114002 618475290624 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 238670 (mod 262144): B = 563093860114 (mod 618475290624), clock 36, endpoint 352728884 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨563093860114, 618475290624⟩, 36, [], 36⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563093860114 618475290624 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 238808 (mod 262144): B = 563419442962 (mod 618475290624), clock 36, endpoint 352932833 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨563419442962, 618475290624⟩, 36, [], 36⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563419442962 618475290624 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 238820 (mod 262144): B = 563447754514 (mod 618475290624), clock 36, endpoint 1058851703 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨563447754514, 618475290624⟩, 36, [], 36⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563447754514 618475290624 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 239035 (mod 262144): B = 563955003154 (mod 618475290624), clock 36, endpoint 28614733427 + 31381059609 z. -/
def route1364 : Chain :=
  ⟨⟨563955003154, 618475290624⟩, 36, [], 36⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563955003154 618475290624 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 239158 (mod 262144): B = 564245196562 (mod 618475290624), clock 36, endpoint 9543152558 + 10460353203 z. -/
def route1365 : Chain :=
  ⟨⟨564245196562, 618475290624⟩, 36, [], 36⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564245196562 618475290624 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 239234 (mod 262144): B = 564424503058 (mod 618475290624), clock 36, endpoint 1060687244 + 1162261467 z. -/
def route1366 : Chain :=
  ⟨⟨564424503058, 618475290624⟩, 36, [], 36⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564424503058 618475290624 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 239272 (mod 262144): B = 564514156306 (mod 618475290624), clock 36, endpoint 1060855724 + 1162261467 z. -/
def route1367 : Chain :=
  ⟨⟨564514156306, 618475290624⟩, 36, [], 36⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564514156306 618475290624 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 239310 (mod 262144): B = 564603809554 (mod 618475290624), clock 36, endpoint 1061024204 + 1162261467 z. -/
def route1368 : Chain :=
  ⟨⟨564603809554, 618475290624⟩, 36, [], 36⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564603809554 618475290624 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 239336 (mod 262144): B = 564665151250 (mod 618475290624), clock 36, endpoint 353713160 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨564665151250, 618475290624⟩, 36, [], 36⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564665151250 618475290624 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 239458 (mod 262144): B = 564952985362 (mod 618475290624), clock 36, endpoint 3185041160 + 3486784401 z. -/
def route1370 : Chain :=
  ⟨⟨564952985362, 618475290624⟩, 36, [], 36⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564952985362 618475290624 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 239838 (mod 262144): B = 565849517842 (mod 618475290624), clock 36, endpoint 1063365185 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨565849517842, 618475290624⟩, 36, [], 36⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565849517842 618475290624 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 239962 (mod 262144): B = 566142070546 (mod 618475290624), clock 36, endpoint 9575234633 + 10460353203 z. -/
def route1372 : Chain :=
  ⟨⟨566142070546, 618475290624⟩, 36, [], 36⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566142070546 618475290624 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 240076 (mod 262144): B = 566411030290 (mod 618475290624), clock 36, endpoint 1064420399 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨566411030290, 618475290624⟩, 36, [], 36⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566411030290 618475290624 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 240088 (mod 262144): B = 566439341842 (mod 618475290624), clock 36, endpoint 3193420808 + 3486784401 z. -/
def route1374 : Chain :=
  ⟨⟨566439341842, 618475290624⟩, 36, [], 36⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566439341842 618475290624 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 240226 (mod 262144): B = 566764924690 (mod 618475290624), clock 36, endpoint 3195256349 + 3486784401 z. -/
def route1375 : Chain :=
  ⟨⟨566764924690, 618475290624⟩, 36, [], 36⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566764924690 618475290624 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 240233 (mod 262144): B = 566781439762 (mod 618475290624), clock 36, endpoint 1065116486 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨566781439762, 618475290624⟩, 36, [], 36⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566781439762 618475290624 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 240297 (mod 262144): B = 566932434706 (mod 618475290624), clock 36, endpoint 355133414 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨566932434706, 618475290624⟩, 36, [], 36⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566932434706 618475290624 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 240337 (mod 262144): B = 567026806546 (mod 618475290624), clock 36, endpoint 3196732763 + 3486784401 z. -/
def route1378 : Chain :=
  ⟨⟨567026806546, 618475290624⟩, 36, [], 36⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567026806546 618475290624 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 240566 (mod 262144): B = 567567085330 (mod 618475290624), clock 36, endpoint 1066592900 + 1162261467 z. -/
def route1379 : Chain :=
  ⟨⟨567567085330, 618475290624⟩, 36, [], 36⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567567085330 618475290624 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 240670 (mod 262144): B = 567812452114 (mod 618475290624), clock 36, endpoint 3201162005 + 3486784401 z. -/
def route1380 : Chain :=
  ⟨⟨567812452114, 618475290624⟩, 36, [], 36⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567812452114 618475290624 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 240742 (mod 262144): B = 567982321426 (mod 618475290624), clock 36, endpoint 1067373227 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨567982321426, 618475290624⟩, 36, [], 36⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567982321426 618475290624 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 240791 (mod 262144): B = 568097926930 (mod 618475290624), clock 36, endpoint 9608314286 + 10460353203 z. -/
def route1382 : Chain :=
  ⟨⟨568097926930, 618475290624⟩, 36, [], 36⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568097926930 618475290624 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 240817 (mod 262144): B = 568159268626 (mod 618475290624), clock 36, endpoint 28828055297 + 31381059609 z. -/
def route1383 : Chain :=
  ⟨⟨568159268626, 618475290624⟩, 36, [], 36⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568159268626 618475290624 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 240873 (mod 262144): B = 568291389202 (mod 618475290624), clock 36, endpoint 28834759019 + 31381059609 z. -/
def route1384 : Chain :=
  ⟨⟨568291389202, 618475290624⟩, 36, [], 36⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568291389202 618475290624 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 241002 (mod 262144): B = 568595738386 (mod 618475290624), clock 36, endpoint 28850201507 + 31381059609 z. -/
def route1385 : Chain :=
  ⟨⟨568595738386, 618475290624⟩, 36, [], 36⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568595738386 618475290624 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 241019 (mod 262144): B = 568635846418 (mod 618475290624), clock 36, endpoint 9617412188 + 10460353203 z. -/
def route1386 : Chain :=
  ⟨⟨568635846418, 618475290624⟩, 36, [], 36⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568635846418 618475290624 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 241130 (mod 262144): B = 568897728274 (mod 618475290624), clock 36, endpoint 9621841430 + 10460353203 z. -/
def route1387 : Chain :=
  ⟨⟨568897728274, 618475290624⟩, 36, [], 36⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568897728274 618475290624 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 241336 (mod 262144): B = 569383743250 (mod 618475290624), clock 36, endpoint 3210020489 + 3486784401 z. -/
def route1388 : Chain :=
  ⟨⟨569383743250, 618475290624⟩, 36, [], 36⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569383743250 618475290624 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 241351 (mod 262144): B = 569419132690 (mod 618475290624), clock 36, endpoint 1070073335 + 1162261467 z. -/
def route1389 : Chain :=
  ⟨⟨569419132690, 618475290624⟩, 36, [], 36⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569419132690 618475290624 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 241527 (mod 262144): B = 569834368786 (mod 618475290624), clock 36, endpoint 1070853662 + 1162261467 z. -/
def route1390 : Chain :=
  ⟨⟨569834368786, 618475290624⟩, 36, [], 36⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569834368786 618475290624 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 241948 (mod 262144): B = 570827632402 (mod 618475290624), clock 36, endpoint 3218160719 + 3486784401 z. -/
def route1391 : Chain :=
  ⟨⟨570827632402, 618475290624⟩, 36, [], 36⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570827632402 618475290624 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 242314 (mod 262144): B = 571691134738 (mod 618475290624), clock 36, endpoint 9669086678 + 10460353203 z. -/
def route1392 : Chain :=
  ⟨⟨571691134738, 618475290624⟩, 36, [], 36⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571691134738 618475290624 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 242446 (mod 262144): B = 572002561810 (mod 618475290624), clock 36, endpoint 3224784629 + 3486784401 z. -/
def route1393 : Chain :=
  ⟨⟨572002561810, 618475290624⟩, 36, [], 36⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572002561810 618475290624 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 242538 (mod 262144): B = 572219617042 (mod 618475290624), clock 36, endpoint 3226008323 + 3486784401 z. -/
def route1394 : Chain :=
  ⟨⟨572219617042, 618475290624⟩, 36, [], 36⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572219617042 618475290624 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 242714 (mod 262144): B = 572634853138 (mod 618475290624), clock 36, endpoint 3228349304 + 3486784401 z. -/
def route1395 : Chain :=
  ⟨⟨572634853138, 618475290624⟩, 36, [], 36⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572634853138 618475290624 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 243162 (mod 262144): B = 573691817746 (mod 618475290624), clock 36, endpoint 9702924491 + 10460353203 z. -/
def route1396 : Chain :=
  ⟨⟨573691817746, 618475290624⟩, 36, [], 36⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573691817746 618475290624 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 243399 (mod 262144): B = 574250970898 (mod 618475290624), clock 36, endpoint 3237460508 + 3486784401 z. -/
def route1397 : Chain :=
  ⟨⟨574250970898, 618475290624⟩, 36, [], 36⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574250970898 618475290624 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 243606 (mod 262144): B = 574739345170 (mod 618475290624), clock 36, endpoint 87485773133 + 94143178827 z. -/
def route1398 : Chain :=
  ⟨⟨574739345170, 618475290624⟩, 36, [], 36⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574739345170 618475290624 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 243784 (mod 262144): B = 575159299858 (mod 618475290624), clock 36, endpoint 360286823 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨575159299858, 618475290624⟩, 36, [], 36⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575159299858 618475290624 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 243796 (mod 262144): B = 575187611410 (mod 618475290624), clock 36, endpoint 1080913673 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨575187611410, 618475290624⟩, 36, [], 36⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575187611410 618475290624 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 243878 (mod 262144): B = 575381073682 (mod 618475290624), clock 36, endpoint 9731495096 + 10460353203 z. -/
def route1401 : Chain :=
  ⟨⟨575381073682, 618475290624⟩, 36, [], 36⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575381073682 618475290624 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 244098 (mod 262144): B = 575900118802 (mod 618475290624), clock 36, endpoint 360750881 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨575900118802, 618475290624⟩, 36, [], 36⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575900118802 618475290624 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 244505 (mod 262144): B = 576860352274 (mod 618475290624), clock 36, endpoint 1084057148 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨576860352274, 618475290624⟩, 36, [], 36⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576860352274 618475290624 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 244570 (mod 262144): B = 577013706514 (mod 618475290624), clock 36, endpoint 1084345337 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨577013706514, 618475290624⟩, 36, [], 36⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577013706514 618475290624 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 245137 (mod 262144): B = 578351427346 (mod 618475290624), clock 36, endpoint 3260577692 + 3486784401 z. -/
def route1405 : Chain :=
  ⟨⟨578351427346, 618475290624⟩, 36, [], 36⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578351427346 618475290624 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 245217 (mod 262144): B = 578540171026 (mod 618475290624), clock 36, endpoint 1087213925 + 1162261467 z. -/
def route1406 : Chain :=
  ⟨⟨578540171026, 618475290624⟩, 36, [], 36⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578540171026 618475290624 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 245230 (mod 262144): B = 578570841874 (mod 618475290624), clock 36, endpoint 362423855 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨578570841874, 618475290624⟩, 36, [], 36⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578570841874 618475290624 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 245313 (mod 262144): B = 578766663442 (mod 618475290624), clock 36, endpoint 3262918673 + 3486784401 z. -/
def route1408 : Chain :=
  ⟨⟨578766663442, 618475290624⟩, 36, [], 36⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578766663442 618475290624 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 245627 (mod 262144): B = 579507482386 (mod 618475290624), clock 36, endpoint 3267095195 + 3486784401 z. -/
def route1409 : Chain :=
  ⟨⟨579507482386, 618475290624⟩, 36, [], 36⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579507482386 618475290624 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 245650 (mod 262144): B = 579561746194 (mod 618475290624), clock 36, endpoint 9802203356 + 10460353203 z. -/
def route1410 : Chain :=
  ⟨⟨579561746194, 618475290624⟩, 36, [], 36⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579561746194 618475290624 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 245767 (mod 262144): B = 579837783826 (mod 618475290624), clock 36, endpoint 9806872016 + 10460353203 z. -/
def route1411 : Chain :=
  ⟨⟨579837783826, 618475290624⟩, 36, [], 36⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579837783826 618475290624 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 245982 (mod 262144): B = 580345032466 (mod 618475290624), clock 36, endpoint 3271817063 + 3486784401 z. -/
def route1412 : Chain :=
  ⟨⟨580345032466, 618475290624⟩, 36, [], 36⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580345032466 618475290624 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 246145 (mod 262144): B = 580729597714 (mod 618475290624), clock 36, endpoint 3273985127 + 3486784401 z. -/
def route1413 : Chain :=
  ⟨⟨580729597714, 618475290624⟩, 36, [], 36⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580729597714 618475290624 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 246177 (mod 262144): B = 580805095186 (mod 618475290624), clock 36, endpoint 9823232279 + 10460353203 z. -/
def route1414 : Chain :=
  ⟨⟨580805095186, 618475290624⟩, 36, [], 36⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580805095186 618475290624 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 246427 (mod 262144): B = 581394919186 (mod 618475290624), clock 36, endpoint 9833208050 + 10460353203 z. -/
def route1415 : Chain :=
  ⟨⟨581394919186, 618475290624⟩, 36, [], 36⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581394919186 618475290624 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 246442 (mod 262144): B = 581430308626 (mod 618475290624), clock 36, endpoint 9833806595 + 10460353203 z. -/
def route1416 : Chain :=
  ⟨⟨581430308626, 618475290624⟩, 36, [], 36⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581430308626 618475290624 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 246560 (mod 262144): B = 581708705554 (mod 618475290624), clock 36, endpoint 1093168352 + 1162261467 z. -/
def route1417 : Chain :=
  ⟨⟨581708705554, 618475290624⟩, 36, [], 36⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581708705554 618475290624 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 246706 (mod 262144): B = 582053162770 (mod 618475290624), clock 36, endpoint 1093815668 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨582053162770, 618475290624⟩, 36, [], 36⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582053162770 618475290624 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 246743 (mod 262144): B = 582140456722 (mod 618475290624), clock 36, endpoint 364659905 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨582140456722, 618475290624⟩, 36, [], 36⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582140456722 618475290624 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 247062 (mod 262144): B = 582893072146 (mod 618475290624), clock 36, endpoint 3286182170 + 3486784401 z. -/
def route1420 : Chain :=
  ⟨⟨582893072146, 618475290624⟩, 36, [], 36⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582893072146 618475290624 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 247847 (mod 262144): B = 584745119506 (mod 618475290624), clock 36, endpoint 29669611277 + 31381059609 z. -/
def route1421 : Chain :=
  ⟨⟨584745119506, 618475290624⟩, 36, [], 36⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584745119506 618475290624 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 248038 (mod 262144): B = 585195745042 (mod 618475290624), clock 36, endpoint 1099721324 + 1162261467 z. -/
def route1422 : Chain :=
  ⟨⟨585195745042, 618475290624⟩, 36, [], 36⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585195745042 618475290624 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 248134 (mod 262144): B = 585422237458 (mod 618475290624), clock 36, endpoint 3300440870 + 3486784401 z. -/
def route1423 : Chain :=
  ⟨⟨585422237458, 618475290624⟩, 36, [], 36⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585422237458 618475290624 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 248903 (mod 262144): B = 587236536082 (mod 618475290624), clock 36, endpoint 3310669361 + 3486784401 z. -/
def route1424 : Chain :=
  ⟨⟨587236536082, 618475290624⟩, 36, [], 36⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587236536082 618475290624 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 249048 (mod 262144): B = 587578634002 (mod 618475290624), clock 36, endpoint 1104199337 + 1162261467 z. -/
def route1425 : Chain :=
  ⟨⟨587578634002, 618475290624⟩, 36, [], 36⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587578634002 618475290624 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 249110 (mod 262144): B = 587724910354 (mod 618475290624), clock 36, endpoint 9940268018 + 10460353203 z. -/
def route1426 : Chain :=
  ⟨⟨587724910354, 618475290624⟩, 36, [], 36⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587724910354 618475290624 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 249179 (mod 262144): B = 587887701778 (mod 618475290624), clock 36, endpoint 3314340443 + 3486784401 z. -/
def route1427 : Chain :=
  ⟨⟨587887701778, 618475290624⟩, 36, [], 36⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587887701778 618475290624 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 249500 (mod 262144): B = 588645035794 (mod 618475290624), clock 36, endpoint 1106203358 + 1162261467 z. -/
def route1428 : Chain :=
  ⟨⟨588645035794, 618475290624⟩, 36, [], 36⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588645035794 618475290624 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 249562 (mod 262144): B = 588791312146 (mod 618475290624), clock 36, endpoint 89624737865 + 94143178827 z. -/
def route1429 : Chain :=
  ⟨⟨588791312146, 618475290624⟩, 36, [], 36⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588791312146 618475290624 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 249627 (mod 262144): B = 588944666386 (mod 618475290624), clock 36, endpoint 9960897908 + 10460353203 z. -/
def route1430 : Chain :=
  ⟨⟨588944666386, 618475290624⟩, 36, [], 36⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588944666386 618475290624 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 250028 (mod 262144): B = 589890744082 (mod 618475290624), clock 36, endpoint 1108544339 + 1162261467 z. -/
def route1431 : Chain :=
  ⟨⟨589890744082, 618475290624⟩, 36, [], 36⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589890744082 618475290624 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 250043 (mod 262144): B = 589926133522 (mod 618475290624), clock 36, endpoint 9977497589 + 10460353203 z. -/
def route1432 : Chain :=
  ⟨⟨589926133522, 618475290624⟩, 36, [], 36⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589926133522 618475290624 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 250185 (mod 262144): B = 590261153554 (mod 618475290624), clock 36, endpoint 1109240426 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨590261153554, 618475290624⟩, 36, [], 36⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590261153554 618475290624 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 250242 (mod 262144): B = 590395633426 (mod 618475290624), clock 36, endpoint 1109493146 + 1162261467 z. -/
def route1434 : Chain :=
  ⟨⟨590395633426, 618475290624⟩, 36, [], 36⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590395633426 618475290624 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 250280 (mod 262144): B = 590485286674 (mod 618475290624), clock 36, endpoint 1109661626 + 1162261467 z. -/
def route1435 : Chain :=
  ⟨⟨590485286674, 618475290624⟩, 36, [], 36⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590485286674 618475290624 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 250537 (mod 262144): B = 591091625746 (mod 618475290624), clock 36, endpoint 1110801080 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨591091625746, 618475290624⟩, 36, [], 36⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591091625746 618475290624 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 250561 (mod 262144): B = 591148248850 (mod 618475290624), clock 36, endpoint 89983506467 + 94143178827 z. -/
def route1437 : Chain :=
  ⟨⟨591148248850, 618475290624⟩, 36, [], 36⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591148248850 618475290624 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 251035 (mod 262144): B = 592266555154 (mod 618475290624), clock 36, endpoint 1113009050 + 1162261467 z. -/
def route1438 : Chain :=
  ⟨⟨592266555154, 618475290624⟩, 36, [], 36⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592266555154 618475290624 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 251070 (mod 262144): B = 592349130514 (mod 618475290624), clock 36, endpoint 90166302488 + 94143178827 z. -/
def route1439 : Chain :=
  ⟨⟨592349130514, 618475290624⟩, 36, [], 36⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592349130514 618475290624 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 252007 (mod 262144): B = 594559790866 (mod 618475290624), clock 36, endpoint 1117318583 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨594559790866, 618475290624⟩, 36, [], 36⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594559790866 618475290624 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 252015 (mod 262144): B = 594578665234 (mod 618475290624), clock 36, endpoint 1117354052 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨594578665234, 618475290624⟩, 36, [], 36⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594578665234 618475290624 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 252256 (mod 262144): B = 595147255570 (mod 618475290624), clock 36, endpoint 1118422568 + 1162261467 z. -/
def route1442 : Chain :=
  ⟨⟨595147255570, 618475290624⟩, 36, [], 36⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595147255570 618475290624 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 252516 (mod 262144): B = 595760672530 (mod 618475290624), clock 36, endpoint 1119575324 + 1162261467 z. -/
def route1443 : Chain :=
  ⟨⟨595760672530, 618475290624⟩, 36, [], 36⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595760672530 618475290624 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 252524 (mod 262144): B = 595779546898 (mod 618475290624), clock 36, endpoint 1119610793 + 1162261467 z. -/
def route1444 : Chain :=
  ⟨⟨595779546898, 618475290624⟩, 36, [], 36⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595779546898 618475290624 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 252753 (mod 262144): B = 596319825682 (mod 618475290624), clock 36, endpoint 10085634938 + 10460353203 z. -/
def route1445 : Chain :=
  ⟨⟨596319825682, 618475290624⟩, 36, [], 36⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596319825682 618475290624 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 252777 (mod 262144): B = 596376448786 (mod 618475290624), clock 36, endpoint 3362197538 + 3486784401 z. -/
def route1446 : Chain :=
  ⟨⟨596376448786, 618475290624⟩, 36, [], 36⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596376448786 618475290624 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 252792 (mod 262144): B = 596411838226 (mod 618475290624), clock 36, endpoint 1120799018 + 1162261467 z. -/
def route1447 : Chain :=
  ⟨⟨596411838226, 618475290624⟩, 36, [], 36⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596411838226 618475290624 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 253110 (mod 262144): B = 597162094354 (mod 618475290624), clock 36, endpoint 3366626780 + 3486784401 z. -/
def route1448 : Chain :=
  ⟨⟨597162094354, 618475290624⟩, 36, [], 36⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597162094354 618475290624 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 254017 (mod 262144): B = 599301975826 (mod 618475290624), clock 36, endpoint 3378690812 + 3486784401 z. -/
def route1449 : Chain :=
  ⟨⟨599301975826, 618475290624⟩, 36, [], 36⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599301975826 618475290624 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 254090 (mod 262144): B = 599474204434 (mod 618475290624), clock 36, endpoint 3379661786 + 3486784401 z. -/
def route1450 : Chain :=
  ⟨⟨599474204434, 618475290624⟩, 36, [], 36⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599474204434 618475290624 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 254318 (mod 262144): B = 600012123922 (mod 618475290624), clock 36, endpoint 125284979 + 129140163 z. -/
def route1451 : Chain :=
  ⟨⟨600012123922, 618475290624⟩, 36, [], 36⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600012123922 618475290624 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 254391 (mod 262144): B = 600184352530 (mod 618475290624), clock 36, endpoint 10150996184 + 10460353203 z. -/
def route1452 : Chain :=
  ⟨⟨600184352530, 618475290624⟩, 36, [], 36⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600184352530 618475290624 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 254522 (mod 262144): B = 600493420306 (mod 618475290624), clock 36, endpoint 1128469277 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨600493420306, 618475290624⟩, 36, [], 36⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600493420306 618475290624 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 254526 (mod 262144): B = 600502857490 (mod 618475290624), clock 36, endpoint 3385461035 + 3486784401 z. -/
def route1454 : Chain :=
  ⟨⟨600502857490, 618475290624⟩, 36, [], 36⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600502857490 618475290624 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 255004 (mod 262144): B = 601630600978 (mod 618475290624), clock 36, endpoint 1130606309 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨601630600978, 618475290624⟩, 36, [], 36⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601630600978 618475290624 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 255161 (mod 262144): B = 602001010450 (mod 618475290624), clock 36, endpoint 1131302396 + 1162261467 z. -/
def route1456 : Chain :=
  ⟨⟨602001010450, 618475290624⟩, 36, [], 36⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602001010450 618475290624 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 255182 (mod 262144): B = 602050555666 (mod 618475290624), clock 36, endpoint 377131835 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨602050555666, 618475290624⟩, 36, [], 36⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602050555666 618475290624 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 255502 (mod 262144): B = 602805530386 (mod 618475290624), clock 36, endpoint 1132814279 + 1162261467 z. -/
def route1458 : Chain :=
  ⟨⟨602805530386, 618475290624⟩, 36, [], 36⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602805530386 618475290624 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 255755 (mod 262144): B = 603402432274 (mod 618475290624), clock 36, endpoint 3401807996 + 3486784401 z. -/
def route1459 : Chain :=
  ⟨⟨603402432274, 618475290624⟩, 36, [], 36⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603402432274 618475290624 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 255774 (mod 262144): B = 603447258898 (mod 618475290624), clock 36, endpoint 3402060716 + 3486784401 z. -/
def route1460 : Chain :=
  ⟨⟨603447258898, 618475290624⟩, 36, [], 36⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603447258898 618475290624 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 255940 (mod 262144): B = 603838902034 (mod 618475290624), clock 36, endpoint 3404268686 + 3486784401 z. -/
def route1461 : Chain :=
  ⟨⟨603838902034, 618475290624⟩, 36, [], 36⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603838902034 618475290624 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 255996 (mod 262144): B = 603971022610 (mod 618475290624), clock 36, endpoint 3405013544 + 3486784401 z. -/
def route1462 : Chain :=
  ⟨⟨603971022610, 618475290624⟩, 36, [], 36⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603971022610 618475290624 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 256027 (mod 262144): B = 604044160786 (mod 618475290624), clock 36, endpoint 91946498618 + 94143178827 z. -/
def route1463 : Chain :=
  ⟨⟨604044160786, 618475290624⟩, 36, [], 36⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604044160786 618475290624 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 256065 (mod 262144): B = 604133814034 (mod 618475290624), clock 36, endpoint 10217793944 + 10460353203 z. -/
def route1464 : Chain :=
  ⟨⟨604133814034, 618475290624⟩, 36, [], 36⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604133814034 618475290624 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 256224 (mod 262144): B = 604508942098 (mod 618475290624), clock 36, endpoint 378671798 + 387420489 z. -/
def route1465 : Chain :=
  ⟨⟨604508942098, 618475290624⟩, 36, [], 36⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604508942098 618475290624 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 256574 (mod 262144): B = 605334695698 (mod 618475290624), clock 36, endpoint 10238104613 + 10460353203 z. -/
def route1466 : Chain :=
  ⟨⟨605334695698, 618475290624⟩, 36, [], 36⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605334695698 618475290624 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 256658 (mod 262144): B = 605532876562 (mod 618475290624), clock 36, endpoint 1137939608 + 1162261467 z. -/
def route1467 : Chain :=
  ⟨⟨605532876562, 618475290624⟩, 36, [], 36⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 605532876562 618475290624 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 256876 (mod 262144): B = 606047203090 (mod 618475290624), clock 36, endpoint 3416718449 + 3486784401 z. -/
def route1468 : Chain :=
  ⟨⟨606047203090, 618475290624⟩, 36, [], 36⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606047203090 618475290624 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 257378 (mod 262144): B = 607231569682 (mod 618475290624), clock 36, endpoint 10270186688 + 10460353203 z. -/
def route1469 : Chain :=
  ⟨⟨607231569682, 618475290624⟩, 36, [], 36⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607231569682 618475290624 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 257492 (mod 262144): B = 607500529426 (mod 618475290624), clock 36, endpoint 1141637294 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨607500529426, 618475290624⟩, 36, [], 36⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607500529426 618475290624 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 257500 (mod 262144): B = 607519403794 (mod 618475290624), clock 36, endpoint 1141672763 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨607519403794, 618475290624⟩, 36, [], 36⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607519403794 618475290624 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 257577 (mod 262144): B = 607701069586 (mod 618475290624), clock 36, endpoint 3426042467 + 3486784401 z. -/
def route1472 : Chain :=
  ⟨⟨607701069586, 618475290624⟩, 36, [], 36⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607701069586 618475290624 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 258025 (mod 262144): B = 608758034194 (mod 618475290624), clock 36, endpoint 92664035822 + 94143178827 z. -/
def route1473 : Chain :=
  ⟨⟨608758034194, 618475290624⟩, 36, [], 36⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608758034194 618475290624 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 258258 (mod 262144): B = 609307750162 (mod 618475290624), clock 36, endpoint 1145033489 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨609307750162, 618475290624⟩, 36, [], 36⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609307750162 618475290624 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 258712 (mod 262144): B = 610378870546 (mod 618475290624), clock 36, endpoint 382348793 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨610378870546, 618475290624⟩, 36, [], 36⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610378870546 618475290624 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 258807 (mod 262144): B = 610603003666 (mod 618475290624), clock 36, endpoint 3442402730 + 3486784401 z. -/
def route1476 : Chain :=
  ⟨⟨610603003666, 618475290624⟩, 36, [], 36⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610603003666 618475290624 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 258855 (mod 262144): B = 610716249874 (mod 618475290624), clock 36, endpoint 3443041181 + 3486784401 z. -/
def route1477 : Chain :=
  ⟨⟨610716249874, 618475290624⟩, 36, [], 36⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610716249874 618475290624 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 259146 (mod 262144): B = 611402805010 (mod 618475290624), clock 36, endpoint 1148970593 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨611402805010, 618475290624⟩, 36, [], 36⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611402805010 618475290624 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 259471 (mod 262144): B = 612169576210 (mod 618475290624), clock 36, endpoint 1150411538 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨612169576210, 618475290624⟩, 36, [], 36⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612169576210 618475290624 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 259537 (mod 262144): B = 612325289746 (mod 618475290624), clock 36, endpoint 31069012313 + 31381059609 z. -/
def route1480 : Chain :=
  ⟨⟨612325289746, 618475290624⟩, 36, [], 36⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612325289746 618475290624 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 259575 (mod 262144): B = 612414942994 (mod 618475290624), clock 36, endpoint 3452617919 + 3486784401 z. -/
def route1481 : Chain :=
  ⟨⟨612414942994, 618475290624⟩, 36, [], 36⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612414942994 618475290624 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 259692 (mod 262144): B = 612690980626 (mod 618475290624), clock 36, endpoint 383797127 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨612690980626, 618475290624⟩, 36, [], 36⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612690980626 618475290624 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 259720 (mod 262144): B = 612757040914 (mod 618475290624), clock 36, endpoint 1151515523 + 1162261467 z. -/
def route1483 : Chain :=
  ⟨⟨612757040914, 618475290624⟩, 36, [], 36⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612757040914 618475290624 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 259866 (mod 262144): B = 613101498130 (mod 618475290624), clock 36, endpoint 10369465553 + 10460353203 z. -/
def route1484 : Chain :=
  ⟨⟨613101498130, 618475290624⟩, 36, [], 36⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613101498130 618475290624 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 259963 (mod 262144): B = 613330349842 (mod 618475290624), clock 36, endpoint 3457778717 + 3486784401 z. -/
def route1485 : Chain :=
  ⟨⟨613330349842, 618475290624⟩, 36, [], 36⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613330349842 618475290624 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 260106 (mod 262144): B = 613667729170 (mod 618475290624), clock 36, endpoint 10379042291 + 10460353203 z. -/
def route1486 : Chain :=
  ⟨⟨613667729170, 618475290624⟩, 36, [], 36⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613667729170 618475290624 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 260145 (mod 262144): B = 613759741714 (mod 618475290624), clock 36, endpoint 1153399835 + 1162261467 z. -/
def route1487 : Chain :=
  ⟨⟨613759741714, 618475290624⟩, 36, [], 36⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613759741714 618475290624 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 260241 (mod 262144): B = 613986234130 (mod 618475290624), clock 36, endpoint 3461476403 + 3486784401 z. -/
def route1488 : Chain :=
  ⟨⟨613986234130, 618475290624⟩, 36, [], 36⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613986234130 618475290624 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 260344 (mod 262144): B = 614229241618 (mod 618475290624), clock 36, endpoint 3462846410 + 3486784401 z. -/
def route1489 : Chain :=
  ⟨⟨614229241618, 618475290624⟩, 36, [], 36⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614229241618 618475290624 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 260639 (mod 262144): B = 614925233938 (mod 618475290624), clock 36, endpoint 3466770212 + 3486784401 z. -/
def route1490 : Chain :=
  ⟨⟨614925233938, 618475290624⟩, 36, [], 36⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614925233938 618475290624 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 260686 (mod 262144): B = 615036120850 (mod 618475290624), clock 36, endpoint 385266152 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨615036120850, 618475290624⟩, 36, [], 36⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615036120850 618475290624 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 260962 (mod 262144): B = 615687286546 (mod 618475290624), clock 36, endpoint 3471066443 + 3486784401 z. -/
def route1492 : Chain :=
  ⟨⟨615687286546, 618475290624⟩, 36, [], 36⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615687286546 618475290624 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 261481 (mod 262144): B = 616911761170 (mod 618475290624), clock 36, endpoint 3477969677 + 3486784401 z. -/
def route1493 : Chain :=
  ⟨⟨616911761170, 618475290624⟩, 36, [], 36⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616911761170 618475290624 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 261728 (mod 262144): B = 617494507282 (mod 618475290624), clock 36, endpoint 386806115 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨617494507282, 618475290624⟩, 36, [], 36⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617494507282 618475290624 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 261852 (mod 262144): B = 617787059986 (mod 618475290624), clock 36, endpoint 3482904359 + 3486784401 z. -/
def route1495 : Chain :=
  ⟨⟨617787059986, 618475290624⟩, 36, [], 36⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617787059986 618475290624 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 261959 (mod 262144): B = 618039504658 (mod 618475290624), clock 36, endpoint 1161442523 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨618039504658, 618475290624⟩, 36, [], 36⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618039504658 618475290624 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 261967 (mod 262144): B = 618058379026 (mod 618475290624), clock 36, endpoint 1161477992 + 1162261467 z. -/
def route1497 : Chain :=
  ⟨⟨618058379026, 618475290624⟩, 36, [], 36⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618058379026 618475290624 :=
  path (face J) hinv route1497 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Depth18
