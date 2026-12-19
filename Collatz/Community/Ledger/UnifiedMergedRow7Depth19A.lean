import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depth 19 part A: 1745 of 3490 merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
Depth <= 18 merged classes were formalized separately
(through UnifiedMergedRow7Depth18 n-eb64bc5631); these are minimal
equal-clock merged classes at depth 19, excluding largest subclasses,
split in two files only to stay under the upload size limit:
n = 74, 209, 338, 452, 467, 881, 1019, 1197, 1387, 1410, 1552, 1556, 1671, 1728, 1923, 2037, 2042, 2317, 2422, 2479, 2503, 2922, 2941, 3122, 3293, 4021, 4087, 4467, 4666, 4680, 4722, 4889, 4901, 4958, 4982, 5348, 5419, 5629, 5813, 5995, 6066, 6138, 6290, 6461, 6994, 7018, 7608, 7628, 8117, 8312, 8440, 8514, 8638, 8676, 8702, 8797, 8978, 8997, 9329, 9434, 9582, 9648, 9701, 9823, 9858, 9950, 10328, 10490, 10609, 10833, 11320, 11504, 11635, 11642, 11756, 11989, 12355, 12443, 12641, 12666, 12805, 12917, 12931, 13074, 13401, 13785, 13979, 14138, 14263, 14305, 14395, 14563, 14645, 14701, 14791, 14914, 14934, 14967, 15585, 15631, 15688, 15928, 16056, 16098, 16375, 16427, 16656, 17074, 17647, 17961, 18354, 18449, 18749, 18811, 18925, 18930, 19002, 19310, 19338, 19410, 19477, 19646, 19722, 20254, 20644, 20728, 20939, 21074, 21101, 21253, 21272, 21573, 21651, 21652, 21736, 22383, 22407, 22650, 22700, 22883, 22902, 22907, 23026, 23232, 23344, 23368, 23405, 23573, 23584, 23676, 23687, 24457, 24626, 24786, 24964, 25256, 25418, 25439, 25583, 25932, 26050, 26210, 26286, 26341, 26365, 26608, 26903, 27298, 27326, 27645, 27883, 27894, 27987, 28320, 28377, 28549, 28591, 28954, 29233, 29429, 29573, 29624, 29762, 29854, 30183, 30308, 30390, 30417, 30520, 30656, 30737, 30861, 30999, 31003, 31045, 31056, 31170, 31205, 31317, 31520, 31627, 31698, 31855, 32129, 32287, 32344, 32392, 33377, 33525, 33571, 33739, 33850, 34167, 34279, 34314, 34352, 34410, 34512, 34536, 34605, 34695, 34814, 34957, 35313, 35478, 35592, 35706, 35827, 36021, 36269, 36389, 36579, 36625, 36796, 37320, 37792, 37835, 38087, 38125, 38160, 38168, 38281, 38296, 38559, 38653, 39166, 39232, 39233, 39356, 39385, 39512, 39557, 39581, 39711, 39790, 39806, 40241, 40275, 40331, 40813, 40978, 41157, 41278, 41544, 41548, 41579, 41700, 41773, 41788, 41874, 41995, 42045, 42226, 42287, 42550, 42907, 43156, 43679, 43736, 43824, 44154, 44190, 44418, 44431, 44446, 44649, 44728, 44909, 45137, 45315, 45322, 45343, 45449, 45467, 45487, 45502, 45665, 45789, 46098, 46434, 46524, 46555, 46650, 46726, 46971, 47272, 47320, 47599, 47763, 48112, 48153, 48224, 48451, 48510, 48786, 48816, 49178, 49723, 49885, 49927, 49961, 50050, 50098, 50136, 50241, 50283, 50294, 50315, 50584, 50738, 50757, 50865, 50949, 51282, 51443, 51481, 51485, 51652, 51679, 51683, 52244, 52503, 52556, 52613, 52628, 52829, 52882, 53209, 53422, 53536, 53594, 53643, 53754, 53885, 54107, 54218, 54389, 54440, 54485, 54555, 54808, 55112, 55188, 55274, 55393, 55610, 55733, 55898, 55906, 56085, 56350, 56426, 56461, 56602, 56621, 56759, 56799, 57054, 57182, 57196, 57253, 57731, 57772, 57786, 58010, 58405, 58463, 58664, 58823, 59070, 59146, 59531, 59704, 59913, 60018, 60062, 60236, 60377, 60419, 60586, 60698, 60855, 61061, 61106, 61659, 62115, 62191, 62215, 62356, 62451, 62555, 62691, 62781, 62787, 63671, 63837, 64327, 64470, 64559, 64670, 64760, 64798, 65117, 65398, 65505, 65666, 65693, 66002, 66173, 66314, 66436, 66777, 67096, 67112, 67434, 67556, 67629, 67667, 67683, 67691, 67776, 68128, 68219, 68244, 68285, 68410, 68770, 69413, 69470, 69665, 69751, 69789, 70014, 70131, 70328, 70994, 71111, 71125, 71389, 71396, 71400, 71611, 71787, 72086, 72110, 72200, 72315, 72659, 72714, 72813, 72999, 73128, 73199, 73275, 73660, 73709, 73880, 74017, 74061, 74084, 74160, 74325, 74421, 74594, 74660, 74693, 74769, 74936, 75069, 75178, 75400, 75618, 75637, 75970, 75989, 76068, 76082, 76247, 76376, 76387, 76663, 77048, 77071, 77128, 77161, 77635, 77676, 77698, 77914, 77933, 78362, 78366, 78412, 78568, 78615, 78632, 78727, 79136, 79262, 79798, 79922, 80097, 80490, 80621, 80720, 80759, 80892, 80946, 81057, 81086, 81316, 81363, 81705, 81755, 81929, 82019, 82119, 82469, 82514, 82562, 82573, 82595, 82685, 83125, 83147, 83254, 83266, 83487, 83698, 83962, 84017, 84019, 84083, 84140, 84290, 84296, 84346, 84505, 84593, 84717, 84763, 84980, 85035, 85295, 85317, 85416, 85781, 85906, 85941, 86077, 86325, 86548, 86852, 86853, 86902, 86910, 86995, 87023, 87038, 87057, 87067, 87243, 87435, 87642, 87908, 87940, 87974, 88254, 88299, 88307, 88520, 88622, 88759, 88938, 88945, 88989, 88993, 89050, 89364, 89471, 89492, 89607, 89735, 89739, 90092, 90232, 90282, 90286, 90335, 90435, 90690, 90898, 90917, 91015, 91175, 91256, 91304, 91308, 91657, 91756, 91866, 91980, 91999, 92104, 92478, 92624, 92717, 92732, 92903, 92950, 92960, 93470, 93562, 93565, 93693, 93993, 94191, 94248, 94407, 94564, 94616, 94897, 94916, 94920, 94973, 95025, 95362, 95672, 95706, 96043, 96062, 96341, 96448, 96854, 96861, 96918, 96966, 97026, 97032, 97412, 97454, 97490, 97501, 98244, 98365, 98512, 98764, 98875, 98878, 98897, 99002, 99098, 99155, 99326, 99391, 99930, 99972, 99987, 100128, 100338, 100498, 100591, 100705, 100850, 101253, 101476, 101875, 102164, 102336, 102380, 102499, 102627, 102855, 102960, 103131, 103224, 103259, 103550, 103588, 103921, 103945, 103959, 104086, 104135, 104188, 104250, 104420, 104549, 104827, 104882, 105020, 105256, 105493, 105515, 105852, 105959, 106010, 106528, 106781, 106813, 106904, 106927, 107132, 107140, 107311, 107475, 107799, 107812, 107869, 107917, 107922, 108093, 108446, 108471, 108655, 108792, 108823, 109083, 109102, 109451, 109473, 109570, 109803, 109996, 110106, 110339, 110361, 110469, 111060, 111418, 111747, 111757, 112275, 112429, 112528, 112613, 112781, 112848, 113027, 113028, 113083, 113172, 113502, 113783, 113911, 113996, 114201, 114435, 114592, 114619, 114834, 115265, 115410, 115445, 115533, 115838, 115876, 115890, 116511, 116913, 117264, 117432, 117498, 117741, 117912, 118801, 118849, 118873, 118939, 119070, 119568, 119755, 119762, 119891, 120088, 120272, 120847, 120865, 120962, 121112, 121157, 121160, 121164, 121171, 121385, 121528, 121915, 121941, 121964, 122048, 122067, 122284, 122480, 122622, 122733, 122759, 122807, 122845, 123163, 123678, 123891, 124368, 124379, 124810, 124843, 124924, 125072, 125118, 125378, 125790, 126063, 126266, 126656, 126675, 126685, 126717, 126785, 126968, 127216, 127272, 127346, 127362, 127450, 127709, 128100, 128127, 128139, 128172, 128233, 128325, 128375, 128578, 128801, 128839, 128954, 129325, 129429, 129435, 129448, 129462, 129520, 129857, 130200, 130461, 130656, 130671, 130706, 130884, 130933, 131059, 131112, 131268, 131337, 131427, 131867, 132000, 132179, 132333, 132412, 132797, 132911, 133592, 133729, 133767, 133834, 133934, 133957, 134276, 134280, 134523, 134629, 134671, 134740, 134818, 135024, 135283, 135314, 135765, 135780, 135793, 135799, 136608, 136650, 136684, 136835, 136840, 136843, 137019, 137034, 137212, 137274, 137725, 138280, 138346, 138499, 138648, 138679, 138772, 138862, 138867, 138974, 139028, 139272, 139345, 139704, 139738, 139757, 139809, 139928, 139998, 140154, 140176, 140306, 140325, 140490, 140498, 141061, 141264, 141327, 141366, 141584, 141589, 141683, 142032, 142125, 142133, 142307, 142466, 142618, 142711, 142933, 143199, 143268, 143287, 143358, 143715, 143729, 143786, 143789, 144008, 144103, 144272, 144357, 144391, 144414, 144690, 144737, 144770, 144961, 145121, 145765, 145769, 145861, 146018, 146669, 146735, 146768, 146929, 146940, 147101, 147225, 147226, 147250, 147254, 147331, 147445, 147613, 147794, 148239, 148349, 148705, 149136, 149451, 149611, 149746, 149928, 149937, 149986, 150128, 150480, 150617, 150760, 150970, 151312, 151536, 151645, 151966, 152218, 152596, 152720, 152773, 153681, 153903, 154224, 154235, 154243, 154629, 154722, 154737, 154741, 154856, 155270, 155646, 155739, 155970, 156165, 156265, 156307, 156333, 156554, 156645, 156843, 156869, 156886, 156888, 157052, 157061, 157124, 157397, 157534, 157956, 157983, 158028, 158235, 158339, 158520, 158552, 158583, 159088, 159380, 159832, 159840, 159961, 160210, 160964, 161264, 161270, 161507, 161590, 161605, 161857, 162282, 162362, 162370, 162541, 162653, 162672, 162842, 162869, 163077, 163191, 163600, 163633, 163873, 164261, 164651, 164686, 165170, 165186, 165691, 165898, 166006, 166074, 166174, 166316, 166554, 166632, 166654, 166696, 167130, 167149, 167273, 167524, 167558, 167725, 167877, 167923, 168310, 168595, 168609, 168830, 168868, 169014, 169144, 169152, 169163, 169171, 169854, 170037, 170270, 170734, 171144, 171571, 171625, 171644, 171809, 171980, 172035, 172122, 172141, 172234, 172314, 172462, 172480, 172567, 172658, 172666, 172856, 173110, 173167, 173248, 173267, 173552, 173585, 173642, 173814, 173864, 173904, 174109, 174161, 174171, 174441, 174546, 174612, 174641, 174645, 174760, 174817, 174863, 174889, 175127, 175170, 175488, 175497, 175710, 175717, 175893, 176137, 176211, 176525, 176527, 176572, 177082, 177178, 177543, 177624, 177723, 178081, 178095, 178119, 178171, 178376, 178399, 178604, 178801, 178871, 178942, 179066, 179085, 179104, 179189, 179203, 179398, 179413, 179487, 179675, 180079, 180114, 180738, 180826, 181059, 181501, 181581, 182074, 182077, 182107, 182334, 182471, 182519, 182543, 182576, 182672, 182829, 183147, 183480, 184037, 184056, 184113, 184498, 184522, 184597, 184841, 185079, 185355, 185392, 185518, 185776, 186016, 186073, 186429, 186458, 186463, 186737, 187034, 187162, 187196, 187219, 187390, 187575, 187586, 187746, 187762, 187907, 188423, 188446, 188499, 188513, 188551, 188670, 188918, 188959, 189105, 189141, 189229, 189232, 189239, 189540, 189573, 189791, 189912, 190006, 190216, 190326, 190331, 190425, 190444, 190473, 190657, 190690, 190774, 191363, 191453, 191477, 191519, 191533, 191570, 191682, 191713, 191874, 191953, 192010, 192026, 192059, 192252, 192381, 192509, 192562, 192624, 193014, 193047, 193711, 193775, 193825, 193988, 193989, 194013, 194178, 194488, 194771, 195026, 195506, 195510, 195973, 196049, 196355, 196362, 196509, 196704, 196708, 196772, 196932, 197005, 197091, 197447, 197635, 197637, 197733, 197878, 198446, 198474, 198618, 198687, 198889, 198970, 198981, 199051, 199173, 199222, 199298, 199352, 199640, 199712, 199743, 200054, 200339, 200597, 200932, 201355, 201405, 201429, 201462, 201672, 201845, 202504, 202514, 202999, 203336, 203483, 203758, 203960, 204003, 204164, 204575, 204616, 204719, 204731, 204978, 204983, 205630, 205955, 206147, 206288, 206610, 206938, 206992, 207262, 207294, 207342, 207666, 207991, 208099, 208369, 208417, 208574, 208582, 208753, 208788, 208941, 209079, 209266, 209380, 209605, 209752, 210348, 210439, 210487, 210682, 210728, 210785, 210953, 211611, 211770, 211914, 211933, 211949, 212004, 212342, 212399, 212818, 212837, 213037, 213227, 213435, 213539, 213912, 214287, 214397, 214449, 214583, 215099, 215396, 216914, 216944, 217018, 217886, 218264, 218407, 218515, 218599, 218779, 218869, 218885, 219202, 219354, 219421, 219425, 219792, 219887, 220201, 220243, 220299, 220439, 220634, 220864, 220883, 220900, 220976, 221160, 221530, 221588, 221598, 221722, 222235, 222292, 222384, 222408, 222431, 222613, 222646, 222815, 223297, 223345, 223441, 223738, 223845, 223850, 223941, 224230, 224239, 224344, 224397, 224635, 224879, 225139, 225276, 225304, 225717, 225823, 225824, 225829, 225848, 226051, 226138, 226192, 226218, 226344, 226351, 226366, 226747, 227501, 227684, 228264, 228363, 228677, 228821, 228837, 229170, 229319, 229744, 229782, 229896, 230027, 230176, 230575, 230610, 230800, 230816, 230860, 230892, 231076, 231228, 231251, 231261, 231414, 231521, 231642, 231835, 232222, 232247, 232484, 232596, 232798, 233192, 233240, 233249, 233264, 233277, 233339, 233531, 233572, 233583, 233925, 234134, 234349, 234353, 234466, 234525, 234696, 235200, 235256, 235456, 235543, 235792, 235984, 236144, 236163, 236205, 236284, 236303, 236516, 236668, 237255, 237370, 237541, 238297, 238445, 238648, 238654, 238789, 239272, 239325, 239501, 239520, 239563, 239684, 239786, 239881, 240103, 240204, 240252, 240417, 240455, 240714, 240752, 240941, 241123, 241213, 241251, 241274, 241467, 241484, 242269, 243173, 243230, 243249, 243253, 243402, 243463, 243471, 243737, 244143, 244234, 244267, 244305, 244413, 244418, 244424, 244496, 244800, 244952, 245097, 245228, 245289, 245446, 245457, 245495, 245584, 245744, 246061, 246227, 246563, 246817, 247083, 247216, 247421, 247524, 248094, 248177, 248263, 248382, 248435, 248671, 248725, 248802, 249339, 249503, 249617, 249788, 250067, 250099, 250128, 250147, 250585, 250587, 250923, 251072, 251091, 251379, 251589, 251741, 251812, 252078, 252169, 252185, 252221, 252474, 252511, 252702, 253153, 253244, 253537, 253538, 253572, 253717, 253720, 253890, 254107, 254200, 254277, 254315, 254429, 254448, 254536, 254881, 255030, 255087, 255345, 255387, 255466, 255680, 255715, 255734, 255888, 256029, 256122, 256465, 256522, 256617, 256698, 256722, 257047, 257051, 257159, 257316, 257445, 258181, 258452, 258494, 258754, 258874, 258953, 259086, 259253, 259346, 259368, 260080, 260539, 260656, 260818, 261005, 261024, 261117, 261178, 261227, 261429, 261579, 261745, 261974, 262135, 262159, 262426, 262654, 262697, 262778, 263096, 263139, 263428, 263563, 263653, 263705, 263781, 264100, 264114, 264138, 264209, 264757, 265112, 265132, 265170, 265323, 265418, 265424, 265620, 265708, 265840, 266159, 266322, 266357, 266364, 266372, 266410, 266793, 266999, 267006, 267054, 267073, 267130, 267319, 267346, 267724, 268167, 268534, 268634, 268818, 269109, 269128, 269171, 269521, 269540, 269946, 270051, 270272, 270311, 270608, 270736 (mod 524288).
Arms `B` and `9B-1` meet at equal clock 32, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. All 3490 classes together are
3490/524288 of row parameter, pairwise disjoint, disjoint from
depth <= 18 classes and from mali's largest paid row-7 class
`n = 28 (mod 64)`; the 59 further depth-19 minimal
classes n = 7772, 29788, 31964, 33628, 40796, 52444, 53276, 57372, 69148, 69212, 76380, 77276, 113244, 123676, 128860, 130780, 135708, 141788, 161884, 186908, 195420, 206812, 210396, 218332, 221404, 236508, 246620, 253404, 289884, 292380, 293212, 294940, 302108, 314844, 326236, 329244, 352092, 355932, 358620, 372444, 379100, 386012, 388956, 412636, 420316, 448540, 452060, 461340, 474076, 481244, 485468, 493916, 498204, 499932, 505372, 505436, 512220, 518108, 521052 (mod 524288) are largest subclasses and were
excluded. Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7Depth19A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 74 (mod 524288): B = 5512978 (mod 38654705664), clock 32, endpoint 165764 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨5512978, 38654705664⟩, 32, [], 32⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5512978 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 209 (mod 524288): B = 15466258 (mod 38654705664), clock 32, endpoint 1395110 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨15466258, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15466258 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 338 (mod 524288): B = 24977170 (mod 38654705664), clock 32, endpoint 2253026 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨24977170, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24977170 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 452 (mod 524288): B = 33382162 (mod 38654705664), clock 32, endpoint 334577 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨33382162, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33382162 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 467 (mod 524288): B = 34488082 (mod 38654705664), clock 32, endpoint 1036982 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨34488082, 38654705664⟩, 32, [], 32⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34488082 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 881 (mod 524288): B = 65011474 (mod 38654705664), clock 32, endpoint 5864258 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨65011474, 38654705664⟩, 32, [], 32⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65011474 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1019 (mod 524288): B = 75185938 (mod 38654705664), clock 32, endpoint 2260676 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨75185938, 38654705664⟩, 32, [], 32⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75185938 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1197 (mod 524288): B = 88309522 (mod 38654705664), clock 32, endpoint 23897450 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨88309522, 38654705664⟩, 32, [], 32⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88309522 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1387 (mod 524288): B = 102317842 (mod 38654705664), clock 32, endpoint 3076472 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨102317842, 38654705664⟩, 32, [], 32⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102317842 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1410 (mod 524288): B = 104013586 (mod 38654705664), clock 32, endpoint 9382376 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨104013586, 38654705664⟩, 32, [], 32⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104013586 38654705664 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1552 (mod 524288): B = 114482962 (mod 38654705664), clock 32, endpoint 3442250 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨114482962, 38654705664⟩, 32, [], 32⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114482962 38654705664 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1556 (mod 524288): B = 114777874 (mod 38654705664), clock 32, endpoint 1150373 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨114777874, 38654705664⟩, 32, [], 32⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114777874 38654705664 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1671 (mod 524288): B = 123256594 (mod 38654705664), clock 32, endpoint 100063451 + 31381059609 z. -/
def route12 : Chain :=
  ⟨⟨123256594, 38654705664⟩, 32, [], 32⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123256594 38654705664 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1728 (mod 524288): B = 127459090 (mod 38654705664), clock 32, endpoint 11497241 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨127459090, 38654705664⟩, 32, [], 32⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127459090 38654705664 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1923 (mod 524288): B = 141836050 (mod 38654705664), clock 32, endpoint 4264697 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨141836050, 38654705664⟩, 32, [], 32⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141836050 38654705664 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2037 (mod 524288): B = 150241042 (mod 38654705664), clock 32, endpoint 4517417 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨150241042, 38654705664⟩, 32, [], 32⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150241042 38654705664 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2042 (mod 524288): B = 150609682 (mod 38654705664), clock 32, endpoint 13585502 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨150609682, 38654705664⟩, 32, [], 32⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150609682 38654705664 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2317 (mod 524288): B = 170884882 (mod 38654705664), clock 32, endpoint 1712711 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨170884882, 38654705664⟩, 32, [], 32⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170884882 38654705664 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2422 (mod 524288): B = 178626322 (mod 38654705664), clock 32, endpoint 1790300 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨178626322, 38654705664⟩, 32, [], 32⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178626322 38654705664 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2479 (mod 524288): B = 182828818 (mod 38654705664), clock 32, endpoint 1832420 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨182828818, 38654705664⟩, 32, [], 32⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182828818 38654705664 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2503 (mod 524288): B = 184598290 (mod 38654705664), clock 32, endpoint 5550464 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨184598290, 38654705664⟩, 32, [], 32⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184598290 38654705664 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2922 (mod 524288): B = 215490322 (mod 38654705664), clock 32, endpoint 6479318 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨215490322, 38654705664⟩, 32, [], 32⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215490322 38654705664 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2941 (mod 524288): B = 216891154 (mod 38654705664), clock 32, endpoint 6521438 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨216891154, 38654705664⟩, 32, [], 32⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216891154 38654705664 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3122 (mod 524288): B = 230235922 (mod 38654705664), clock 32, endpoint 62304167 + 10460353203 z. -/
def route23 : Chain :=
  ⟨⟨230235922, 38654705664⟩, 32, [], 32⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230235922 38654705664 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3293 (mod 524288): B = 242843410 (mod 38654705664), clock 32, endpoint 7301765 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨242843410, 38654705664⟩, 32, [], 32⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242843410 38654705664 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4021 (mod 524288): B = 296517394 (mod 38654705664), clock 32, endpoint 26746868 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨296517394, 38654705664⟩, 32, [], 32⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296517394 38654705664 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4087 (mod 524288): B = 301383442 (mod 38654705664), clock 32, endpoint 3020645 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨301383442, 38654705664⟩, 32, [], 32⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301383442 38654705664 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4467 (mod 524288): B = 329400082 (mod 38654705664), clock 32, endpoint 3301445 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨329400082, 38654705664⟩, 32, [], 32⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329400082 38654705664 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4666 (mod 524288): B = 344071954 (mod 38654705664), clock 32, endpoint 31036448 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨344071954, 38654705664⟩, 32, [], 32⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344071954 38654705664 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4680 (mod 524288): B = 345104146 (mod 38654705664), clock 32, endpoint 1152947 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨345104146, 38654705664⟩, 32, [], 32⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345104146 38654705664 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4722 (mod 524288): B = 348200722 (mod 38654705664), clock 32, endpoint 31408877 + 3486784401 z. -/
def route30 : Chain :=
  ⟨⟨348200722, 38654705664⟩, 32, [], 32⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348200722 38654705664 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4889 (mod 524288): B = 360513298 (mod 38654705664), clock 32, endpoint 1204427 + 129140163 z. -/
def route31 : Chain :=
  ⟨⟨360513298, 38654705664⟩, 32, [], 32⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360513298 38654705664 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4901 (mod 524288): B = 361398034 (mod 38654705664), clock 32, endpoint 10866440 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨361398034, 38654705664⟩, 32, [], 32⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361398034 38654705664 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4958 (mod 524288): B = 365600530 (mod 38654705664), clock 32, endpoint 10992800 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨365600530, 38654705664⟩, 32, [], 32⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365600530 38654705664 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4982 (mod 524288): B = 367370002 (mod 38654705664), clock 32, endpoint 33138011 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨367370002, 38654705664⟩, 32, [], 32⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367370002 38654705664 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5348 (mod 524288): B = 394354450 (mod 38654705664), clock 32, endpoint 106716305 + 10460353203 z. -/
def route35 : Chain :=
  ⟨⟨394354450, 38654705664⟩, 32, [], 32⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394354450 38654705664 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5419 (mod 524288): B = 399589138 (mod 38654705664), clock 32, endpoint 4004921 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨399589138, 38654705664⟩, 32, [], 32⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399589138 38654705664 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5629 (mod 524288): B = 415072018 (mod 38654705664), clock 32, endpoint 336968039 + 31381059609 z. -/
def route37 : Chain :=
  ⟨⟨415072018, 38654705664⟩, 32, [], 32⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415072018 38654705664 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5813 (mod 524288): B = 428637970 (mod 38654705664), clock 32, endpoint 38664587 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨428637970, 38654705664⟩, 32, [], 32⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428637970 38654705664 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5995 (mod 524288): B = 442056466 (mod 38654705664), clock 32, endpoint 13291661 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨442056466, 38654705664⟩, 32, [], 32⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442056466 38654705664 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6066 (mod 524288): B = 447291154 (mod 38654705664), clock 32, endpoint 4483019 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨447291154, 38654705664⟩, 32, [], 32⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447291154 38654705664 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6138 (mod 524288): B = 452599570 (mod 38654705664), clock 32, endpoint 122478014 + 10460353203 z. -/
def route41 : Chain :=
  ⟨⟨452599570, 38654705664⟩, 32, [], 32⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452599570 38654705664 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6290 (mod 524288): B = 463806226 (mod 38654705664), clock 32, endpoint 13945628 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨463806226, 38654705664⟩, 32, [], 32⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463806226 38654705664 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6461 (mod 524288): B = 476413714 (mod 38654705664), clock 32, endpoint 14324708 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨476413714, 38654705664⟩, 32, [], 32⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476413714 38654705664 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6994 (mod 524288): B = 515710738 (mod 38654705664), clock 32, endpoint 15506282 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨515710738, 38654705664⟩, 32, [], 32⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515710738 38654705664 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7018 (mod 524288): B = 517480210 (mod 38654705664), clock 32, endpoint 46678457 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨517480210, 38654705664⟩, 32, [], 32⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517480210 38654705664 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7608 (mod 524288): B = 560979730 (mod 38654705664), clock 32, endpoint 455420333 + 31381059609 z. -/
def route46 : Chain :=
  ⟨⟨560979730, 38654705664⟩, 32, [], 32⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 560979730 38654705664 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7628 (mod 524288): B = 562454290 (mod 38654705664), clock 32, endpoint 1879085 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨562454290, 38654705664⟩, 32, [], 32⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562454290 38654705664 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 8117 (mod 524288): B = 598507282 (mod 38654705664), clock 32, endpoint 161962112 + 10460353203 z. -/
def route48 : Chain :=
  ⟨⟨598507282, 38654705664⟩, 32, [], 32⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598507282 38654705664 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 8312 (mod 524288): B = 612884242 (mod 38654705664), clock 32, endpoint 55284221 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨612884242, 38654705664⟩, 32, [], 32⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612884242 38654705664 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 8440 (mod 524288): B = 622321426 (mod 38654705664), clock 32, endpoint 18711830 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨622321426, 38654705664⟩, 32, [], 32⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622321426 38654705664 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 8514 (mod 524288): B = 627777298 (mod 38654705664), clock 32, endpoint 56627624 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨627777298, 38654705664⟩, 32, [], 32⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627777298 38654705664 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 8638 (mod 524288): B = 636919570 (mod 38654705664), clock 32, endpoint 2127863 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨636919570, 38654705664⟩, 32, [], 32⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636919570 38654705664 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8676 (mod 524288): B = 639721234 (mod 38654705664), clock 32, endpoint 2137223 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨639721234, 38654705664⟩, 32, [], 32⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639721234 38654705664 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8702 (mod 524288): B = 641638162 (mod 38654705664), clock 32, endpoint 57877922 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨641638162, 38654705664⟩, 32, [], 32⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641638162 38654705664 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8797 (mod 524288): B = 648642322 (mod 38654705664), clock 32, endpoint 58509722 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨648642322, 38654705664⟩, 32, [], 32⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 648642322 38654705664 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 8978 (mod 524288): B = 661987090 (mod 38654705664), clock 32, endpoint 59713463 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨661987090, 38654705664⟩, 32, [], 32⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661987090 38654705664 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 8997 (mod 524288): B = 663387922 (mod 38654705664), clock 32, endpoint 59839823 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨663387922, 38654705664⟩, 32, [], 32⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 663387922 38654705664 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 9329 (mod 524288): B = 687865618 (mod 38654705664), clock 32, endpoint 6894200 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨687865618, 38654705664⟩, 32, [], 32⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687865618 38654705664 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 9434 (mod 524288): B = 695607058 (mod 38654705664), clock 32, endpoint 6971789 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨695607058, 38654705664⟩, 32, [], 32⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695607058 38654705664 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 9582 (mod 524288): B = 706518802 (mod 38654705664), clock 32, endpoint 21243458 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨706518802, 38654705664⟩, 32, [], 32⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 706518802 38654705664 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 9648 (mod 524288): B = 711384850 (mod 38654705664), clock 32, endpoint 21389771 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨711384850, 38654705664⟩, 32, [], 32⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711384850 38654705664 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 9701 (mod 524288): B = 715292434 (mod 38654705664), clock 32, endpoint 64521785 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨715292434, 38654705664⟩, 32, [], 32⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715292434 38654705664 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 9823 (mod 524288): B = 724287250 (mod 38654705664), clock 32, endpoint 7259240 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨724287250, 38654705664⟩, 32, [], 32⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724287250 38654705664 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 9858 (mod 524288): B = 726867730 (mod 38654705664), clock 32, endpoint 21855305 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨726867730, 38654705664⟩, 32, [], 32⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726867730 38654705664 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 9950 (mod 524288): B = 733650706 (mod 38654705664), clock 32, endpoint 22059254 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨733650706, 38654705664⟩, 32, [], 32⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733650706 38654705664 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 10328 (mod 524288): B = 761519890 (mod 38654705664), clock 32, endpoint 7632407 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨761519890, 38654705664⟩, 32, [], 32⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761519890 38654705664 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 10490 (mod 524288): B = 773463826 (mod 38654705664), clock 32, endpoint 7752116 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨773463826, 38654705664⟩, 32, [], 32⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773463826 38654705664 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 10609 (mod 524288): B = 782237458 (mod 38654705664), clock 32, endpoint 23520152 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨782237458, 38654705664⟩, 32, [], 32⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782237458 38654705664 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 10833 (mod 524288): B = 798752530 (mod 38654705664), clock 32, endpoint 72050168 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨798752530, 38654705664⟩, 32, [], 32⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798752530 38654705664 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 11320 (mod 524288): B = 834658066 (mod 38654705664), clock 32, endpoint 25096322 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨834658066, 38654705664⟩, 32, [], 32⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834658066 38654705664 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 11504 (mod 524288): B = 848224018 (mod 38654705664), clock 32, endpoint 25504220 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨848224018, 38654705664⟩, 32, [], 32⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 848224018 38654705664 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 11635 (mod 524288): B = 857882386 (mod 38654705664), clock 32, endpoint 2866070 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨857882386, 38654705664⟩, 32, [], 32⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857882386 38654705664 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 11642 (mod 524288): B = 858398482 (mod 38654705664), clock 32, endpoint 77430431 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨858398482, 38654705664⟩, 32, [], 32⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858398482 38654705664 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 11756 (mod 524288): B = 866803474 (mod 38654705664), clock 32, endpoint 78188591 + 3486784401 z. -/
def route74 : Chain :=
  ⟨⟨866803474, 38654705664⟩, 32, [], 32⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 866803474 38654705664 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 11989 (mod 524288): B = 883982098 (mod 38654705664), clock 32, endpoint 26579387 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨883982098, 38654705664⟩, 32, [], 32⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883982098 38654705664 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 12355 (mod 524288): B = 910966546 (mod 38654705664), clock 32, endpoint 9130250 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨910966546, 38654705664⟩, 32, [], 32⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910966546 38654705664 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 12443 (mod 524288): B = 917454610 (mod 38654705664), clock 32, endpoint 2234452250 + 94143178827 z. -/
def route77 : Chain :=
  ⟨⟨917454610, 38654705664⟩, 32, [], 32⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917454610 38654705664 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 12641 (mod 524288): B = 932052754 (mod 38654705664), clock 32, endpoint 756668648 + 31381059609 z. -/
def route78 : Chain :=
  ⟨⟨932052754, 38654705664⟩, 32, [], 32⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932052754 38654705664 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 12666 (mod 524288): B = 933895954 (mod 38654705664), clock 32, endpoint 252721667 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨933895954, 38654705664⟩, 32, [], 32⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933895954 38654705664 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 12805 (mod 524288): B = 944144146 (mod 38654705664), clock 32, endpoint 85164977 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨944144146, 38654705664⟩, 32, [], 32⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944144146 38654705664 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 12917 (mod 524288): B = 952401682 (mod 38654705664), clock 32, endpoint 85909835 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨952401682, 38654705664⟩, 32, [], 32⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952401682 38654705664 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 12931 (mod 524288): B = 953433874 (mod 38654705664), clock 32, endpoint 28667648 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨953433874, 38654705664⟩, 32, [], 32⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953433874 38654705664 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 13074 (mod 524288): B = 963976978 (mod 38654705664), clock 32, endpoint 260861897 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨963976978, 38654705664⟩, 32, [], 32⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963976978 38654705664 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 13401 (mod 524288): B = 988086034 (mod 38654705664), clock 32, endpoint 9903188 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨988086034, 38654705664⟩, 32, [], 32⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988086034 38654705664 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 13785 (mod 524288): B = 1016397586 (mod 38654705664), clock 32, endpoint 3395648 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨1016397586, 38654705664⟩, 32, [], 32⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016397586 38654705664 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 13979 (mod 524288): B = 1030700818 (mod 38654705664), clock 32, endpoint 278918039 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨1030700818, 38654705664⟩, 32, [], 32⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030700818 38654705664 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 14138 (mod 524288): B = 1042423570 (mod 38654705664), clock 32, endpoint 94030112 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨1042423570, 38654705664⟩, 32, [], 32⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042423570 38654705664 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 14263 (mod 524288): B = 1051639570 (mod 38654705664), clock 32, endpoint 31620476 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨1051639570, 38654705664⟩, 32, [], 32⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1051639570 38654705664 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 14305 (mod 524288): B = 1054736146 (mod 38654705664), clock 32, endpoint 10571195 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨1054736146, 38654705664⟩, 32, [], 32⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054736146 38654705664 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 14395 (mod 524288): B = 1061371666 (mod 38654705664), clock 32, endpoint 861653639 + 31381059609 z. -/
def route90 : Chain :=
  ⟨⟨1061371666, 38654705664⟩, 32, [], 32⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061371666 38654705664 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 14563 (mod 524288): B = 1073757970 (mod 38654705664), clock 32, endpoint 871709222 + 31381059609 z. -/
def route91 : Chain :=
  ⟨⟨1073757970, 38654705664⟩, 32, [], 32⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073757970 38654705664 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 14645 (mod 524288): B = 1079803666 (mod 38654705664), clock 32, endpoint 292205765 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨1079803666, 38654705664⟩, 32, [], 32⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079803666 38654705664 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 14701 (mod 524288): B = 1083932434 (mod 38654705664), clock 32, endpoint 293323052 + 10460353203 z. -/
def route93 : Chain :=
  ⟨⟨1083932434, 38654705664⟩, 32, [], 32⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083932434 38654705664 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 14791 (mod 524288): B = 1090567954 (mod 38654705664), clock 32, endpoint 98372900 + 3486784401 z. -/
def route94 : Chain :=
  ⟨⟨1090567954, 38654705664⟩, 32, [], 32⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090567954 38654705664 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 14914 (mod 524288): B = 1099636498 (mod 38654705664), clock 32, endpoint 99190910 + 3486784401 z. -/
def route95 : Chain :=
  ⟨⟨1099636498, 38654705664⟩, 32, [], 32⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099636498 38654705664 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 14934 (mod 524288): B = 1101111058 (mod 38654705664), clock 32, endpoint 99323921 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨1101111058, 38654705664⟩, 32, [], 32⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101111058 38654705664 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 14967 (mod 524288): B = 1103544082 (mod 38654705664), clock 32, endpoint 33181130 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨1103544082, 38654705664⟩, 32, [], 32⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103544082 38654705664 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 15585 (mod 524288): B = 1149107986 (mod 38654705664), clock 32, endpoint 34551137 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨1149107986, 38654705664⟩, 32, [], 32⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149107986 38654705664 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 15631 (mod 524288): B = 1152499474 (mod 38654705664), clock 32, endpoint 3850346 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨1152499474, 38654705664⟩, 32, [], 32⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1152499474 38654705664 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 15688 (mod 524288): B = 1156701970 (mod 38654705664), clock 32, endpoint 3864386 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨1156701970, 38654705664⟩, 32, [], 32⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156701970 38654705664 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 15928 (mod 524288): B = 1174396690 (mod 38654705664), clock 32, endpoint 35311511 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨1174396690, 38654705664⟩, 32, [], 32⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174396690 38654705664 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 16056 (mod 524288): B = 1183833874 (mod 38654705664), clock 32, endpoint 11865089 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨1183833874, 38654705664⟩, 32, [], 32⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183833874 38654705664 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 16098 (mod 524288): B = 1186930450 (mod 38654705664), clock 32, endpoint 107065118 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨1186930450, 38654705664⟩, 32, [], 32⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1186930450 38654705664 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 16375 (mod 524288): B = 1207353106 (mod 38654705664), clock 32, endpoint 36302438 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨1207353106, 38654705664⟩, 32, [], 32⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207353106 38654705664 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 16427 (mod 524288): B = 1211186962 (mod 38654705664), clock 32, endpoint 12139238 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨1211186962, 38654705664⟩, 32, [], 32⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211186962 38654705664 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 16656 (mod 524288): B = 1228070674 (mod 38654705664), clock 32, endpoint 110776106 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨1228070674, 38654705664⟩, 32, [], 32⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228070674 38654705664 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 17074 (mod 524288): B = 1258888978 (mod 38654705664), clock 32, endpoint 12617336 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨1258888978, 38654705664⟩, 32, [], 32⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258888978 38654705664 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 17647 (mod 524288): B = 1301135122 (mod 38654705664), clock 32, endpoint 39122255 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨1301135122, 38654705664⟩, 32, [], 32⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1301135122 38654705664 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 17961 (mod 524288): B = 1324285714 (mod 38654705664), clock 32, endpoint 39818342 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨1324285714, 38654705664⟩, 32, [], 32⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1324285714 38654705664 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 18354 (mod 524288): B = 1353260818 (mod 38654705664), clock 32, endpoint 40689560 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨1353260818, 38654705664⟩, 32, [], 32⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1353260818 38654705664 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 18449 (mod 524288): B = 1360264978 (mod 38654705664), clock 32, endpoint 40900160 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨1360264978, 38654705664⟩, 32, [], 32⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360264978 38654705664 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 18749 (mod 524288): B = 1382383378 (mod 38654705664), clock 32, endpoint 124695632 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨1382383378, 38654705664⟩, 32, [], 32⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382383378 38654705664 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 18811 (mod 524288): B = 1386954514 (mod 38654705664), clock 32, endpoint 41702654 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨1386954514, 38654705664⟩, 32, [], 32⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386954514 38654705664 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 18925 (mod 524288): B = 1395359506 (mod 38654705664), clock 32, endpoint 41955374 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨1395359506, 38654705664⟩, 32, [], 32⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395359506 38654705664 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 18930 (mod 524288): B = 1395728146 (mod 38654705664), clock 32, endpoint 125899373 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨1395728146, 38654705664⟩, 32, [], 32⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395728146 38654705664 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 19002 (mod 524288): B = 1401036562 (mod 38654705664), clock 32, endpoint 126378209 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨1401036562, 38654705664⟩, 32, [], 32⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401036562 38654705664 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 19310 (mod 524288): B = 1423744786 (mod 38654705664), clock 32, endpoint 14269619 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨1423744786, 38654705664⟩, 32, [], 32⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423744786 38654705664 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 19338 (mod 524288): B = 1425809170 (mod 38654705664), clock 32, endpoint 14290310 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨1425809170, 38654705664⟩, 32, [], 32⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1425809170 38654705664 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 19410 (mod 524288): B = 1431117586 (mod 38654705664), clock 32, endpoint 43030541 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨1431117586, 38654705664⟩, 32, [], 32⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431117586 38654705664 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 19477 (mod 524288): B = 1436057362 (mod 38654705664), clock 32, endpoint 43179068 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨1436057362, 38654705664⟩, 32, [], 32⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436057362 38654705664 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 19646 (mod 524288): B = 1448517394 (mod 38654705664), clock 32, endpoint 4839302 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨1448517394, 38654705664⟩, 32, [], 32⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448517394 38654705664 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 19722 (mod 524288): B = 1454120722 (mod 38654705664), clock 32, endpoint 4858022 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨1454120722, 38654705664⟩, 32, [], 32⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1454120722 38654705664 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 20254 (mod 524288): B = 1493344018 (mod 38654705664), clock 32, endpoint 44901551 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨1493344018, 38654705664⟩, 32, [], 32⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493344018 38654705664 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 20644 (mod 524288): B = 1522097938 (mod 38654705664), clock 32, endpoint 45766118 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨1522097938, 38654705664⟩, 32, [], 32⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522097938 38654705664 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 20728 (mod 524288): B = 1528291090 (mod 38654705664), clock 32, endpoint 137856998 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨1528291090, 38654705664⟩, 32, [], 32⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528291090 38654705664 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 20939 (mod 524288): B = 1543847698 (mod 38654705664), clock 32, endpoint 46420085 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨1543847698, 38654705664⟩, 32, [], 32⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543847698 38654705664 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 21074 (mod 524288): B = 1553800978 (mod 38654705664), clock 32, endpoint 140158073 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨1553800978, 38654705664⟩, 32, [], 32⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1553800978 38654705664 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 21101 (mod 524288): B = 1555791634 (mod 38654705664), clock 32, endpoint 421012910 + 10460353203 z. -/
def route128 : Chain :=
  ⟨⟨1555791634, 38654705664⟩, 32, [], 32⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1555791634 38654705664 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 21253 (mod 524288): B = 1566998290 (mod 38654705664), clock 32, endpoint 47116172 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨1566998290, 38654705664⟩, 32, [], 32⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1566998290 38654705664 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 21272 (mod 524288): B = 1568399122 (mod 38654705664), clock 32, endpoint 47158292 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨1568399122, 38654705664⟩, 32, [], 32⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568399122 38654705664 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 21573 (mod 524288): B = 1590591250 (mod 38654705664), clock 32, endpoint 143476679 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨1590591250, 38654705664⟩, 32, [], 32⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590591250 38654705664 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 21651 (mod 524288): B = 1596342034 (mod 38654705664), clock 32, endpoint 143995421 + 3486784401 z. -/
def route132 : Chain :=
  ⟨⟨1596342034, 38654705664⟩, 32, [], 32⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596342034 38654705664 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 21652 (mod 524288): B = 1596415762 (mod 38654705664), clock 32, endpoint 5333411 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨1596415762, 38654705664⟩, 32, [], 32⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596415762 38654705664 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 21736 (mod 524288): B = 1602608914 (mod 38654705664), clock 32, endpoint 16062302 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨1602608914, 38654705664⟩, 32, [], 32⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1602608914 38654705664 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 22383 (mod 524288): B = 1650310930 (mod 38654705664), clock 32, endpoint 16540400 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨1650310930, 38654705664⟩, 32, [], 32⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650310930 38654705664 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 22407 (mod 524288): B = 1652080402 (mod 38654705664), clock 32, endpoint 49674404 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨1652080402, 38654705664⟩, 32, [], 32⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652080402 38654705664 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 22650 (mod 524288): B = 1669996306 (mod 38654705664), clock 32, endpoint 150639284 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨1669996306, 38654705664⟩, 32, [], 32⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669996306 38654705664 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 22700 (mod 524288): B = 1673682706 (mod 38654705664), clock 32, endpoint 5591549 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨1673682706, 38654705664⟩, 32, [], 32⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1673682706 38654705664 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 22883 (mod 524288): B = 1687174930 (mod 38654705664), clock 32, endpoint 50729618 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨1687174930, 38654705664⟩, 32, [], 32⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687174930 38654705664 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 22902 (mod 524288): B = 1688575762 (mod 38654705664), clock 32, endpoint 50771738 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨1688575762, 38654705664⟩, 32, [], 32⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688575762 38654705664 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 22907 (mod 524288): B = 1688944402 (mod 38654705664), clock 32, endpoint 152348465 + 3486784401 z. -/
def route141 : Chain :=
  ⟨⟨1688944402, 38654705664⟩, 32, [], 32⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688944402 38654705664 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 23026 (mod 524288): B = 1697718034 (mod 38654705664), clock 32, endpoint 459419627 + 10460353203 z. -/
def route142 : Chain :=
  ⟨⟨1697718034, 38654705664⟩, 32, [], 32⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697718034 38654705664 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 23232 (mod 524288): B = 1712906002 (mod 38654705664), clock 32, endpoint 51503294 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨1712906002, 38654705664⟩, 32, [], 32⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1712906002 38654705664 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 23344 (mod 524288): B = 1721163538 (mod 38654705664), clock 32, endpoint 17250527 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨1721163538, 38654705664⟩, 32, [], 32⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721163538 38654705664 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 23368 (mod 524288): B = 1722933010 (mod 38654705664), clock 32, endpoint 51804785 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨1722933010, 38654705664⟩, 32, [], 32⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722933010 38654705664 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 23405 (mod 524288): B = 1725660946 (mod 38654705664), clock 32, endpoint 155660420 + 3486784401 z. -/
def route146 : Chain :=
  ⟨⟨1725660946, 38654705664⟩, 32, [], 32⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725660946 38654705664 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 23573 (mod 524288): B = 1738047250 (mod 38654705664), clock 32, endpoint 156777707 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨1738047250, 38654705664⟩, 32, [], 32⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1738047250 38654705664 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 23584 (mod 524288): B = 1738858258 (mod 38654705664), clock 32, endpoint 52283621 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨1738858258, 38654705664⟩, 32, [], 32⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1738858258 38654705664 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 23676 (mod 524288): B = 1745641234 (mod 38654705664), clock 32, endpoint 17495858 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨1745641234, 38654705664⟩, 32, [], 32⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745641234 38654705664 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 23687 (mod 524288): B = 1746452242 (mod 38654705664), clock 32, endpoint 157535867 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨1746452242, 38654705664⟩, 32, [], 32⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1746452242 38654705664 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 24457 (mod 524288): B = 1803222802 (mod 38654705664), clock 32, endpoint 18072974 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨1803222802, 38654705664⟩, 32, [], 32⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1803222802 38654705664 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 24626 (mod 524288): B = 1815682834 (mod 38654705664), clock 32, endpoint 163780697 + 3486784401 z. -/
def route152 : Chain :=
  ⟨⟨1815682834, 38654705664⟩, 32, [], 32⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815682834 38654705664 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 24786 (mod 524288): B = 1827479314 (mod 38654705664), clock 32, endpoint 54948260 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨1827479314, 38654705664⟩, 32, [], 32⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1827479314 38654705664 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 24964 (mod 524288): B = 1840602898 (mod 38654705664), clock 32, endpoint 6149207 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨1840602898, 38654705664⟩, 32, [], 32⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1840602898 38654705664 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 25256 (mod 524288): B = 1862131474 (mod 38654705664), clock 32, endpoint 18663392 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨1862131474, 38654705664⟩, 32, [], 32⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862131474 38654705664 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 25418 (mod 524288): B = 1874075410 (mod 38654705664), clock 32, endpoint 18783101 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨1874075410, 38654705664⟩, 32, [], 32⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1874075410 38654705664 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 25439 (mod 524288): B = 1875623698 (mod 38654705664), clock 32, endpoint 6266207 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨1875623698, 38654705664⟩, 32, [], 32⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1875623698 38654705664 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 25583 (mod 524288): B = 1886240530 (mod 38654705664), clock 32, endpoint 6301676 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨1886240530, 38654705664⟩, 32, [], 32⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886240530 38654705664 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 25932 (mod 524288): B = 1911971602 (mod 38654705664), clock 32, endpoint 172466273 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨1911971602, 38654705664⟩, 32, [], 32⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1911971602 38654705664 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 26050 (mod 524288): B = 1920671506 (mod 38654705664), clock 32, endpoint 173251028 + 3486784401 z. -/
def route160 : Chain :=
  ⟨⟨1920671506, 38654705664⟩, 32, [], 32⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920671506 38654705664 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 26210 (mod 524288): B = 1932467986 (mod 38654705664), clock 32, endpoint 58105037 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨1932467986, 38654705664⟩, 32, [], 32⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932467986 38654705664 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 26286 (mod 524288): B = 1938071314 (mod 38654705664), clock 32, endpoint 6474836 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨1938071314, 38654705664⟩, 32, [], 32⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1938071314 38654705664 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 26341 (mod 524288): B = 1942126354 (mod 38654705664), clock 32, endpoint 19465148 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨1942126354, 38654705664⟩, 32, [], 32⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942126354 38654705664 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 26365 (mod 524288): B = 1943895826 (mod 38654705664), clock 32, endpoint 58448648 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨1943895826, 38654705664⟩, 32, [], 32⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943895826 38654705664 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 26608 (mod 524288): B = 1961811730 (mod 38654705664), clock 32, endpoint 176962016 + 3486784401 z. -/
def route165 : Chain :=
  ⟨⟨1961811730, 38654705664⟩, 32, [], 32⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961811730 38654705664 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 26903 (mod 524288): B = 1983561490 (mod 38654705664), clock 32, endpoint 178923917 + 3486784401 z. -/
def route166 : Chain :=
  ⟨⟨1983561490, 38654705664⟩, 32, [], 32⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1983561490 38654705664 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 27298 (mod 524288): B = 2012684050 (mod 38654705664), clock 32, endpoint 544652606 + 10460353203 z. -/
def route167 : Chain :=
  ⟨⟨2012684050, 38654705664⟩, 32, [], 32⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2012684050 38654705664 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 27326 (mod 524288): B = 2014748434 (mod 38654705664), clock 32, endpoint 60579029 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨2014748434, 38654705664⟩, 32, [], 32⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014748434 38654705664 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 27645 (mod 524288): B = 2038267666 (mod 38654705664), clock 32, endpoint 183858599 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨2038267666, 38654705664⟩, 32, [], 32⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038267666 38654705664 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 27883 (mod 524288): B = 2055814930 (mod 38654705664), clock 32, endpoint 185441420 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨2055814930, 38654705664⟩, 32, [], 32⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055814930 38654705664 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 27894 (mod 524288): B = 2056625938 (mod 38654705664), clock 32, endpoint 61838192 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨2056625938, 38654705664⟩, 32, [], 32⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2056625938 38654705664 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 27987 (mod 524288): B = 2063482642 (mod 38654705664), clock 32, endpoint 20681453 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨2063482642, 38654705664⟩, 32, [], 32⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063482642 38654705664 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 28320 (mod 524288): B = 2088034066 (mod 38654705664), clock 32, endpoint 20927522 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨2088034066, 38654705664⟩, 32, [], 32⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2088034066 38654705664 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 28377 (mod 524288): B = 2092236562 (mod 38654705664), clock 32, endpoint 20969642 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨2092236562, 38654705664⟩, 32, [], 32⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092236562 38654705664 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 28549 (mod 524288): B = 2104917778 (mod 38654705664), clock 32, endpoint 189870662 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨2104917778, 38654705664⟩, 32, [], 32⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2104917778 38654705664 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 28591 (mod 524288): B = 2108014354 (mod 38654705664), clock 32, endpoint 63383330 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨2108014354, 38654705664⟩, 32, [], 32⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108014354 38654705664 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 28954 (mod 524288): B = 2134777618 (mod 38654705664), clock 32, endpoint 192564119 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨2134777618, 38654705664⟩, 32, [], 32⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134777618 38654705664 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 29233 (mod 524288): B = 2155347730 (mod 38654705664), clock 32, endpoint 21602180 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨2155347730, 38654705664⟩, 32, [], 32⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155347730 38654705664 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 29429 (mod 524288): B = 2169798418 (mod 38654705664), clock 32, endpoint 65241038 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨2169798418, 38654705664⟩, 32, [], 32⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2169798418 38654705664 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 29573 (mod 524288): B = 2180415250 (mod 38654705664), clock 32, endpoint 590042360 + 10460353203 z. -/
def route180 : Chain :=
  ⟨⟨2180415250, 38654705664⟩, 32, [], 32⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180415250 38654705664 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 29624 (mod 524288): B = 2184175378 (mod 38654705664), clock 32, endpoint 197019965 + 3486784401 z. -/
def route181 : Chain :=
  ⟨⟨2184175378, 38654705664⟩, 32, [], 32⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184175378 38654705664 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 29762 (mod 524288): B = 2194349842 (mod 38654705664), clock 32, endpoint 65979245 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨2194349842, 38654705664⟩, 32, [], 32⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2194349842 38654705664 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 29854 (mod 524288): B = 2201132818 (mod 38654705664), clock 32, endpoint 66183194 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨2201132818, 38654705664⟩, 32, [], 32⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201132818 38654705664 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 30183 (mod 524288): B = 2225389330 (mod 38654705664), clock 32, endpoint 22304180 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨2225389330, 38654705664⟩, 32, [], 32⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2225389330 38654705664 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 30308 (mod 524288): B = 2234605330 (mod 38654705664), clock 32, endpoint 22396547 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨2234605330, 38654705664⟩, 32, [], 32⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2234605330 38654705664 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 30390 (mod 524288): B = 2240651026 (mod 38654705664), clock 32, endpoint 67371419 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨2240651026, 38654705664⟩, 32, [], 32⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2240651026 38654705664 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 30417 (mod 524288): B = 2242641682 (mod 38654705664), clock 32, endpoint 202293821 + 3486784401 z. -/
def route187 : Chain :=
  ⟨⟨2242641682, 38654705664⟩, 32, [], 32⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242641682 38654705664 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 30520 (mod 524288): B = 2250235666 (mod 38654705664), clock 32, endpoint 67659608 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨2250235666, 38654705664⟩, 32, [], 32⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250235666 38654705664 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 30656 (mod 524288): B = 2260262674 (mod 38654705664), clock 32, endpoint 203883293 + 3486784401 z. -/
def route189 : Chain :=
  ⟨⟨2260262674, 38654705664⟩, 32, [], 32⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260262674 38654705664 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 30737 (mod 524288): B = 2266234642 (mod 38654705664), clock 32, endpoint 204421988 + 3486784401 z. -/
def route190 : Chain :=
  ⟨⟨2266234642, 38654705664⟩, 32, [], 32⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266234642 38654705664 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 30861 (mod 524288): B = 2275376914 (mod 38654705664), clock 32, endpoint 205246649 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨2275376914, 38654705664⟩, 32, [], 32⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2275376914 38654705664 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 30999 (mod 524288): B = 2285551378 (mod 38654705664), clock 32, endpoint 618493259 + 10460353203 z. -/
def route192 : Chain :=
  ⟨⟨2285551378, 38654705664⟩, 32, [], 32⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285551378 38654705664 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 31003 (mod 524288): B = 2285846290 (mod 38654705664), clock 32, endpoint 618573062 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨2285846290, 38654705664⟩, 32, [], 32⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285846290 38654705664 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 31045 (mod 524288): B = 2288942866 (mod 38654705664), clock 32, endpoint 206470343 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨2288942866, 38654705664⟩, 32, [], 32⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2288942866 38654705664 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 31056 (mod 524288): B = 2289753874 (mod 38654705664), clock 32, endpoint 68847833 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨2289753874, 38654705664⟩, 32, [], 32⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2289753874 38654705664 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 31170 (mod 524288): B = 2298158866 (mod 38654705664), clock 32, endpoint 69100553 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨2298158866, 38654705664⟩, 32, [], 32⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2298158866 38654705664 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 31205 (mod 524288): B = 2300739346 (mod 38654705664), clock 32, endpoint 69178142 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨2300739346, 38654705664⟩, 32, [], 32⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300739346 38654705664 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 31317 (mod 524288): B = 2308996882 (mod 38654705664), clock 32, endpoint 23142143 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨2308996882, 38654705664⟩, 32, [], 32⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308996882 38654705664 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 31520 (mod 524288): B = 2323963666 (mod 38654705664), clock 32, endpoint 7764050 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨2323963666, 38654705664⟩, 32, [], 32⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323963666 38654705664 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 31627 (mod 524288): B = 2331852562 (mod 38654705664), clock 32, endpoint 631022825 + 10460353203 z. -/
def route200 : Chain :=
  ⟨⟨2331852562, 38654705664⟩, 32, [], 32⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331852562 38654705664 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 31698 (mod 524288): B = 2337087250 (mod 38654705664), clock 32, endpoint 210813131 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨2337087250, 38654705664⟩, 32, [], 32⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337087250 38654705664 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 31855 (mod 524288): B = 2348662546 (mod 38654705664), clock 32, endpoint 70619087 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨2348662546, 38654705664⟩, 32, [], 32⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348662546 38654705664 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 32129 (mod 524288): B = 2368864018 (mod 38654705664), clock 32, endpoint 2638019 + 43046721 z. -/
def route203 : Chain :=
  ⟨⟨2368864018, 38654705664⟩, 32, [], 32⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2368864018 38654705664 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 32287 (mod 524288): B = 2380513042 (mod 38654705664), clock 32, endpoint 23858921 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨2380513042, 38654705664⟩, 32, [], 32⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2380513042 38654705664 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 32344 (mod 524288): B = 2384715538 (mod 38654705664), clock 32, endpoint 23901041 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨2384715538, 38654705664⟩, 32, [], 32⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384715538 38654705664 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 32392 (mod 524288): B = 2388254482 (mod 38654705664), clock 32, endpoint 23936510 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨2388254482, 38654705664⟩, 32, [], 32⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388254482 38654705664 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 33377 (mod 524288): B = 2460876562 (mod 38654705664), clock 32, endpoint 73993115 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨2460876562, 38654705664⟩, 32, [], 32⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2460876562 38654705664 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 33525 (mod 524288): B = 2471788306 (mod 38654705664), clock 32, endpoint 222963617 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨2471788306, 38654705664⟩, 32, [], 32⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2471788306 38654705664 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 33571 (mod 524288): B = 2475179794 (mod 38654705664), clock 32, endpoint 24807728 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨2475179794, 38654705664⟩, 32, [], 32⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2475179794 38654705664 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 33739 (mod 524288): B = 2487566098 (mod 38654705664), clock 32, endpoint 74795609 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨2487566098, 38654705664⟩, 32, [], 32⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2487566098 38654705664 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 33850 (mod 524288): B = 2495749906 (mod 38654705664), clock 32, endpoint 75041678 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨2495749906, 38654705664⟩, 32, [], 32⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495749906 38654705664 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 34167 (mod 524288): B = 2519121682 (mod 38654705664), clock 32, endpoint 75744416 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨2519121682, 38654705664⟩, 32, [], 32⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2519121682 38654705664 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 34279 (mod 524288): B = 2527379218 (mod 38654705664), clock 32, endpoint 2814545 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨2527379218, 38654705664⟩, 32, [], 32⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527379218 38654705664 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 34314 (mod 524288): B = 2529959698 (mod 38654705664), clock 32, endpoint 25356764 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨2529959698, 38654705664⟩, 32, [], 32⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2529959698 38654705664 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 34352 (mod 524288): B = 2532761362 (mod 38654705664), clock 32, endpoint 25384844 + 387420489 z. -/
def route215 : Chain :=
  ⟨⟨2532761362, 38654705664⟩, 32, [], 32⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2532761362 38654705664 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 34410 (mod 524288): B = 2537037586 (mod 38654705664), clock 32, endpoint 18536794940 + 282429536481 z. -/
def route216 : Chain :=
  ⟨⟨2537037586, 38654705664⟩, 32, [], 32⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2537037586 38654705664 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 34512 (mod 524288): B = 2544557842 (mod 38654705664), clock 32, endpoint 688583018 + 10460353203 z. -/
def route217 : Chain :=
  ⟨⟨2544557842, 38654705664⟩, 32, [], 32⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2544557842 38654705664 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 34536 (mod 524288): B = 2546327314 (mod 38654705664), clock 32, endpoint 8506937 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨2546327314, 38654705664⟩, 32, [], 32⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546327314 38654705664 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 34605 (mod 524288): B = 2551414546 (mod 38654705664), clock 32, endpoint 690438512 + 10460353203 z. -/
def route219 : Chain :=
  ⟨⟨2551414546, 38654705664⟩, 32, [], 32⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551414546 38654705664 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 34695 (mod 524288): B = 2558050066 (mod 38654705664), clock 32, endpoint 230744720 + 3486784401 z. -/
def route220 : Chain :=
  ⟨⟨2558050066, 38654705664⟩, 32, [], 32⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558050066 38654705664 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 34814 (mod 524288): B = 2566823698 (mod 38654705664), clock 32, endpoint 77178710 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨2566823698, 38654705664⟩, 32, [], 32⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2566823698 38654705664 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 34957 (mod 524288): B = 2577366802 (mod 38654705664), clock 32, endpoint 697461455 + 10460353203 z. -/
def route222 : Chain :=
  ⟨⟨2577366802, 38654705664⟩, 32, [], 32⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2577366802 38654705664 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 35313 (mod 524288): B = 2603613970 (mod 38654705664), clock 32, endpoint 26094971 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨2603613970, 38654705664⟩, 32, [], 32⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603613970 38654705664 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 35478 (mod 524288): B = 2615779090 (mod 38654705664), clock 32, endpoint 8738966 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨2615779090, 38654705664⟩, 32, [], 32⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615779090 38654705664 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 35592 (mod 524288): B = 2624184082 (mod 38654705664), clock 32, endpoint 8767046 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨2624184082, 38654705664⟩, 32, [], 32⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624184082 38654705664 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 35706 (mod 524288): B = 2632589074 (mod 38654705664), clock 32, endpoint 237468386 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨2632589074, 38654705664⟩, 32, [], 32⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632589074 38654705664 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 35827 (mod 524288): B = 2641510162 (mod 38654705664), clock 32, endpoint 238273103 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨2641510162, 38654705664⟩, 32, [], 32⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641510162 38654705664 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 36021 (mod 524288): B = 2655813394 (mod 38654705664), clock 32, endpoint 239563298 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨2655813394, 38654705664⟩, 32, [], 32⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2655813394 38654705664 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 36269 (mod 524288): B = 2674097938 (mod 38654705664), clock 32, endpoint 723637874 + 10460353203 z. -/
def route229 : Chain :=
  ⟨⟨2674097938, 38654705664⟩, 32, [], 32⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2674097938 38654705664 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 36389 (mod 524288): B = 2682945298 (mod 38654705664), clock 32, endpoint 19602865586 + 282429536481 z. -/
def route230 : Chain :=
  ⟨⟨2682945298, 38654705664⟩, 32, [], 32⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2682945298 38654705664 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 36579 (mod 524288): B = 2696953618 (mod 38654705664), clock 32, endpoint 243274286 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨2696953618, 38654705664⟩, 32, [], 32⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2696953618 38654705664 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 36625 (mod 524288): B = 2700345106 (mod 38654705664), clock 32, endpoint 27064469 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨2700345106, 38654705664⟩, 32, [], 32⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2700345106 38654705664 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 36796 (mod 524288): B = 2712952594 (mod 38654705664), clock 32, endpoint 27190829 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨2712952594, 38654705664⟩, 32, [], 32⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712952594 38654705664 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 37320 (mod 524288): B = 2751586066 (mod 38654705664), clock 32, endpoint 27578036 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨2751586066, 38654705664⟩, 32, [], 32⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751586066 38654705664 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 37792 (mod 524288): B = 2786385682 (mod 38654705664), clock 32, endpoint 83780453 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨2786385682, 38654705664⟩, 32, [], 32⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2786385682 38654705664 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 37835 (mod 524288): B = 2789555986 (mod 38654705664), clock 32, endpoint 251627330 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨2789555986, 38654705664⟩, 32, [], 32⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2789555986 38654705664 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 38087 (mod 524288): B = 2808135442 (mod 38654705664), clock 32, endpoint 759909782 + 10460353203 z. -/
def route237 : Chain :=
  ⟨⟨2808135442, 38654705664⟩, 32, [], 32⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2808135442 38654705664 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 38125 (mod 524288): B = 2810937106 (mod 38654705664), clock 32, endpoint 84518660 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨2810937106, 38654705664⟩, 32, [], 32⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2810937106 38654705664 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 38160 (mod 524288): B = 2813517586 (mod 38654705664), clock 32, endpoint 84596249 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨2813517586, 38654705664⟩, 32, [], 32⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2813517586 38654705664 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 38168 (mod 524288): B = 2814107410 (mod 38654705664), clock 32, endpoint 253841951 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨2814107410, 38654705664⟩, 32, [], 32⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2814107410 38654705664 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 38281 (mod 524288): B = 2822438674 (mod 38654705664), clock 32, endpoint 28288163 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨2822438674, 38654705664⟩, 32, [], 32⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822438674 38654705664 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 38296 (mod 524288): B = 2823544594 (mod 38654705664), clock 32, endpoint 84897740 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨2823544594, 38654705664⟩, 32, [], 32⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823544594 38654705664 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 38559 (mod 524288): B = 2842935058 (mod 38654705664), clock 32, endpoint 9497864 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨2842935058, 38654705664⟩, 32, [], 32⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842935058 38654705664 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 38653 (mod 524288): B = 2849865490 (mod 38654705664), clock 32, endpoint 257067452 + 3486784401 z. -/
def route244 : Chain :=
  ⟨⟨2849865490, 38654705664⟩, 32, [], 32⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2849865490 38654705664 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 39166 (mod 524288): B = 2887687954 (mod 38654705664), clock 32, endpoint 28942130 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨2887687954, 38654705664⟩, 32, [], 32⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2887687954 38654705664 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 39232 (mod 524288): B = 2892554002 (mod 38654705664), clock 32, endpoint 86972699 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨2892554002, 38654705664⟩, 32, [], 32⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892554002 38654705664 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 39233 (mod 524288): B = 2892627730 (mod 38654705664), clock 32, endpoint 28991639 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨2892627730, 38654705664⟩, 32, [], 32⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892627730 38654705664 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 39356 (mod 524288): B = 2901696274 (mod 38654705664), clock 32, endpoint 29082530 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨2901696274, 38654705664⟩, 32, [], 32⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2901696274 38654705664 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 39385 (mod 524288): B = 2903834386 (mod 38654705664), clock 32, endpoint 29103959 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨2903834386, 38654705664⟩, 32, [], 32⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2903834386 38654705664 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 39512 (mod 524288): B = 2913197842 (mod 38654705664), clock 32, endpoint 9732602 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨2913197842, 38654705664⟩, 32, [], 32⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2913197842 38654705664 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 39557 (mod 524288): B = 2916515602 (mod 38654705664), clock 32, endpoint 263079515 + 3486784401 z. -/
def route251 : Chain :=
  ⟨⟨2916515602, 38654705664⟩, 32, [], 32⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2916515602 38654705664 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 39581 (mod 524288): B = 2918285074 (mod 38654705664), clock 32, endpoint 789717377 + 10460353203 z. -/
def route252 : Chain :=
  ⟨⟨2918285074, 38654705664⟩, 32, [], 32⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2918285074 38654705664 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 39711 (mod 524288): B = 2927869714 (mod 38654705664), clock 32, endpoint 3260540 + 43046721 z. -/
def route253 : Chain :=
  ⟨⟨2927869714, 38654705664⟩, 32, [], 32⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2927869714 38654705664 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 39790 (mod 524288): B = 2933694226 (mod 38654705664), clock 32, endpoint 88209695 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨2933694226, 38654705664⟩, 32, [], 32⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933694226 38654705664 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 39806 (mod 524288): B = 2934873874 (mod 38654705664), clock 32, endpoint 88245164 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨2934873874, 38654705664⟩, 32, [], 32⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2934873874 38654705664 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 40241 (mod 524288): B = 2966945554 (mod 38654705664), clock 32, endpoint 29736497 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨2966945554, 38654705664⟩, 32, [], 32⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2966945554 38654705664 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 40275 (mod 524288): B = 2969452306 (mod 38654705664), clock 32, endpoint 89284862 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨2969452306, 38654705664⟩, 32, [], 32⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2969452306 38654705664 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 40331 (mod 524288): B = 2973581074 (mod 38654705664), clock 32, endpoint 268227011 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨2973581074, 38654705664⟩, 32, [], 32⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2973581074 38654705664 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 40813 (mod 524288): B = 3009117970 (mod 38654705664), clock 32, endpoint 271432559 + 3486784401 z. -/
def route259 : Chain :=
  ⟨⟨3009117970, 38654705664⟩, 32, [], 32⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3009117970 38654705664 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 40978 (mod 524288): B = 3021283090 (mod 38654705664), clock 32, endpoint 272529893 + 3486784401 z. -/
def route260 : Chain :=
  ⟨⟨3021283090, 38654705664⟩, 32, [], 32⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3021283090 38654705664 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 41157 (mod 524288): B = 3034480402 (mod 38654705664), clock 32, endpoint 91240112 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨3034480402, 38654705664⟩, 32, [], 32⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3034480402 38654705664 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 41278 (mod 524288): B = 3043401490 (mod 38654705664), clock 32, endpoint 30502784 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨3043401490, 38654705664⟩, 32, [], 32⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3043401490 38654705664 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 41544 (mod 524288): B = 3063013138 (mod 38654705664), clock 32, endpoint 30699344 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨3063013138, 38654705664⟩, 32, [], 32⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063013138 38654705664 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 41548 (mod 524288): B = 3063308050 (mod 38654705664), clock 32, endpoint 10234100 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨3063308050, 38654705664⟩, 32, [], 32⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063308050 38654705664 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 41579 (mod 524288): B = 3065593618 (mod 38654705664), clock 32, endpoint 829580555 + 10460353203 z. -/
def route265 : Chain :=
  ⟨⟨3065593618, 38654705664⟩, 32, [], 32⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3065593618 38654705664 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 41700 (mod 524288): B = 3074514706 (mod 38654705664), clock 32, endpoint 10271540 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨3074514706, 38654705664⟩, 32, [], 32⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3074514706 38654705664 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 41773 (mod 524288): B = 3079896850 (mod 38654705664), clock 32, endpoint 277817051 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨3079896850, 38654705664⟩, 32, [], 32⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079896850 38654705664 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 41788 (mod 524288): B = 3081002770 (mod 38654705664), clock 32, endpoint 92638937 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨3081002770, 38654705664⟩, 32, [], 32⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3081002770 38654705664 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 41874 (mod 524288): B = 3087343378 (mod 38654705664), clock 32, endpoint 7519196324 + 94143178827 z. -/
def route269 : Chain :=
  ⟨⟨3087343378, 38654705664⟩, 32, [], 32⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3087343378 38654705664 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 41995 (mod 524288): B = 3096264466 (mod 38654705664), clock 32, endpoint 279293465 + 3486784401 z. -/
def route270 : Chain :=
  ⟨⟨3096264466, 38654705664⟩, 32, [], 32⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3096264466 38654705664 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 42045 (mod 524288): B = 3099950866 (mod 38654705664), clock 32, endpoint 838877978 + 10460353203 z. -/
def route271 : Chain :=
  ⟨⟨3099950866, 38654705664⟩, 32, [], 32⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3099950866 38654705664 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 42226 (mod 524288): B = 3113295634 (mod 38654705664), clock 32, endpoint 842489201 + 10460353203 z. -/
def route272 : Chain :=
  ⟨⟨3113295634, 38654705664⟩, 32, [], 32⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3113295634 38654705664 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 42287 (mod 524288): B = 3117793042 (mod 38654705664), clock 32, endpoint 31248380 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨3117793042, 38654705664⟩, 32, [], 32⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117793042 38654705664 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 42550 (mod 524288): B = 3137183506 (mod 38654705664), clock 32, endpoint 282984500 + 3486784401 z. -/
def route274 : Chain :=
  ⟨⟨3137183506, 38654705664⟩, 32, [], 32⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137183506 38654705664 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 42907 (mod 524288): B = 3163504402 (mod 38654705664), clock 32, endpoint 7704685784 + 94143178827 z. -/
def route275 : Chain :=
  ⟨⟨3163504402, 38654705664⟩, 32, [], 32⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3163504402 38654705664 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 43156 (mod 524288): B = 3181862674 (mod 38654705664), clock 32, endpoint 3543392 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨3181862674, 38654705664⟩, 32, [], 32⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181862674 38654705664 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 43679 (mod 524288): B = 3220422418 (mod 38654705664), clock 32, endpoint 10758998 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨3220422418, 38654705664⟩, 32, [], 32⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3220422418 38654705664 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 43736 (mod 524288): B = 3224624914 (mod 38654705664), clock 32, endpoint 10773038 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨3224624914, 38654705664⟩, 32, [], 32⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3224624914 38654705664 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 43824 (mod 524288): B = 3231112978 (mod 38654705664), clock 32, endpoint 97152419 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨3231112978, 38654705664⟩, 32, [], 32⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3231112978 38654705664 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 44154 (mod 524288): B = 3255443218 (mod 38654705664), clock 32, endpoint 97883975 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨3255443218, 38654705664⟩, 32, [], 32⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3255443218 38654705664 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 44190 (mod 524288): B = 3258097426 (mod 38654705664), clock 32, endpoint 32654594 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨3258097426, 38654705664⟩, 32, [], 32⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3258097426 38654705664 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 44418 (mod 524288): B = 3274907410 (mod 38654705664), clock 32, endpoint 295407659 + 3486784401 z. -/
def route282 : Chain :=
  ⟨⟨3274907410, 38654705664⟩, 32, [], 32⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274907410 38654705664 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 44431 (mod 524288): B = 3275865874 (mod 38654705664), clock 32, endpoint 10944227 + 129140163 z. -/
def route283 : Chain :=
  ⟨⟨3275865874, 38654705664⟩, 32, [], 32⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3275865874 38654705664 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 44446 (mod 524288): B = 3276971794 (mod 38654705664), clock 32, endpoint 886781621 + 10460353203 z. -/
def route284 : Chain :=
  ⟨⟨3276971794, 38654705664⟩, 32, [], 32⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3276971794 38654705664 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 44649 (mod 524288): B = 3291938578 (mod 38654705664), clock 32, endpoint 890831783 + 10460353203 z. -/
def route285 : Chain :=
  ⟨⟨3291938578, 38654705664⟩, 32, [], 32⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291938578 38654705664 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 44728 (mod 524288): B = 3297763090 (mod 38654705664), clock 32, endpoint 99156440 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨3297763090, 38654705664⟩, 32, [], 32⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3297763090 38654705664 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 44909 (mod 524288): B = 3311107858 (mod 38654705664), clock 32, endpoint 896019185 + 10460353203 z. -/
def route287 : Chain :=
  ⟨⟨3311107858, 38654705664⟩, 32, [], 32⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311107858 38654705664 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 45137 (mod 524288): B = 3327917842 (mod 38654705664), clock 32, endpoint 100063127 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨3327917842, 38654705664⟩, 32, [], 32⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327917842 38654705664 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 45315 (mod 524288): B = 3341041426 (mod 38654705664), clock 32, endpoint 904119509 + 10460353203 z. -/
def route289 : Chain :=
  ⟨⟨3341041426, 38654705664⟩, 32, [], 32⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3341041426 38654705664 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 45322 (mod 524288): B = 3341557522 (mod 38654705664), clock 32, endpoint 33491081 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨3341557522, 38654705664⟩, 32, [], 32⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3341557522 38654705664 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 45343 (mod 524288): B = 3343105810 (mod 38654705664), clock 32, endpoint 11168867 + 129140163 z. -/
def route291 : Chain :=
  ⟨⟨3343105810, 38654705664⟩, 32, [], 32⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3343105810 38654705664 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 45449 (mod 524288): B = 3350920978 (mod 38654705664), clock 32, endpoint 11194976 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨3350920978, 38654705664⟩, 32, [], 32⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350920978 38654705664 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 45467 (mod 524288): B = 3352248082 (mod 38654705664), clock 32, endpoint 2721456425 + 31381059609 z. -/
def route293 : Chain :=
  ⟨⟨3352248082, 38654705664⟩, 32, [], 32⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3352248082 38654705664 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 45487 (mod 524288): B = 3353722642 (mod 38654705664), clock 32, endpoint 11204336 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨3353722642, 38654705664⟩, 32, [], 32⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3353722642 38654705664 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 45502 (mod 524288): B = 3354828562 (mod 38654705664), clock 32, endpoint 33624092 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨3354828562, 38654705664⟩, 32, [], 32⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354828562 38654705664 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 45665 (mod 524288): B = 3366846226 (mod 38654705664), clock 32, endpoint 303700853 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨3366846226, 38654705664⟩, 32, [], 32⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366846226 38654705664 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 45789 (mod 524288): B = 3375988498 (mod 38654705664), clock 32, endpoint 304525514 + 3486784401 z. -/
def route297 : Chain :=
  ⟨⟨3375988498, 38654705664⟩, 32, [], 32⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3375988498 38654705664 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 46098 (mod 524288): B = 3398770450 (mod 38654705664), clock 32, endpoint 102193508 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨3398770450, 38654705664⟩, 32, [], 32⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3398770450 38654705664 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 46434 (mod 524288): B = 3423543058 (mod 38654705664), clock 32, endpoint 308815094 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨3423543058, 38654705664⟩, 32, [], 32⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3423543058 38654705664 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 46524 (mod 524288): B = 3430178578 (mod 38654705664), clock 32, endpoint 11459765 + 129140163 z. -/
def route300 : Chain :=
  ⟨⟨3430178578, 38654705664⟩, 32, [], 32⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3430178578 38654705664 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 46555 (mod 524288): B = 3432464146 (mod 38654705664), clock 32, endpoint 928859420 + 10460353203 z. -/
def route301 : Chain :=
  ⟨⟨3432464146, 38654705664⟩, 32, [], 32⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432464146 38654705664 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 46650 (mod 524288): B = 3439468306 (mod 38654705664), clock 32, endpoint 103417202 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨3439468306, 38654705664⟩, 32, [], 32⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3439468306 38654705664 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 46726 (mod 524288): B = 3445071634 (mod 38654705664), clock 32, endpoint 103585682 + 1162261467 z. -/
def route303 : Chain :=
  ⟨⟨3445071634, 38654705664⟩, 32, [], 32⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3445071634 38654705664 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 46971 (mod 524288): B = 3463134994 (mod 38654705664), clock 32, endpoint 312386420 + 3486784401 z. -/
def route304 : Chain :=
  ⟨⟨3463134994, 38654705664⟩, 32, [], 32⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3463134994 38654705664 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 47272 (mod 524288): B = 3485327122 (mod 38654705664), clock 32, endpoint 34932026 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨3485327122, 38654705664⟩, 32, [], 32⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485327122 38654705664 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 47320 (mod 524288): B = 3488866066 (mod 38654705664), clock 32, endpoint 34967495 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨3488866066, 38654705664⟩, 32, [], 32⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488866066 38654705664 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 47599 (mod 524288): B = 3509436178 (mod 38654705664), clock 32, endpoint 11724554 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨3509436178, 38654705664⟩, 32, [], 32⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3509436178 38654705664 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 47763 (mod 524288): B = 3521527570 (mod 38654705664), clock 32, endpoint 105884543 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨3521527570, 38654705664⟩, 32, [], 32⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3521527570 38654705664 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 48112 (mod 524288): B = 3547258642 (mod 38654705664), clock 32, endpoint 106658219 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨3547258642, 38654705664⟩, 32, [], 32⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547258642 38654705664 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 48153 (mod 524288): B = 3550281490 (mod 38654705664), clock 32, endpoint 960741992 + 10460353203 z. -/
def route310 : Chain :=
  ⟨⟨3550281490, 38654705664⟩, 32, [], 32⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3550281490 38654705664 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 48224 (mod 524288): B = 3555516178 (mod 38654705664), clock 32, endpoint 35635502 + 387420489 z. -/
def route311 : Chain :=
  ⟨⟨3555516178, 38654705664⟩, 32, [], 32⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3555516178 38654705664 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 48451 (mod 524288): B = 3572252434 (mod 38654705664), clock 32, endpoint 322229180 + 3486784401 z. -/
def route312 : Chain :=
  ⟨⟨3572252434, 38654705664⟩, 32, [], 32⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3572252434 38654705664 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 48510 (mod 524288): B = 3576602386 (mod 38654705664), clock 32, endpoint 322621562 + 3486784401 z. -/
def route313 : Chain :=
  ⟨⟨3576602386, 38654705664⟩, 32, [], 32⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576602386 38654705664 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 48786 (mod 524288): B = 3596951314 (mod 38654705664), clock 32, endpoint 324457103 + 3486784401 z. -/
def route314 : Chain :=
  ⟨⟨3596951314, 38654705664⟩, 32, [], 32⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596951314 38654705664 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 48816 (mod 524288): B = 3599163154 (mod 38654705664), clock 32, endpoint 108218873 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨3599163154, 38654705664⟩, 32, [], 32⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3599163154 38654705664 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 49178 (mod 524288): B = 3625852690 (mod 38654705664), clock 32, endpoint 327064103 + 3486784401 z. -/
def route316 : Chain :=
  ⟨⟨3625852690, 38654705664⟩, 32, [], 32⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3625852690 38654705664 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 49723 (mod 524288): B = 3666034450 (mod 38654705664), clock 32, endpoint 992065898 + 10460353203 z. -/
def route317 : Chain :=
  ⟨⟨3666034450, 38654705664⟩, 32, [], 32⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666034450 38654705664 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 49885 (mod 524288): B = 3677978386 (mod 38654705664), clock 32, endpoint 995298050 + 10460353203 z. -/
def route318 : Chain :=
  ⟨⟨3677978386, 38654705664⟩, 32, [], 32⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677978386 38654705664 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 49927 (mod 524288): B = 3681074962 (mod 38654705664), clock 32, endpoint 36893927 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨3681074962, 38654705664⟩, 32, [], 32⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3681074962 38654705664 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 49961 (mod 524288): B = 3683581714 (mod 38654705664), clock 32, endpoint 996814370 + 10460353203 z. -/
def route320 : Chain :=
  ⟨⟨3683581714, 38654705664⟩, 32, [], 32⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3683581714 38654705664 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 50050 (mod 524288): B = 3690143506 (mod 38654705664), clock 32, endpoint 998590052 + 10460353203 z. -/
def route321 : Chain :=
  ⟨⟨3690143506, 38654705664⟩, 32, [], 32⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690143506 38654705664 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 50098 (mod 524288): B = 3693682450 (mod 38654705664), clock 32, endpoint 37020287 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨3693682450, 38654705664⟩, 32, [], 32⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3693682450 38654705664 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 50136 (mod 524288): B = 3696484114 (mod 38654705664), clock 32, endpoint 37048367 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨3696484114, 38654705664⟩, 32, [], 32⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696484114 38654705664 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 50241 (mod 524288): B = 3704225554 (mod 38654705664), clock 32, endpoint 37125956 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨3704225554, 38654705664⟩, 32, [], 32⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704225554 38654705664 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 50283 (mod 524288): B = 3707322130 (mod 38654705664), clock 32, endpoint 334412921 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨3707322130, 38654705664⟩, 32, [], 32⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707322130 38654705664 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 50294 (mod 524288): B = 3708133138 (mod 38654705664), clock 32, endpoint 111495359 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨3708133138, 38654705664⟩, 32, [], 32⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3708133138 38654705664 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 50315 (mod 524288): B = 3709681426 (mod 38654705664), clock 32, endpoint 1003877210 + 10460353203 z. -/
def route327 : Chain :=
  ⟨⟨3709681426, 38654705664⟩, 32, [], 32⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3709681426 38654705664 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 50584 (mod 524288): B = 3729514258 (mod 38654705664), clock 32, endpoint 336414728 + 3486784401 z. -/
def route328 : Chain :=
  ⟨⟨3729514258, 38654705664⟩, 32, [], 32⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3729514258 38654705664 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 50738 (mod 524288): B = 3740868370 (mod 38654705664), clock 32, endpoint 112479635 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨3740868370, 38654705664⟩, 32, [], 32⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3740868370 38654705664 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 50757 (mod 524288): B = 3742269202 (mod 38654705664), clock 32, endpoint 112521755 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨3742269202, 38654705664⟩, 32, [], 32⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3742269202 38654705664 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 50865 (mod 524288): B = 3750231826 (mod 38654705664), clock 32, endpoint 9133655033 + 94143178827 z. -/
def route331 : Chain :=
  ⟨⟨3750231826, 38654705664⟩, 32, [], 32⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750231826 38654705664 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 50949 (mod 524288): B = 3756424978 (mod 38654705664), clock 32, endpoint 338842163 + 3486784401 z. -/
def route332 : Chain :=
  ⟨⟨3756424978, 38654705664⟩, 32, [], 32⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3756424978 38654705664 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 51282 (mod 524288): B = 3780976402 (mod 38654705664), clock 32, endpoint 341056784 + 3486784401 z. -/
def route333 : Chain :=
  ⟨⟨3780976402, 38654705664⟩, 32, [], 32⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3780976402 38654705664 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 51443 (mod 524288): B = 3792846610 (mod 38654705664), clock 32, endpoint 12671390 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨3792846610, 38654705664⟩, 32, [], 32⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792846610 38654705664 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 51481 (mod 524288): B = 3795648274 (mod 38654705664), clock 32, endpoint 12680750 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨3795648274, 38654705664⟩, 32, [], 32⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3795648274 38654705664 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 51485 (mod 524288): B = 3795943186 (mod 38654705664), clock 32, endpoint 342406838 + 3486784401 z. -/
def route336 : Chain :=
  ⟨⟨3795943186, 38654705664⟩, 32, [], 32⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3795943186 38654705664 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 51652 (mod 524288): B = 3808255762 (mod 38654705664), clock 32, endpoint 12722870 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨3808255762, 38654705664⟩, 32, [], 32⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3808255762 38654705664 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 51679 (mod 524288): B = 3810246418 (mod 38654705664), clock 32, endpoint 12729521 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨3810246418, 38654705664⟩, 32, [], 32⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3810246418 38654705664 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 51683 (mod 524288): B = 3810541330 (mod 38654705664), clock 32, endpoint 114574547 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨3810541330, 38654705664⟩, 32, [], 32⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3810541330 38654705664 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 52244 (mod 524288): B = 3851902738 (mod 38654705664), clock 32, endpoint 115818194 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨3851902738, 38654705664⟩, 32, [], 32⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851902738 38654705664 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 52503 (mod 524288): B = 3870998290 (mod 38654705664), clock 32, endpoint 349177061 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨3870998290, 38654705664⟩, 32, [], 32⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3870998290 38654705664 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 52556 (mod 524288): B = 3874905874 (mod 38654705664), clock 32, endpoint 12945539 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨3874905874, 38654705664⟩, 32, [], 32⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3874905874 38654705664 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 52613 (mod 524288): B = 3879108370 (mod 38654705664), clock 32, endpoint 349908617 + 3486784401 z. -/
def route343 : Chain :=
  ⟨⟨3879108370, 38654705664⟩, 32, [], 32⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3879108370 38654705664 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 52628 (mod 524288): B = 3880214290 (mod 38654705664), clock 32, endpoint 38889821 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨3880214290, 38654705664⟩, 32, [], 32⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3880214290 38654705664 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 52829 (mod 524288): B = 3895033618 (mod 38654705664), clock 32, endpoint 39038348 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨3895033618, 38654705664⟩, 32, [], 32⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3895033618 38654705664 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 52882 (mod 524288): B = 3898941202 (mod 38654705664), clock 32, endpoint 1055092817 + 10460353203 z. -/
def route346 : Chain :=
  ⟨⟨3898941202, 38654705664⟩, 32, [], 32⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3898941202 38654705664 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 53209 (mod 524288): B = 3923050258 (mod 38654705664), clock 32, endpoint 39319148 + 387420489 z. -/
def route347 : Chain :=
  ⟨⟨3923050258, 38654705664⟩, 32, [], 32⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3923050258 38654705664 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 53422 (mod 524288): B = 3938754322 (mod 38654705664), clock 32, endpoint 13158848 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨3938754322, 38654705664⟩, 32, [], 32⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3938754322 38654705664 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 53536 (mod 524288): B = 3947159314 (mod 38654705664), clock 32, endpoint 13186928 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨3947159314, 38654705664⟩, 32, [], 32⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3947159314 38654705664 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 53594 (mod 524288): B = 3951435538 (mod 38654705664), clock 32, endpoint 356432771 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨3951435538, 38654705664⟩, 32, [], 32⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3951435538 38654705664 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 53643 (mod 524288): B = 3955048210 (mod 38654705664), clock 32, endpoint 118919549 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨3955048210, 38654705664⟩, 32, [], 32⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3955048210 38654705664 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 53754 (mod 524288): B = 3963232018 (mod 38654705664), clock 32, endpoint 119165618 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨3963232018, 38654705664⟩, 32, [], 32⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3963232018 38654705664 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 53885 (mod 524288): B = 3972890386 (mod 38654705664), clock 32, endpoint 39818675 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨3972890386, 38654705664⟩, 32, [], 32⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3972890386 38654705664 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 54107 (mod 524288): B = 3989258002 (mod 38654705664), clock 32, endpoint 1079533451 + 10460353203 z. -/
def route354 : Chain :=
  ⟨⟨3989258002, 38654705664⟩, 32, [], 32⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989258002 38654705664 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 54218 (mod 524288): B = 3997441810 (mod 38654705664), clock 32, endpoint 40064744 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨3997441810, 38654705664⟩, 32, [], 32⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3997441810 38654705664 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 54389 (mod 524288): B = 4010049298 (mod 38654705664), clock 32, endpoint 361719929 + 3486784401 z. -/
def route356 : Chain :=
  ⟨⟨4010049298, 38654705664⟩, 32, [], 32⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4010049298 38654705664 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 54440 (mod 524288): B = 4013809426 (mod 38654705664), clock 32, endpoint 13409597 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨4013809426, 38654705664⟩, 32, [], 32⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4013809426 38654705664 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 54485 (mod 524288): B = 4017127186 (mod 38654705664), clock 32, endpoint 362358380 + 3486784401 z. -/
def route358 : Chain :=
  ⟨⟨4017127186, 38654705664⟩, 32, [], 32⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4017127186 38654705664 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 54555 (mod 524288): B = 4022288146 (mod 38654705664), clock 32, endpoint 362823914 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨4022288146, 38654705664⟩, 32, [], 32⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4022288146 38654705664 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 54808 (mod 524288): B = 4040941330 (mod 38654705664), clock 32, endpoint 40500722 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨4040941330, 38654705664⟩, 32, [], 32⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4040941330 38654705664 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 55112 (mod 524288): B = 4063354642 (mod 38654705664), clock 32, endpoint 40725362 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨4063354642, 38654705664⟩, 32, [], 32⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4063354642 38654705664 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 55188 (mod 524288): B = 4068957970 (mod 38654705664), clock 32, endpoint 40781522 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨4068957970, 38654705664⟩, 32, [], 32⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4068957970 38654705664 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 55274 (mod 524288): B = 4075298578 (mod 38654705664), clock 32, endpoint 40845071 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨4075298578, 38654705664⟩, 32, [], 32⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4075298578 38654705664 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 55393 (mod 524288): B = 4084072210 (mod 38654705664), clock 32, endpoint 122799017 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨4084072210, 38654705664⟩, 32, [], 32⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084072210 38654705664 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 55610 (mod 524288): B = 4100071186 (mod 38654705664), clock 32, endpoint 369840206 + 3486784401 z. -/
def route365 : Chain :=
  ⟨⟨4100071186, 38654705664⟩, 32, [], 32⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4100071186 38654705664 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 55733 (mod 524288): B = 4109139730 (mod 38654705664), clock 32, endpoint 123552740 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨4109139730, 38654705664⟩, 32, [], 32⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4109139730 38654705664 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 55898 (mod 524288): B = 4121304850 (mod 38654705664), clock 32, endpoint 1115266664 + 10460353203 z. -/
def route367 : Chain :=
  ⟨⟨4121304850, 38654705664⟩, 32, [], 32⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4121304850 38654705664 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 55906 (mod 524288): B = 4121894674 (mod 38654705664), clock 32, endpoint 371808758 + 3486784401 z. -/
def route368 : Chain :=
  ⟨⟨4121894674, 38654705664⟩, 32, [], 32⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4121894674 38654705664 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 56085 (mod 524288): B = 4135091986 (mod 38654705664), clock 32, endpoint 124333067 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨4135091986, 38654705664⟩, 32, [], 32⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4135091986 38654705664 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 56350 (mod 524288): B = 4154629906 (mod 38654705664), clock 32, endpoint 3372854276 + 31381059609 z. -/
def route370 : Chain :=
  ⟨⟨4154629906, 38654705664⟩, 32, [], 32⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4154629906 38654705664 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 56426 (mod 524288): B = 4160233234 (mod 38654705664), clock 32, endpoint 375267026 + 3486784401 z. -/
def route371 : Chain :=
  ⟨⟨4160233234, 38654705664⟩, 32, [], 32⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4160233234 38654705664 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 56461 (mod 524288): B = 4162813714 (mod 38654705664), clock 32, endpoint 375499793 + 3486784401 z. -/
def route372 : Chain :=
  ⟨⟨4162813714, 38654705664⟩, 32, [], 32⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4162813714 38654705664 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 56602 (mod 524288): B = 4173209362 (mod 38654705664), clock 32, endpoint 125479172 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨4173209362, 38654705664⟩, 32, [], 32⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4173209362 38654705664 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 56621 (mod 524288): B = 4174610194 (mod 38654705664), clock 32, endpoint 125521292 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨4174610194, 38654705664⟩, 32, [], 32⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4174610194 38654705664 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 56759 (mod 524288): B = 4184784658 (mod 38654705664), clock 32, endpoint 377481647 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨4184784658, 38654705664⟩, 32, [], 32⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184784658 38654705664 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 56799 (mod 524288): B = 4187733778 (mod 38654705664), clock 32, endpoint 13990655 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨4187733778, 38654705664⟩, 32, [], 32⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4187733778 38654705664 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 57054 (mod 524288): B = 4206534418 (mod 38654705664), clock 32, endpoint 379443548 + 3486784401 z. -/
def route377 : Chain :=
  ⟨⟨4206534418, 38654705664⟩, 32, [], 32⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4206534418 38654705664 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 57182 (mod 524288): B = 4215971602 (mod 38654705664), clock 32, endpoint 126764939 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨4215971602, 38654705664⟩, 32, [], 32⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215971602 38654705664 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 57196 (mod 524288): B = 4217003794 (mod 38654705664), clock 32, endpoint 42265325 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨4217003794, 38654705664⟩, 32, [], 32⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217003794 38654705664 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 57253 (mod 524288): B = 4221206290 (mod 38654705664), clock 32, endpoint 42307445 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨4221206290, 38654705664⟩, 32, [], 32⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4221206290 38654705664 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 57731 (mod 524288): B = 4256448274 (mod 38654705664), clock 32, endpoint 127981982 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨4256448274, 38654705664⟩, 32, [], 32⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4256448274 38654705664 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 57772 (mod 524288): B = 4259471122 (mod 38654705664), clock 32, endpoint 128072873 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨4259471122, 38654705664⟩, 32, [], 32⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4259471122 38654705664 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 57786 (mod 524288): B = 4260503314 (mod 38654705664), clock 32, endpoint 42701303 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨4260503314, 38654705664⟩, 32, [], 32⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4260503314 38654705664 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 58010 (mod 524288): B = 4277018386 (mod 38654705664), clock 32, endpoint 128600480 + 1162261467 z. -/
def route384 : Chain :=
  ⟨⟨4277018386, 38654705664⟩, 32, [], 32⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4277018386 38654705664 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 58405 (mod 524288): B = 4306140946 (mod 38654705664), clock 32, endpoint 388428392 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨4306140946, 38654705664⟩, 32, [], 32⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4306140946 38654705664 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 58463 (mod 524288): B = 4310417170 (mod 38654705664), clock 32, endpoint 14400524 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨4310417170, 38654705664⟩, 32, [], 32⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4310417170 38654705664 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 58664 (mod 524288): B = 4325236498 (mod 38654705664), clock 32, endpoint 14450033 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨4325236498, 38654705664⟩, 32, [], 32⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325236498 38654705664 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 58823 (mod 524288): B = 4336959250 (mod 38654705664), clock 32, endpoint 43467590 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨4336959250, 38654705664⟩, 32, [], 32⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4336959250 38654705664 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 59070 (mod 524288): B = 4355170066 (mod 38654705664), clock 32, endpoint 43650110 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨4355170066, 38654705664⟩, 32, [], 32⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4355170066 38654705664 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 59146 (mod 524288): B = 4360773394 (mod 38654705664), clock 32, endpoint 43706270 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨4360773394, 38654705664⟩, 32, [], 32⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4360773394 38654705664 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 59531 (mod 524288): B = 4389158674 (mod 38654705664), clock 32, endpoint 395916869 + 3486784401 z. -/
def route391 : Chain :=
  ⟨⟨4389158674, 38654705664⟩, 32, [], 32⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4389158674 38654705664 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 59704 (mod 524288): B = 4401913618 (mod 38654705664), clock 32, endpoint 397067408 + 3486784401 z. -/
def route392 : Chain :=
  ⟨⟨4401913618, 38654705664⟩, 32, [], 32⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401913618 38654705664 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 59913 (mod 524288): B = 4417322770 (mod 38654705664), clock 32, endpoint 1195372100 + 10460353203 z. -/
def route393 : Chain :=
  ⟨⟨4417322770, 38654705664⟩, 32, [], 32⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4417322770 38654705664 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 60018 (mod 524288): B = 4425064210 (mod 38654705664), clock 32, endpoint 399155669 + 3486784401 z. -/
def route394 : Chain :=
  ⟨⟨4425064210, 38654705664⟩, 32, [], 32⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425064210 38654705664 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 60062 (mod 524288): B = 4428308242 (mod 38654705664), clock 32, endpoint 133149431 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨4428308242, 38654705664⟩, 32, [], 32⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4428308242 38654705664 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 60236 (mod 524288): B = 4441136914 (mod 38654705664), clock 32, endpoint 133535162 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨4441136914, 38654705664⟩, 32, [], 32⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441136914 38654705664 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 60377 (mod 524288): B = 4451532562 (mod 38654705664), clock 32, endpoint 14871971 + 129140163 z. -/
def route397 : Chain :=
  ⟨⟨4451532562, 38654705664⟩, 32, [], 32⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451532562 38654705664 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 60419 (mod 524288): B = 4454629138 (mod 38654705664), clock 32, endpoint 401822525 + 3486784401 z. -/
def route398 : Chain :=
  ⟨⟨4454629138, 38654705664⟩, 32, [], 32⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4454629138 38654705664 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 60586 (mod 524288): B = 4466941714 (mod 38654705664), clock 32, endpoint 14923451 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨4466941714, 38654705664⟩, 32, [], 32⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4466941714 38654705664 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 60698 (mod 524288): B = 4475199250 (mod 38654705664), clock 32, endpoint 403678019 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨4475199250, 38654705664⟩, 32, [], 32⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475199250 38654705664 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 60855 (mod 524288): B = 4486774546 (mod 38654705664), clock 32, endpoint 1214166449 + 10460353203 z. -/
def route401 : Chain :=
  ⟨⟨4486774546, 38654705664⟩, 32, [], 32⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486774546 38654705664 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 61061 (mod 524288): B = 4501962514 (mod 38654705664), clock 32, endpoint 135364052 + 1162261467 z. -/
def route402 : Chain :=
  ⟨⟨4501962514, 38654705664⟩, 32, [], 32⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4501962514 38654705664 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 61106 (mod 524288): B = 4505280274 (mod 38654705664), clock 32, endpoint 45154604 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨4505280274, 38654705664⟩, 32, [], 32⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4505280274 38654705664 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 61659 (mod 524288): B = 4546051858 (mod 38654705664), clock 32, endpoint 410069162 + 3486784401 z. -/
def route404 : Chain :=
  ⟨⟨4546051858, 38654705664⟩, 32, [], 32⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4546051858 38654705664 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 62115 (mod 524288): B = 4579671826 (mod 38654705664), clock 32, endpoint 45900200 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨4579671826, 38654705664⟩, 32, [], 32⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579671826 38654705664 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 62191 (mod 524288): B = 4585275154 (mod 38654705664), clock 32, endpoint 45956360 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨4585275154, 38654705664⟩, 32, [], 32⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585275154 38654705664 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 62215 (mod 524288): B = 4587044626 (mod 38654705664), clock 32, endpoint 137922284 + 1162261467 z. -/
def route407 : Chain :=
  ⟨⟨4587044626, 38654705664⟩, 32, [], 32⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4587044626 38654705664 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 62356 (mod 524288): B = 4597440274 (mod 38654705664), clock 32, endpoint 15359429 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨4597440274, 38654705664⟩, 32, [], 32⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597440274 38654705664 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 62451 (mod 524288): B = 4604444434 (mod 38654705664), clock 32, endpoint 15382829 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨4604444434, 38654705664⟩, 32, [], 32⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4604444434 38654705664 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 62555 (mod 524288): B = 4612112146 (mod 38654705664), clock 32, endpoint 1248084065 + 10460353203 z. -/
def route410 : Chain :=
  ⟨⟨4612112146, 38654705664⟩, 32, [], 32⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4612112146 38654705664 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 62691 (mod 524288): B = 4622139154 (mod 38654705664), clock 32, endpoint 138977498 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨4622139154, 38654705664⟩, 32, [], 32⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622139154 38654705664 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 62781 (mod 524288): B = 4628774674 (mod 38654705664), clock 32, endpoint 46392338 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨4628774674, 38654705664⟩, 32, [], 32⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4628774674 38654705664 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 62787 (mod 524288): B = 4629217042 (mod 38654705664), clock 32, endpoint 417570941 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨4629217042, 38654705664⟩, 32, [], 32⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4629217042 38654705664 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 63671 (mod 524288): B = 4694392594 (mod 38654705664), clock 32, endpoint 141149999 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨4694392594, 38654705664⟩, 32, [], 32⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4694392594 38654705664 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 63837 (mod 524288): B = 4706631442 (mod 38654705664), clock 32, endpoint 47172665 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨4706631442, 38654705664⟩, 32, [], 32⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4706631442 38654705664 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 64327 (mod 524288): B = 4742758162 (mod 38654705664), clock 32, endpoint 142604246 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨4742758162, 38654705664⟩, 32, [], 32⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4742758162 38654705664 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 64470 (mod 524288): B = 4753301266 (mod 38654705664), clock 32, endpoint 428763755 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨4753301266, 38654705664⟩, 32, [], 32⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753301266 38654705664 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 64559 (mod 524288): B = 4759863058 (mod 38654705664), clock 32, endpoint 47706185 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨4759863058, 38654705664⟩, 32, [], 32⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4759863058 38654705664 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 64670 (mod 524288): B = 4768046866 (mod 38654705664), clock 32, endpoint 143364620 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨4768046866, 38654705664⟩, 32, [], 32⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768046866 38654705664 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 64760 (mod 524288): B = 4774682386 (mod 38654705664), clock 32, endpoint 47854712 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨4774682386, 38654705664⟩, 32, [], 32⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4774682386 38654705664 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 64798 (mod 524288): B = 4777484050 (mod 38654705664), clock 32, endpoint 47882792 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨4777484050, 38654705664⟩, 32, [], 32⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4777484050 38654705664 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 65117 (mod 524288): B = 4801003282 (mod 38654705664), clock 32, endpoint 144355547 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨4801003282, 38654705664⟩, 32, [], 32⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4801003282 38654705664 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 65398 (mod 524288): B = 4821720850 (mod 38654705664), clock 32, endpoint 434935433 + 3486784401 z. -/
def route423 : Chain :=
  ⟨⟨4821720850, 38654705664⟩, 32, [], 32⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821720850 38654705664 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 65505 (mod 524288): B = 4829609746 (mod 38654705664), clock 32, endpoint 16135076 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨4829609746, 38654705664⟩, 32, [], 32⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4829609746 38654705664 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 65666 (mod 524288): B = 4841479954 (mod 38654705664), clock 32, endpoint 145572590 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨4841479954, 38654705664⟩, 32, [], 32⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4841479954 38654705664 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 65693 (mod 524288): B = 4843470610 (mod 38654705664), clock 32, endpoint 436897334 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨4843470610, 38654705664⟩, 32, [], 32⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4843470610 38654705664 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 66002 (mod 524288): B = 4866252562 (mod 38654705664), clock 32, endpoint 146317448 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨4866252562, 38654705664⟩, 32, [], 32⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4866252562 38654705664 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 66173 (mod 524288): B = 4878860050 (mod 38654705664), clock 32, endpoint 146696528 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨4878860050, 38654705664⟩, 32, [], 32⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4878860050 38654705664 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 66314 (mod 524288): B = 4889255698 (mod 38654705664), clock 32, endpoint 16334345 + 129140163 z. -/
def route429 : Chain :=
  ⟨⟨4889255698, 38654705664⟩, 32, [], 32⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4889255698 38654705664 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 66436 (mod 524288): B = 4898250514 (mod 38654705664), clock 32, endpoint 16364396 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨4898250514, 38654705664⟩, 32, [], 32⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4898250514 38654705664 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 66777 (mod 524288): B = 4923391762 (mod 38654705664), clock 32, endpoint 49345166 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨4923391762, 38654705664⟩, 32, [], 32⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4923391762 38654705664 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 67096 (mod 524288): B = 4946910994 (mod 38654705664), clock 32, endpoint 148742669 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨4946910994, 38654705664⟩, 32, [], 32⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4946910994 38654705664 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 67112 (mod 524288): B = 4948090642 (mod 38654705664), clock 32, endpoint 16530905 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨4948090642, 38654705664⟩, 32, [], 32⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4948090642 38654705664 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 67434 (mod 524288): B = 4971831058 (mod 38654705664), clock 32, endpoint 448475879 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨4971831058, 38654705664⟩, 32, [], 32⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4971831058 38654705664 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 67556 (mod 524288): B = 4980825874 (mod 38654705664), clock 32, endpoint 49920806 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨4980825874, 38654705664⟩, 32, [], 32⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4980825874 38654705664 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 67629 (mod 524288): B = 4986208018 (mod 38654705664), clock 32, endpoint 149924243 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨4986208018, 38654705664⟩, 32, [], 32⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4986208018 38654705664 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 67667 (mod 524288): B = 4989009682 (mod 38654705664), clock 32, endpoint 150008483 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨4989009682, 38654705664⟩, 32, [], 32⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4989009682 38654705664 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 67683 (mod 524288): B = 4990189330 (mod 38654705664), clock 32, endpoint 150043952 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨4990189330, 38654705664⟩, 32, [], 32⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4990189330 38654705664 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 67691 (mod 524288): B = 4990779154 (mod 38654705664), clock 32, endpoint 450185060 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨4990779154, 38654705664⟩, 32, [], 32⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4990779154 38654705664 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 67776 (mod 524288): B = 4997046034 (mod 38654705664), clock 32, endpoint 50083373 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨4997046034, 38654705664⟩, 32, [], 32⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4997046034 38654705664 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 68128 (mod 524288): B = 5022998290 (mod 38654705664), clock 32, endpoint 50343482 + 387420489 z. -/
def route441 : Chain :=
  ⟨⟨5022998290, 38654705664⟩, 32, [], 32⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5022998290 38654705664 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 68219 (mod 524288): B = 5029707538 (mod 38654705664), clock 32, endpoint 151232177 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨5029707538, 38654705664⟩, 32, [], 32⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5029707538 38654705664 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 68244 (mod 524288): B = 5031550738 (mod 38654705664), clock 32, endpoint 16809734 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨5031550738, 38654705664⟩, 32, [], 32⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5031550738 38654705664 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 68285 (mod 524288): B = 5034573586 (mod 38654705664), clock 32, endpoint 151378490 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨5034573586, 38654705664⟩, 32, [], 32⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5034573586 38654705664 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 68410 (mod 524288): B = 5043789586 (mod 38654705664), clock 32, endpoint 454966778 + 3486784401 z. -/
def route445 : Chain :=
  ⟨⟨5043789586, 38654705664⟩, 32, [], 32⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5043789586 38654705664 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 68770 (mod 524288): B = 5070331666 (mod 38654705664), clock 32, endpoint 1372082888 + 10460353203 z. -/
def route446 : Chain :=
  ⟨⟨5070331666, 38654705664⟩, 32, [], 32⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5070331666 38654705664 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 69413 (mod 524288): B = 5117738770 (mod 38654705664), clock 32, endpoint 461637245 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨5117738770, 38654705664⟩, 32, [], 32⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5117738770 38654705664 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 69470 (mod 524288): B = 5121941266 (mod 38654705664), clock 32, endpoint 462016325 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨5121941266, 38654705664⟩, 32, [], 32⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5121941266 38654705664 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 69665 (mod 524288): B = 5136318226 (mod 38654705664), clock 32, endpoint 154437725 + 1162261467 z. -/
def route449 : Chain :=
  ⟨⟨5136318226, 38654705664⟩, 32, [], 32⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5136318226 38654705664 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 69751 (mod 524288): B = 5142658834 (mod 38654705664), clock 32, endpoint 12524898152 + 94143178827 z. -/
def route450 : Chain :=
  ⟨⟨5142658834, 38654705664⟩, 32, [], 32⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5142658834 38654705664 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 69789 (mod 524288): B = 5145460498 (mod 38654705664), clock 32, endpoint 1392413510 + 10460353203 z. -/
def route451 : Chain :=
  ⟨⟨5145460498, 38654705664⟩, 32, [], 32⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5145460498 38654705664 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 70014 (mod 524288): B = 5162049298 (mod 38654705664), clock 32, endpoint 155211401 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨5162049298, 38654705664⟩, 32, [], 32⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5162049298 38654705664 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 70131 (mod 524288): B = 5170675474 (mod 38654705664), clock 32, endpoint 155470772 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨5170675474, 38654705664⟩, 32, [], 32⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5170675474 38654705664 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 70328 (mod 524288): B = 5185199890 (mod 38654705664), clock 32, endpoint 155907488 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨5185199890, 38654705664⟩, 32, [], 32⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5185199890 38654705664 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 70994 (mod 524288): B = 5234302738 (mod 38654705664), clock 32, endpoint 157383902 + 1162261467 z. -/
def route455 : Chain :=
  ⟨⟨5234302738, 38654705664⟩, 32, [], 32⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5234302738 38654705664 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 71111 (mod 524288): B = 5242928914 (mod 38654705664), clock 32, endpoint 157643273 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨5242928914, 38654705664⟩, 32, [], 32⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5242928914 38654705664 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 71125 (mod 524288): B = 5243961106 (mod 38654705664), clock 32, endpoint 52558103 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨5243961106, 38654705664⟩, 32, [], 32⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5243961106 38654705664 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 71389 (mod 524288): B = 5263425298 (mod 38654705664), clock 32, endpoint 474778658 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨5263425298, 38654705664⟩, 32, [], 32⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5263425298 38654705664 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 71396 (mod 524288): B = 5263941394 (mod 38654705664), clock 32, endpoint 158275073 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨5263941394, 38654705664⟩, 32, [], 32⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5263941394 38654705664 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 71400 (mod 524288): B = 5264236306 (mod 38654705664), clock 32, endpoint 52761314 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨5264236306, 38654705664⟩, 32, [], 32⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5264236306 38654705664 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 71611 (mod 524288): B = 5279792914 (mod 38654705664), clock 32, endpoint 476255072 + 3486784401 z. -/
def route461 : Chain :=
  ⟨⟨5279792914, 38654705664⟩, 32, [], 32⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5279792914 38654705664 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 71787 (mod 524288): B = 5292769042 (mod 38654705664), clock 32, endpoint 1432276688 + 10460353203 z. -/
def route462 : Chain :=
  ⟨⟨5292769042, 38654705664⟩, 32, [], 32⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5292769042 38654705664 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 72086 (mod 524288): B = 5314813714 (mod 38654705664), clock 32, endpoint 53268230 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨5314813714, 38654705664⟩, 32, [], 32⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5314813714 38654705664 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 72110 (mod 524288): B = 5316583186 (mod 38654705664), clock 32, endpoint 159857894 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨5316583186, 38654705664⟩, 32, [], 32⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5316583186 38654705664 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 72200 (mod 524288): B = 5323218706 (mod 38654705664), clock 32, endpoint 53352470 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨5323218706, 38654705664⟩, 32, [], 32⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5323218706 38654705664 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 72315 (mod 524288): B = 5331697426 (mod 38654705664), clock 32, endpoint 480937034 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨5331697426, 38654705664⟩, 32, [], 32⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5331697426 38654705664 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 72659 (mod 524288): B = 5357059858 (mod 38654705664), clock 32, endpoint 161074937 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨5357059858, 38654705664⟩, 32, [], 32⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5357059858 38654705664 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 72714 (mod 524288): B = 5361114898 (mod 38654705664), clock 32, endpoint 53732288 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨5361114898, 38654705664⟩, 32, [], 32⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5361114898 38654705664 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 72813 (mod 524288): B = 5368413970 (mod 38654705664), clock 32, endpoint 484248989 + 3486784401 z. -/
def route469 : Chain :=
  ⟨⟨5368413970, 38654705664⟩, 32, [], 32⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5368413970 38654705664 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 72999 (mod 524288): B = 5382127378 (mod 38654705664), clock 32, endpoint 53942888 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨5382127378, 38654705664⟩, 32, [], 32⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5382127378 38654705664 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 73128 (mod 524288): B = 5391638290 (mod 38654705664), clock 32, endpoint 162114635 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨5391638290, 38654705664⟩, 32, [], 32⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5391638290 38654705664 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 73199 (mod 524288): B = 5396872978 (mod 38654705664), clock 32, endpoint 54090677 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨5396872978, 38654705664⟩, 32, [], 32⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5396872978 38654705664 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 73275 (mod 524288): B = 5402476306 (mod 38654705664), clock 32, endpoint 487321526 + 3486784401 z. -/
def route473 : Chain :=
  ⟨⟨5402476306, 38654705664⟩, 32, [], 32⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402476306 38654705664 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 73660 (mod 524288): B = 5430861586 (mod 38654705664), clock 32, endpoint 163293995 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨5430861586, 38654705664⟩, 32, [], 32⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430861586 38654705664 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 73709 (mod 524288): B = 5434474258 (mod 38654705664), clock 32, endpoint 13235611916 + 94143178827 z. -/
def route475 : Chain :=
  ⟨⟨5434474258, 38654705664⟩, 32, [], 32⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5434474258 38654705664 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 73880 (mod 524288): B = 5447081746 (mod 38654705664), clock 32, endpoint 1474035266 + 10460353203 z. -/
def route476 : Chain :=
  ⟨⟨5447081746, 38654705664⟩, 32, [], 32⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5447081746 38654705664 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 74017 (mod 524288): B = 5457182482 (mod 38654705664), clock 32, endpoint 54695135 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨5457182482, 38654705664⟩, 32, [], 32⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5457182482 38654705664 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 74061 (mod 524288): B = 5460426514 (mod 38654705664), clock 32, endpoint 1477646489 + 10460353203 z. -/
def route478 : Chain :=
  ⟨⟨5460426514, 38654705664⟩, 32, [], 32⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5460426514 38654705664 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 74084 (mod 524288): B = 5462122258 (mod 38654705664), clock 32, endpoint 54744644 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨5462122258, 38654705664⟩, 32, [], 32⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5462122258 38654705664 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 74160 (mod 524288): B = 5467725586 (mod 38654705664), clock 32, endpoint 54800804 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨5467725586, 38654705664⟩, 32, [], 32⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5467725586 38654705664 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 74325 (mod 524288): B = 5479890706 (mod 38654705664), clock 32, endpoint 18307577 + 129140163 z. -/
def route481 : Chain :=
  ⟨⟨5479890706, 38654705664⟩, 32, [], 32⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5479890706 38654705664 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 74421 (mod 524288): B = 5486968594 (mod 38654705664), clock 32, endpoint 4454487128 + 31381059609 z. -/
def route482 : Chain :=
  ⟨⟨5486968594, 38654705664⟩, 32, [], 32⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5486968594 38654705664 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 74594 (mod 524288): B = 5499723538 (mod 38654705664), clock 32, endpoint 496093553 + 3486784401 z. -/
def route483 : Chain :=
  ⟨⟨5499723538, 38654705664⟩, 32, [], 32⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5499723538 38654705664 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 74660 (mod 524288): B = 5504589586 (mod 38654705664), clock 32, endpoint 165510830 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨5504589586, 38654705664⟩, 32, [], 32⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504589586 38654705664 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 74693 (mod 524288): B = 5507022610 (mod 38654705664), clock 32, endpoint 55194662 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨5507022610, 38654705664⟩, 32, [], 32⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507022610 38654705664 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 74769 (mod 524288): B = 5512625938 (mod 38654705664), clock 32, endpoint 55250822 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨5512625938, 38654705664⟩, 32, [], 32⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5512625938 38654705664 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 74936 (mod 524288): B = 5524938514 (mod 38654705664), clock 32, endpoint 166122677 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨5524938514, 38654705664⟩, 32, [], 32⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5524938514 38654705664 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 75069 (mod 524288): B = 5534744338 (mod 38654705664), clock 32, endpoint 166417517 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨5534744338, 38654705664⟩, 32, [], 32⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5534744338 38654705664 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 75178 (mod 524288): B = 5542780690 (mod 38654705664), clock 32, endpoint 55553051 + 387420489 z. -/
def route489 : Chain :=
  ⟨⟨5542780690, 38654705664⟩, 32, [], 32⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5542780690 38654705664 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 75400 (mod 524288): B = 5559148306 (mod 38654705664), clock 32, endpoint 18572366 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨5559148306, 38654705664⟩, 32, [], 32⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5559148306 38654705664 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 75618 (mod 524288): B = 5575221010 (mod 38654705664), clock 32, endpoint 167634560 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨5575221010, 38654705664⟩, 32, [], 32⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575221010 38654705664 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 75637 (mod 524288): B = 5576621842 (mod 38654705664), clock 32, endpoint 167676680 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨5576621842, 38654705664⟩, 32, [], 32⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5576621842 38654705664 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 75970 (mod 524288): B = 5601173266 (mod 38654705664), clock 32, endpoint 168414887 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨5601173266, 38654705664⟩, 32, [], 32⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5601173266 38654705664 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 75989 (mod 524288): B = 5602574098 (mod 38654705664), clock 32, endpoint 168457007 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨5602574098, 38654705664⟩, 32, [], 32⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602574098 38654705664 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 76068 (mod 524288): B = 5608398610 (mod 38654705664), clock 32, endpoint 168632138 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨5608398610, 38654705664⟩, 32, [], 32⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5608398610 38654705664 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 76082 (mod 524288): B = 5609430802 (mod 38654705664), clock 32, endpoint 56221058 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨5609430802, 38654705664⟩, 32, [], 32⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5609430802 38654705664 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 76247 (mod 524288): B = 5621595922 (mod 38654705664), clock 32, endpoint 18780995 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨5621595922, 38654705664⟩, 32, [], 32⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5621595922 38654705664 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 76376 (mod 524288): B = 5631106834 (mod 38654705664), clock 32, endpoint 56438309 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨5631106834, 38654705664⟩, 32, [], 32⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5631106834 38654705664 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 76387 (mod 524288): B = 5631917842 (mod 38654705664), clock 32, endpoint 508017926 + 3486784401 z. -/
def route499 : Chain :=
  ⟨⟨5631917842, 38654705664⟩, 32, [], 32⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5631917842 38654705664 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 76663 (mod 524288): B = 5652266770 (mod 38654705664), clock 32, endpoint 509853467 + 3486784401 z. -/
def route500 : Chain :=
  ⟨⟨5652266770, 38654705664⟩, 32, [], 32⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5652266770 38654705664 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 77048 (mod 524288): B = 5680652050 (mod 38654705664), clock 32, endpoint 170804639 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨5680652050, 38654705664⟩, 32, [], 32⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5680652050 38654705664 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 77071 (mod 524288): B = 5682347794 (mod 38654705664), clock 32, endpoint 56951876 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨5682347794, 38654705664⟩, 32, [], 32⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5682347794 38654705664 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 77128 (mod 524288): B = 5686550290 (mod 38654705664), clock 32, endpoint 56993996 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨5686550290, 38654705664⟩, 32, [], 32⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5686550290 38654705664 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 77161 (mod 524288): B = 5688983314 (mod 38654705664), clock 32, endpoint 513165422 + 3486784401 z. -/
def route504 : Chain :=
  ⟨⟨5688983314, 38654705664⟩, 32, [], 32⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5688983314 38654705664 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 77635 (mod 524288): B = 5723930386 (mod 38654705664), clock 32, endpoint 172105922 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨5723930386, 38654705664⟩, 32, [], 32⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5723930386 38654705664 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 77676 (mod 524288): B = 5726953234 (mod 38654705664), clock 32, endpoint 172196813 + 1162261467 z. -/
def route506 : Chain :=
  ⟨⟨5726953234, 38654705664⟩, 32, [], 32⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5726953234 38654705664 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 77698 (mod 524288): B = 5728575250 (mod 38654705664), clock 32, endpoint 1550210240 + 10460353203 z. -/
def route507 : Chain :=
  ⟨⟨5728575250, 38654705664⟩, 32, [], 32⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5728575250 38654705664 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 77914 (mod 524288): B = 5744500498 (mod 38654705664), clock 32, endpoint 172724420 + 1162261467 z. -/
def route508 : Chain :=
  ⟨⟨5744500498, 38654705664⟩, 32, [], 32⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5744500498 38654705664 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 77933 (mod 524288): B = 5745901330 (mod 38654705664), clock 32, endpoint 172766540 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨5745901330, 38654705664⟩, 32, [], 32⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5745901330 38654705664 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 78362 (mod 524288): B = 5777530642 (mod 38654705664), clock 32, endpoint 521152688 + 3486784401 z. -/
def route510 : Chain :=
  ⟨⟨5777530642, 38654705664⟩, 32, [], 32⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777530642 38654705664 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 78366 (mod 524288): B = 5777825554 (mod 38654705664), clock 32, endpoint 521179292 + 3486784401 z. -/
def route511 : Chain :=
  ⟨⟨5777825554, 38654705664⟩, 32, [], 32⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777825554 38654705664 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 78412 (mod 524288): B = 5781217042 (mod 38654705664), clock 32, endpoint 57942803 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨5781217042, 38654705664⟩, 32, [], 32⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5781217042 38654705664 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 78568 (mod 524288): B = 5792718610 (mod 38654705664), clock 32, endpoint 19352693 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨5792718610, 38654705664⟩, 32, [], 32⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5792718610 38654705664 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 78615 (mod 524288): B = 5796183826 (mod 38654705664), clock 32, endpoint 174278423 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨5796183826, 38654705664⟩, 32, [], 32⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5796183826 38654705664 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 78632 (mod 524288): B = 5797437202 (mod 38654705664), clock 32, endpoint 522948332 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨5797437202, 38654705664⟩, 32, [], 32⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5797437202 38654705664 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 78727 (mod 524288): B = 5804441362 (mod 38654705664), clock 32, endpoint 58175570 + 387420489 z. -/
def route516 : Chain :=
  ⟨⟨5804441362, 38654705664⟩, 32, [], 32⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804441362 38654705664 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 79136 (mod 524288): B = 5834596114 (mod 38654705664), clock 32, endpoint 58477799 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨5834596114, 38654705664⟩, 32, [], 32⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5834596114 38654705664 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 79262 (mod 524288): B = 5843885842 (mod 38654705664), clock 32, endpoint 175712717 + 1162261467 z. -/
def route518 : Chain :=
  ⟨⟨5843885842, 38654705664⟩, 32, [], 32⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5843885842 38654705664 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 79798 (mod 524288): B = 5883404050 (mod 38654705664), clock 32, endpoint 176900942 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨5883404050, 38654705664⟩, 32, [], 32⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5883404050 38654705664 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 79922 (mod 524288): B = 5892546322 (mod 38654705664), clock 32, endpoint 531527489 + 3486784401 z. -/
def route520 : Chain :=
  ⟨⟨5892546322, 38654705664⟩, 32, [], 32⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5892546322 38654705664 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 80097 (mod 524288): B = 5905448722 (mod 38654705664), clock 32, endpoint 59187926 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨5905448722, 38654705664⟩, 32, [], 32⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905448722 38654705664 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 80490 (mod 524288): B = 5934423826 (mod 38654705664), clock 32, endpoint 535304981 + 3486784401 z. -/
def route522 : Chain :=
  ⟨⟨5934423826, 38654705664⟩, 32, [], 32⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5934423826 38654705664 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 80621 (mod 524288): B = 5944082194 (mod 38654705664), clock 32, endpoint 536176199 + 3486784401 z. -/
def route523 : Chain :=
  ⟨⟨5944082194, 38654705664⟩, 32, [], 32⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5944082194 38654705664 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 80720 (mod 524288): B = 5951381266 (mod 38654705664), clock 32, endpoint 1610503796 + 10460353203 z. -/
def route524 : Chain :=
  ⟨⟨5951381266, 38654705664⟩, 32, [], 32⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5951381266 38654705664 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 80759 (mod 524288): B = 5954256658 (mod 38654705664), clock 32, endpoint 1611281909 + 10460353203 z. -/
def route525 : Chain :=
  ⟨⟨5954256658, 38654705664⟩, 32, [], 32⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954256658 38654705664 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 80892 (mod 524288): B = 5964062482 (mod 38654705664), clock 32, endpoint 1613935469 + 10460353203 z. -/
def route526 : Chain :=
  ⟨⟨5964062482, 38654705664⟩, 32, [], 32⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5964062482 38654705664 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 80946 (mod 524288): B = 5968043794 (mod 38654705664), clock 32, endpoint 179445872 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨5968043794, 38654705664⟩, 32, [], 32⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968043794 38654705664 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 81057 (mod 524288): B = 5976227602 (mod 38654705664), clock 32, endpoint 179691941 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨5976227602, 38654705664⟩, 32, [], 32⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5976227602 38654705664 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 81086 (mod 524288): B = 5978365714 (mod 38654705664), clock 32, endpoint 59918744 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨5978365714, 38654705664⟩, 32, [], 32⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5978365714 38654705664 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 81316 (mod 524288): B = 5995323154 (mod 38654705664), clock 32, endpoint 180266102 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨5995323154, 38654705664⟩, 32, [], 32⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995323154 38654705664 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 81363 (mod 524288): B = 5998788370 (mod 38654705664), clock 32, endpoint 541110881 + 3486784401 z. -/
def route531 : Chain :=
  ⟨⟨5998788370, 38654705664⟩, 32, [], 32⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5998788370 38654705664 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 81705 (mod 524288): B = 6024003346 (mod 38654705664), clock 32, endpoint 60376151 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨6024003346, 38654705664⟩, 32, [], 32⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6024003346 38654705664 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 81755 (mod 524288): B = 6027689746 (mod 38654705664), clock 32, endpoint 14680382753 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨6027689746, 38654705664⟩, 32, [], 32⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6027689746 38654705664 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 81929 (mod 524288): B = 6040518418 (mod 38654705664), clock 32, endpoint 181625024 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨6040518418, 38654705664⟩, 32, [], 32⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6040518418 38654705664 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 82019 (mod 524288): B = 6047153938 (mod 38654705664), clock 32, endpoint 60608180 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨6047153938, 38654705664⟩, 32, [], 32⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6047153938 38654705664 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 82119 (mod 524288): B = 6054526738 (mod 38654705664), clock 32, endpoint 182046224 + 1162261467 z. -/
def route536 : Chain :=
  ⟨⟨6054526738, 38654705664⟩, 32, [], 32⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6054526738 38654705664 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 82469 (mod 524288): B = 6080331538 (mod 38654705664), clock 32, endpoint 548466347 + 3486784401 z. -/
def route537 : Chain :=
  ⟨⟨6080331538, 38654705664⟩, 32, [], 32⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6080331538 38654705664 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 82514 (mod 524288): B = 6083649298 (mod 38654705664), clock 32, endpoint 1646296859 + 10460353203 z. -/
def route538 : Chain :=
  ⟨⟨6083649298, 38654705664⟩, 32, [], 32⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6083649298 38654705664 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 82562 (mod 524288): B = 6087188242 (mod 38654705664), clock 32, endpoint 549084845 + 3486784401 z. -/
def route539 : Chain :=
  ⟨⟨6087188242, 38654705664⟩, 32, [], 32⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087188242 38654705664 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 82573 (mod 524288): B = 6087999250 (mod 38654705664), clock 32, endpoint 183052667 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨6087999250, 38654705664⟩, 32, [], 32⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087999250 38654705664 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 82595 (mod 524288): B = 6089621266 (mod 38654705664), clock 32, endpoint 183101438 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨6089621266, 38654705664⟩, 32, [], 32⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6089621266 38654705664 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 82685 (mod 524288): B = 6096256786 (mod 38654705664), clock 32, endpoint 61100318 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨6096256786, 38654705664⟩, 32, [], 32⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6096256786 38654705664 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 83125 (mod 524288): B = 6128697106 (mod 38654705664), clock 32, endpoint 1658487251 + 10460353203 z. -/
def route543 : Chain :=
  ⟨⟨6128697106, 38654705664⟩, 32, [], 32⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6128697106 38654705664 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 83147 (mod 524288): B = 6130319122 (mod 38654705664), clock 32, endpoint 184325132 + 1162261467 z. -/
def route544 : Chain :=
  ⟨⟨6130319122, 38654705664⟩, 32, [], 32⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6130319122 38654705664 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 83254 (mod 524288): B = 6138208018 (mod 38654705664), clock 32, endpoint 1661060999 + 10460353203 z. -/
def route545 : Chain :=
  ⟨⟨6138208018, 38654705664⟩, 32, [], 32⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6138208018 38654705664 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 83266 (mod 524288): B = 6139092754 (mod 38654705664), clock 32, endpoint 553766807 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨6139092754, 38654705664⟩, 32, [], 32⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6139092754 38654705664 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 83487 (mod 524288): B = 6155386642 (mod 38654705664), clock 32, endpoint 20564318 + 129140163 z. -/
def route547 : Chain :=
  ⟨⟨6155386642, 38654705664⟩, 32, [], 32⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6155386642 38654705664 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 83698 (mod 524288): B = 6170943250 (mod 38654705664), clock 32, endpoint 1669919483 + 10460353203 z. -/
def route548 : Chain :=
  ⟨⟨6170943250, 38654705664⟩, 32, [], 32⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6170943250 38654705664 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 83962 (mod 524288): B = 6190407442 (mod 38654705664), clock 32, endpoint 186131855 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨6190407442, 38654705664⟩, 32, [], 32⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6190407442 38654705664 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 84017 (mod 524288): B = 6194462482 (mod 38654705664), clock 32, endpoint 62084594 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨6194462482, 38654705664⟩, 32, [], 32⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6194462482 38654705664 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 84019 (mod 524288): B = 6194609938 (mod 38654705664), clock 32, endpoint 20695358 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨6194609938, 38654705664⟩, 32, [], 32⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6194609938 38654705664 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 84083 (mod 524288): B = 6199328530 (mod 38654705664), clock 32, endpoint 62133365 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨6199328530, 38654705664⟩, 32, [], 32⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6199328530 38654705664 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 84140 (mod 524288): B = 6203531026 (mod 38654705664), clock 32, endpoint 62175485 + 387420489 z. -/
def route553 : Chain :=
  ⟨⟨6203531026, 38654705664⟩, 32, [], 32⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6203531026 38654705664 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 84290 (mod 524288): B = 6214590226 (mod 38654705664), clock 32, endpoint 1681730795 + 10460353203 z. -/
def route554 : Chain :=
  ⟨⟨6214590226, 38654705664⟩, 32, [], 32⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6214590226 38654705664 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 84296 (mod 524288): B = 6215032594 (mod 38654705664), clock 32, endpoint 20763587 + 129140163 z. -/
def route555 : Chain :=
  ⟨⟨6215032594, 38654705664⟩, 32, [], 32⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215032594 38654705664 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 84346 (mod 524288): B = 6218718994 (mod 38654705664), clock 32, endpoint 1682848082 + 10460353203 z. -/
def route556 : Chain :=
  ⟨⟨6218718994, 38654705664⟩, 32, [], 32⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6218718994 38654705664 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 84505 (mod 524288): B = 6230441746 (mod 38654705664), clock 32, endpoint 20815067 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨6230441746, 38654705664⟩, 32, [], 32⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6230441746 38654705664 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 84593 (mod 524288): B = 6236929810 (mod 38654705664), clock 32, endpoint 187530680 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨6236929810, 38654705664⟩, 32, [], 32⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6236929810 38654705664 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 84717 (mod 524288): B = 6246072082 (mod 38654705664), clock 32, endpoint 1690250105 + 10460353203 z. -/
def route559 : Chain :=
  ⟨⟨6246072082, 38654705664⟩, 32, [], 32⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6246072082 38654705664 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 84763 (mod 524288): B = 6249463570 (mod 38654705664), clock 32, endpoint 563722625 + 3486784401 z. -/
def route560 : Chain :=
  ⟨⟨6249463570, 38654705664⟩, 32, [], 32⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6249463570 38654705664 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 84980 (mod 524288): B = 6265462546 (mod 38654705664), clock 32, endpoint 20932067 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨6265462546, 38654705664⟩, 32, [], 32⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6265462546 38654705664 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 85035 (mod 524288): B = 6269517586 (mod 38654705664), clock 32, endpoint 62836841 + 387420489 z. -/
def route562 : Chain :=
  ⟨⟨6269517586, 38654705664⟩, 32, [], 32⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6269517586 38654705664 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 85295 (mod 524288): B = 6288686866 (mod 38654705664), clock 32, endpoint 21009656 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨6288686866, 38654705664⟩, 32, [], 32⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6288686866 38654705664 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 85317 (mod 524288): B = 6290308882 (mod 38654705664), clock 32, endpoint 567407009 + 3486784401 z. -/
def route564 : Chain :=
  ⟨⟨6290308882, 38654705664⟩, 32, [], 32⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290308882 38654705664 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 85416 (mod 524288): B = 6297607954 (mod 38654705664), clock 32, endpoint 568065413 + 3486784401 z. -/
def route565 : Chain :=
  ⟨⟨6297607954, 38654705664⟩, 32, [], 32⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6297607954 38654705664 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 85781 (mod 524288): B = 6324518674 (mod 38654705664), clock 32, endpoint 570492848 + 3486784401 z. -/
def route566 : Chain :=
  ⟨⟨6324518674, 38654705664⟩, 32, [], 32⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6324518674 38654705664 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 85906 (mod 524288): B = 6333734674 (mod 38654705664), clock 32, endpoint 190441388 + 1162261467 z. -/
def route567 : Chain :=
  ⟨⟨6333734674, 38654705664⟩, 32, [], 32⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6333734674 38654705664 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 85941 (mod 524288): B = 6336315154 (mod 38654705664), clock 32, endpoint 190518977 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨6336315154, 38654705664⟩, 32, [], 32⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6336315154 38654705664 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 86077 (mod 524288): B = 6346342162 (mod 38654705664), clock 32, endpoint 190820468 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨6346342162, 38654705664⟩, 32, [], 32⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6346342162 38654705664 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 86325 (mod 524288): B = 6364626706 (mod 38654705664), clock 32, endpoint 1722332180 + 10460353203 z. -/
def route570 : Chain :=
  ⟨⟨6364626706, 38654705664⟩, 32, [], 32⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6364626706 38654705664 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 86548 (mod 524288): B = 6381068050 (mod 38654705664), clock 32, endpoint 575593796 + 3486784401 z. -/
def route571 : Chain :=
  ⟨⟨6381068050, 38654705664⟩, 32, [], 32⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6381068050 38654705664 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 86852 (mod 524288): B = 6403481362 (mod 38654705664), clock 32, endpoint 64179506 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨6403481362, 38654705664⟩, 32, [], 32⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403481362 38654705664 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 86853 (mod 524288): B = 6403555090 (mod 38654705664), clock 32, endpoint 577622198 + 3486784401 z. -/
def route573 : Chain :=
  ⟨⟨6403555090, 38654705664⟩, 32, [], 32⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403555090 38654705664 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 86902 (mod 524288): B = 6407167762 (mod 38654705664), clock 32, endpoint 192649358 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨6407167762, 38654705664⟩, 32, [], 32⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6407167762 38654705664 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 86910 (mod 524288): B = 6407757586 (mod 38654705664), clock 32, endpoint 578001278 + 3486784401 z. -/
def route575 : Chain :=
  ⟨⟨6407757586, 38654705664⟩, 32, [], 32⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6407757586 38654705664 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 86995 (mod 524288): B = 6414024466 (mod 38654705664), clock 32, endpoint 64285175 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨6414024466, 38654705664⟩, 32, [], 32⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6414024466 38654705664 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 87023 (mod 524288): B = 6416088850 (mod 38654705664), clock 32, endpoint 64305866 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨6416088850, 38654705664⟩, 32, [], 32⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6416088850 38654705664 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 87038 (mod 524288): B = 6417194770 (mod 38654705664), clock 32, endpoint 192950849 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨6417194770, 38654705664⟩, 32, [], 32⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6417194770 38654705664 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 87057 (mod 524288): B = 6418595602 (mod 38654705664), clock 32, endpoint 192992969 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨6418595602, 38654705664⟩, 32, [], 32⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6418595602 38654705664 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 87067 (mod 524288): B = 6419332882 (mod 38654705664), clock 32, endpoint 5211408665 + 31381059609 z. -/
def route580 : Chain :=
  ⟨⟨6419332882, 38654705664⟩, 32, [], 32⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6419332882 38654705664 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 87243 (mod 524288): B = 6432309010 (mod 38654705664), clock 32, endpoint 580215899 + 3486784401 z. -/
def route581 : Chain :=
  ⟨⟨6432309010, 38654705664⟩, 32, [], 32⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6432309010 38654705664 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 87435 (mod 524288): B = 6446464786 (mod 38654705664), clock 32, endpoint 1744478390 + 10460353203 z. -/
def route582 : Chain :=
  ⟨⟨6446464786, 38654705664⟩, 32, [], 32⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6446464786 38654705664 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 87642 (mod 524288): B = 6461726482 (mod 38654705664), clock 32, endpoint 64763273 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨6461726482, 38654705664⟩, 32, [], 32⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6461726482 38654705664 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 87908 (mod 524288): B = 6481338130 (mod 38654705664), clock 32, endpoint 64959833 + 387420489 z. -/
def route584 : Chain :=
  ⟨⟨6481338130, 38654705664⟩, 32, [], 32⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6481338130 38654705664 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 87940 (mod 524288): B = 6483697426 (mod 38654705664), clock 32, endpoint 7220387 + 43046721 z. -/
def route585 : Chain :=
  ⟨⟨6483697426, 38654705664⟩, 32, [], 32⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6483697426 38654705664 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 87974 (mod 524288): B = 6486204178 (mod 38654705664), clock 32, endpoint 195025808 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨6486204178, 38654705664⟩, 32, [], 32⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6486204178 38654705664 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 88254 (mod 524288): B = 6506848018 (mod 38654705664), clock 32, endpoint 21738503 + 129140163 z. -/
def route587 : Chain :=
  ⟨⟨6506848018, 38654705664⟩, 32, [], 32⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6506848018 38654705664 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 88299 (mod 524288): B = 6510165778 (mod 38654705664), clock 32, endpoint 587238842 + 3486784401 z. -/
def route588 : Chain :=
  ⟨⟨6510165778, 38654705664⟩, 32, [], 32⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510165778 38654705664 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 88307 (mod 524288): B = 6510755602 (mod 38654705664), clock 32, endpoint 65254673 + 387420489 z. -/
def route589 : Chain :=
  ⟨⟨6510755602, 38654705664⟩, 32, [], 32⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510755602 38654705664 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 88520 (mod 524288): B = 6526459666 (mod 38654705664), clock 32, endpoint 21804023 + 129140163 z. -/
def route590 : Chain :=
  ⟨⟨6526459666, 38654705664⟩, 32, [], 32⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6526459666 38654705664 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 88622 (mod 524288): B = 6533979922 (mod 38654705664), clock 32, endpoint 65487440 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨6533979922, 38654705664⟩, 32, [], 32⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6533979922 38654705664 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 88759 (mod 524288): B = 6544080658 (mod 38654705664), clock 32, endpoint 590298077 + 3486784401 z. -/
def route592 : Chain :=
  ⟨⟨6544080658, 38654705664⟩, 32, [], 32⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6544080658 38654705664 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 88938 (mod 524288): B = 6557277970 (mod 38654705664), clock 32, endpoint 197162840 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨6557277970, 38654705664⟩, 32, [], 32⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6557277970 38654705664 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 88945 (mod 524288): B = 6557794066 (mod 38654705664), clock 32, endpoint 65726120 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨6557794066, 38654705664⟩, 32, [], 32⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6557794066 38654705664 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 88989 (mod 524288): B = 6561038098 (mod 38654705664), clock 32, endpoint 1775483084 + 10460353203 z. -/
def route595 : Chain :=
  ⟨⟨6561038098, 38654705664⟩, 32, [], 32⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6561038098 38654705664 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 88993 (mod 524288): B = 6561333010 (mod 38654705664), clock 32, endpoint 65761589 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨6561333010, 38654705664⟩, 32, [], 32⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6561333010 38654705664 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 89050 (mod 524288): B = 6565535506 (mod 38654705664), clock 32, endpoint 65803709 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨6565535506, 38654705664⟩, 32, [], 32⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6565535506 38654705664 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 89364 (mod 524288): B = 6588686098 (mod 38654705664), clock 32, endpoint 66035738 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨6588686098, 38654705664⟩, 32, [], 32⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6588686098 38654705664 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 89471 (mod 524288): B = 6596574994 (mod 38654705664), clock 32, endpoint 7346090 + 43046721 z. -/
def route599 : Chain :=
  ⟨⟨6596574994, 38654705664⟩, 32, [], 32⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6596574994 38654705664 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 89492 (mod 524288): B = 6598123282 (mod 38654705664), clock 32, endpoint 198390971 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨6598123282, 38654705664⟩, 32, [], 32⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6598123282 38654705664 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 89607 (mod 524288): B = 6606602002 (mod 38654705664), clock 32, endpoint 198645905 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨6606602002, 38654705664⟩, 32, [], 32⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6606602002 38654705664 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 89735 (mod 524288): B = 6616039186 (mod 38654705664), clock 32, endpoint 66309887 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨6616039186, 38654705664⟩, 32, [], 32⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6616039186 38654705664 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 89739 (mod 524288): B = 6616334098 (mod 38654705664), clock 32, endpoint 596815580 + 3486784401 z. -/
def route603 : Chain :=
  ⟨⟨6616334098, 38654705664⟩, 32, [], 32⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6616334098 38654705664 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 90092 (mod 524288): B = 6642360082 (mod 38654705664), clock 32, endpoint 199721072 + 1162261467 z. -/
def route604 : Chain :=
  ⟨⟨6642360082, 38654705664⟩, 32, [], 32⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6642360082 38654705664 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 90232 (mod 524288): B = 6652682002 (mod 38654705664), clock 32, endpoint 200031428 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨6652682002, 38654705664⟩, 32, [], 32⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6652682002 38654705664 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 90282 (mod 524288): B = 6656368402 (mod 38654705664), clock 32, endpoint 200142272 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨6656368402, 38654705664⟩, 32, [], 32⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6656368402 38654705664 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 90286 (mod 524288): B = 6656663314 (mod 38654705664), clock 32, endpoint 66717047 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨6656663314, 38654705664⟩, 32, [], 32⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6656663314 38654705664 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 90335 (mod 524288): B = 6660275986 (mod 38654705664), clock 32, endpoint 5407013594 + 31381059609 z. -/
def route608 : Chain :=
  ⟨⟨6660275986, 38654705664⟩, 32, [], 32⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6660275986 38654705664 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 90435 (mod 524288): B = 6667648786 (mod 38654705664), clock 32, endpoint 200481446 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨6667648786, 38654705664⟩, 32, [], 32⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6667648786 38654705664 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 90690 (mod 524288): B = 6686449426 (mod 38654705664), clock 32, endpoint 1809420653 + 10460353203 z. -/
def route610 : Chain :=
  ⟨⟨6686449426, 38654705664⟩, 32, [], 32⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6686449426 38654705664 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 90898 (mod 524288): B = 6701784850 (mod 38654705664), clock 32, endpoint 201507842 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨6701784850, 38654705664⟩, 32, [], 32⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6701784850 38654705664 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 90917 (mod 524288): B = 6703185682 (mod 38654705664), clock 32, endpoint 201549962 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨6703185682, 38654705664⟩, 32, [], 32⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703185682 38654705664 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 91015 (mod 524288): B = 6710411026 (mod 38654705664), clock 32, endpoint 201767213 + 1162261467 z. -/
def route613 : Chain :=
  ⟨⟨6710411026, 38654705664⟩, 32, [], 32⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6710411026 38654705664 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 91175 (mod 524288): B = 6722207506 (mod 38654705664), clock 32, endpoint 22457990 + 129140163 z. -/
def route614 : Chain :=
  ⟨⟨6722207506, 38654705664⟩, 32, [], 32⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6722207506 38654705664 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 91256 (mod 524288): B = 6728179474 (mod 38654705664), clock 32, endpoint 606904409 + 3486784401 z. -/
def route615 : Chain :=
  ⟨⟨6728179474, 38654705664⟩, 32, [], 32⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6728179474 38654705664 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 91304 (mod 524288): B = 6731718418 (mod 38654705664), clock 32, endpoint 67469294 + 387420489 z. -/
def route616 : Chain :=
  ⟨⟨6731718418, 38654705664⟩, 32, [], 32⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6731718418 38654705664 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 91308 (mod 524288): B = 6732013330 (mod 38654705664), clock 32, endpoint 22490750 + 129140163 z. -/
def route617 : Chain :=
  ⟨⟨6732013330, 38654705664⟩, 32, [], 32⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6732013330 38654705664 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 91657 (mod 524288): B = 6757744402 (mod 38654705664), clock 32, endpoint 67730141 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨6757744402, 38654705664⟩, 32, [], 32⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6757744402 38654705664 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 91756 (mod 524288): B = 6765043474 (mod 38654705664), clock 32, endpoint 610229666 + 3486784401 z. -/
def route619 : Chain :=
  ⟨⟨6765043474, 38654705664⟩, 32, [], 32⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6765043474 38654705664 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 91866 (mod 524288): B = 6773153554 (mod 38654705664), clock 32, endpoint 67884581 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨6773153554, 38654705664⟩, 32, [], 32⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773153554 38654705664 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 91980 (mod 524288): B = 6781558546 (mod 38654705664), clock 32, endpoint 67968821 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨6781558546, 38654705664⟩, 32, [], 32⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6781558546 38654705664 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 91999 (mod 524288): B = 6782959378 (mod 38654705664), clock 32, endpoint 67982861 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨6782959378, 38654705664⟩, 32, [], 32⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6782959378 38654705664 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 92104 (mod 524288): B = 6790700818 (mod 38654705664), clock 32, endpoint 68060450 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨6790700818, 38654705664⟩, 32, [], 32⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6790700818 38654705664 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 92478 (mod 524288): B = 6818275090 (mod 38654705664), clock 32, endpoint 22778939 + 129140163 z. -/
def route624 : Chain :=
  ⟨⟨6818275090, 38654705664⟩, 32, [], 32⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6818275090 38654705664 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 92624 (mod 524288): B = 6829039378 (mod 38654705664), clock 32, endpoint 616002311 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨6829039378, 38654705664⟩, 32, [], 32⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6829039378 38654705664 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 92717 (mod 524288): B = 6835896082 (mod 38654705664), clock 32, endpoint 616620809 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨6835896082, 38654705664⟩, 32, [], 32⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6835896082 38654705664 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 92732 (mod 524288): B = 6837002002 (mod 38654705664), clock 32, endpoint 68524508 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨6837002002, 38654705664⟩, 32, [], 32⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6837002002 38654705664 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 92903 (mod 524288): B = 6849609490 (mod 38654705664), clock 32, endpoint 68650868 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨6849609490, 38654705664⟩, 32, [], 32⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6849609490 38654705664 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 92950 (mod 524288): B = 6853074706 (mod 38654705664), clock 32, endpoint 206056793 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨6853074706, 38654705664⟩, 32, [], 32⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6853074706 38654705664 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 92960 (mod 524288): B = 6853811986 (mod 38654705664), clock 32, endpoint 68692988 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨6853811986, 38654705664⟩, 32, [], 32⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6853811986 38654705664 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 93470 (mod 524288): B = 6891413266 (mod 38654705664), clock 32, endpoint 207209549 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨6891413266, 38654705664⟩, 32, [], 32⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6891413266 38654705664 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 93562 (mod 524288): B = 6898196242 (mod 38654705664), clock 32, endpoint 207413498 + 1162261467 z. -/
def route632 : Chain :=
  ⟨⟨6898196242, 38654705664⟩, 32, [], 32⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6898196242 38654705664 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 93565 (mod 524288): B = 6898417426 (mod 38654705664), clock 32, endpoint 207420149 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨6898417426, 38654705664⟩, 32, [], 32⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6898417426 38654705664 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 93693 (mod 524288): B = 6907854610 (mod 38654705664), clock 32, endpoint 69234635 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨6907854610, 38654705664⟩, 32, [], 32⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6907854610 38654705664 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 93993 (mod 524288): B = 6929973010 (mod 38654705664), clock 32, endpoint 208368956 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨6929973010, 38654705664⟩, 32, [], 32⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929973010 38654705664 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 94191 (mod 524288): B = 6944571154 (mod 38654705664), clock 32, endpoint 23200877 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨6944571154, 38654705664⟩, 32, [], 32⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6944571154 38654705664 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 94248 (mod 524288): B = 6948773650 (mod 38654705664), clock 32, endpoint 23214917 + 129140163 z. -/
def route637 : Chain :=
  ⟨⟨6948773650, 38654705664⟩, 32, [], 32⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6948773650 38654705664 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 94407 (mod 524288): B = 6960496402 (mod 38654705664), clock 32, endpoint 627860180 + 3486784401 z. -/
def route638 : Chain :=
  ⟨⟨6960496402, 38654705664⟩, 32, [], 32⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6960496402 38654705664 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 94564 (mod 524288): B = 6972071698 (mod 38654705664), clock 32, endpoint 209634770 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨6972071698, 38654705664⟩, 32, [], 32⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6972071698 38654705664 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 94616 (mod 524288): B = 6975905554 (mod 38654705664), clock 32, endpoint 69916682 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨6975905554, 38654705664⟩, 32, [], 32⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6975905554 38654705664 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 94897 (mod 524288): B = 6996623122 (mod 38654705664), clock 32, endpoint 210372977 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨6996623122, 38654705664⟩, 32, [], 32⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6996623122 38654705664 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 94916 (mod 524288): B = 6998023954 (mod 38654705664), clock 32, endpoint 1893735875 + 10460353203 z. -/
def route642 : Chain :=
  ⟨⟨6998023954, 38654705664⟩, 32, [], 32⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6998023954 38654705664 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 94920 (mod 524288): B = 6998318866 (mod 38654705664), clock 32, endpoint 70141322 + 387420489 z. -/
def route643 : Chain :=
  ⟨⟨6998318866, 38654705664⟩, 32, [], 32⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6998318866 38654705664 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 94973 (mod 524288): B = 7002226450 (mod 38654705664), clock 32, endpoint 210541457 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨7002226450, 38654705664⟩, 32, [], 32⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7002226450 38654705664 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 95025 (mod 524288): B = 7006060306 (mod 38654705664), clock 32, endpoint 70218911 + 387420489 z. -/
def route645 : Chain :=
  ⟨⟨7006060306, 38654705664⟩, 32, [], 32⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006060306 38654705664 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 95362 (mod 524288): B = 7030906642 (mod 38654705664), clock 32, endpoint 634211417 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨7030906642, 38654705664⟩, 32, [], 32⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030906642 38654705664 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 95672 (mod 524288): B = 7053762322 (mod 38654705664), clock 32, endpoint 70697009 + 387420489 z. -/
def route647 : Chain :=
  ⟨⟨7053762322, 38654705664⟩, 32, [], 32⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7053762322 38654705664 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 95706 (mod 524288): B = 7056269074 (mod 38654705664), clock 32, endpoint 1909497584 + 10460353203 z. -/
def route648 : Chain :=
  ⟨⟨7056269074, 38654705664⟩, 32, [], 32⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7056269074 38654705664 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 96043 (mod 524288): B = 7081115410 (mod 38654705664), clock 32, endpoint 70971158 + 387420489 z. -/
def route649 : Chain :=
  ⟨⟨7081115410, 38654705664⟩, 32, [], 32⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7081115410 38654705664 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 96062 (mod 524288): B = 7082516242 (mod 38654705664), clock 32, endpoint 70985198 + 387420489 z. -/
def route650 : Chain :=
  ⟨⟨7082516242, 38654705664⟩, 32, [], 32⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7082516242 38654705664 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 96341 (mod 524288): B = 7103086354 (mod 38654705664), clock 32, endpoint 23730455 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨7103086354, 38654705664⟩, 32, [], 32⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7103086354 38654705664 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 96448 (mod 524288): B = 7110975250 (mod 38654705664), clock 32, endpoint 213811292 + 1162261467 z. -/
def route652 : Chain :=
  ⟨⟨7110975250, 38654705664⟩, 32, [], 32⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7110975250 38654705664 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 96854 (mod 524288): B = 7140908818 (mod 38654705664), clock 32, endpoint 214711328 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨7140908818, 38654705664⟩, 32, [], 32⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7140908818 38654705664 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 96861 (mod 524288): B = 7141424914 (mod 38654705664), clock 32, endpoint 71575616 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨7141424914, 38654705664⟩, 32, [], 32⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7141424914 38654705664 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 96918 (mod 524288): B = 7145627410 (mod 38654705664), clock 32, endpoint 71617736 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨7145627410, 38654705664⟩, 32, [], 32⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7145627410 38654705664 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 96966 (mod 524288): B = 7149166354 (mod 38654705664), clock 32, endpoint 71653205 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨7149166354, 38654705664⟩, 32, [], 32⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7149166354 38654705664 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 97026 (mod 524288): B = 7153590034 (mod 38654705664), clock 32, endpoint 645277871 + 3486784401 z. -/
def route657 : Chain :=
  ⟨⟨7153590034, 38654705664⟩, 32, [], 32⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7153590034 38654705664 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 97032 (mod 524288): B = 7154032402 (mod 38654705664), clock 32, endpoint 71701976 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨7154032402, 38654705664⟩, 32, [], 32⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7154032402 38654705664 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 97412 (mod 524288): B = 7182049042 (mod 38654705664), clock 32, endpoint 71982776 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨7182049042, 38654705664⟩, 32, [], 32⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7182049042 38654705664 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 97454 (mod 524288): B = 7185145618 (mod 38654705664), clock 32, endpoint 24004604 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨7185145618, 38654705664⟩, 32, [], 32⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7185145618 38654705664 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 97490 (mod 524288): B = 7187799826 (mod 38654705664), clock 32, endpoint 648363710 + 3486784401 z. -/
def route661 : Chain :=
  ⟨⟨7187799826, 38654705664⟩, 32, [], 32⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7187799826 38654705664 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 97501 (mod 524288): B = 7188610834 (mod 38654705664), clock 32, endpoint 216145622 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨7188610834, 38654705664⟩, 32, [], 32⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7188610834 38654705664 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 98244 (mod 524288): B = 7243390738 (mod 38654705664), clock 32, endpoint 24199193 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨7243390738, 38654705664⟩, 32, [], 32⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243390738 38654705664 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 98365 (mod 524288): B = 7252311826 (mod 38654705664), clock 32, endpoint 654182912 + 3486784401 z. -/
def route664 : Chain :=
  ⟨⟨7252311826, 38654705664⟩, 32, [], 32⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7252311826 38654705664 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 98512 (mod 524288): B = 7263149842 (mod 38654705664), clock 32, endpoint 655160534 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨7263149842, 38654705664⟩, 32, [], 32⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7263149842 38654705664 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 98764 (mod 524288): B = 7281729298 (mod 38654705664), clock 32, endpoint 656836472 + 3486784401 z. -/
def route666 : Chain :=
  ⟨⟨7281729298, 38654705664⟩, 32, [], 32⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7281729298 38654705664 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 98875 (mod 524288): B = 7289913106 (mod 38654705664), clock 32, endpoint 5918172032 + 31381059609 z. -/
def route667 : Chain :=
  ⟨⟨7289913106, 38654705664⟩, 32, [], 32⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7289913106 38654705664 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 98878 (mod 524288): B = 7290134290 (mod 38654705664), clock 32, endpoint 73066070 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨7290134290, 38654705664⟩, 32, [], 32⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7290134290 38654705664 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 98897 (mod 524288): B = 7291535122 (mod 38654705664), clock 32, endpoint 73080110 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨7291535122, 38654705664⟩, 32, [], 32⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7291535122 38654705664 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 99002 (mod 524288): B = 7299276562 (mod 38654705664), clock 32, endpoint 73157699 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨7299276562, 38654705664⟩, 32, [], 32⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7299276562 38654705664 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 99098 (mod 524288): B = 7306354450 (mod 38654705664), clock 32, endpoint 5931519617 + 31381059609 z. -/
def route671 : Chain :=
  ⟨⟨7306354450, 38654705664⟩, 32, [], 32⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7306354450 38654705664 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 99155 (mod 524288): B = 7310556946 (mod 38654705664), clock 32, endpoint 5934931337 + 31381059609 z. -/
def route672 : Chain :=
  ⟨⟨7310556946, 38654705664⟩, 32, [], 32⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7310556946 38654705664 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 99326 (mod 524288): B = 7323164434 (mod 38654705664), clock 32, endpoint 660574055 + 3486784401 z. -/
def route673 : Chain :=
  ⟨⟨7323164434, 38654705664⟩, 32, [], 32⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7323164434 38654705664 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 99391 (mod 524288): B = 7327956754 (mod 38654705664), clock 32, endpoint 73445150 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨7327956754, 38654705664⟩, 32, [], 32⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7327956754 38654705664 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 99930 (mod 524288): B = 7367696146 (mod 38654705664), clock 32, endpoint 221530322 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨7367696146, 38654705664⟩, 32, [], 32⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7367696146 38654705664 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 99972 (mod 524288): B = 7370792722 (mod 38654705664), clock 32, endpoint 73874477 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨7370792722, 38654705664⟩, 32, [], 32⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7370792722 38654705664 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 99987 (mod 524288): B = 7371898642 (mod 38654705664), clock 32, endpoint 221656682 + 1162261467 z. -/
def route677 : Chain :=
  ⟨⟨7371898642, 38654705664⟩, 32, [], 32⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7371898642 38654705664 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 100128 (mod 524288): B = 7382294290 (mod 38654705664), clock 32, endpoint 24663251 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨7382294290, 38654705664⟩, 32, [], 32⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7382294290 38654705664 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 100338 (mod 524288): B = 7397777170 (mod 38654705664), clock 32, endpoint 667304372 + 3486784401 z. -/
def route679 : Chain :=
  ⟨⟨7397777170, 38654705664⟩, 32, [], 32⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7397777170 38654705664 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 100498 (mod 524288): B = 7409573650 (mod 38654705664), clock 32, endpoint 222789485 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨7409573650, 38654705664⟩, 32, [], 32⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7409573650 38654705664 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 100591 (mod 524288): B = 7416430354 (mod 38654705664), clock 32, endpoint 74331884 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨7416430354, 38654705664⟩, 32, [], 32⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7416430354 38654705664 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 100705 (mod 524288): B = 7424835346 (mod 38654705664), clock 32, endpoint 74416124 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨7424835346, 38654705664⟩, 32, [], 32⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7424835346 38654705664 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 100850 (mod 524288): B = 7435525906 (mod 38654705664), clock 32, endpoint 223569812 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨7435525906, 38654705664⟩, 32, [], 32⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7435525906 38654705664 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 101253 (mod 524288): B = 7465238290 (mod 38654705664), clock 32, endpoint 2020168775 + 10460353203 z. -/
def route684 : Chain :=
  ⟨⟨7465238290, 38654705664⟩, 32, [], 32⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7465238290 38654705664 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 101476 (mod 524288): B = 7481679634 (mod 38654705664), clock 32, endpoint 674872661 + 3486784401 z. -/
def route685 : Chain :=
  ⟨⟨7481679634, 38654705664⟩, 32, [], 32⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481679634 38654705664 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 101875 (mod 524288): B = 7511097106 (mod 38654705664), clock 32, endpoint 75280691 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨7511097106, 38654705664⟩, 32, [], 32⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7511097106 38654705664 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 102164 (mod 524288): B = 7532404498 (mod 38654705664), clock 32, endpoint 25164749 + 129140163 z. -/
def route687 : Chain :=
  ⟨⟨7532404498, 38654705664⟩, 32, [], 32⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7532404498 38654705664 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 102336 (mod 524288): B = 7545085714 (mod 38654705664), clock 32, endpoint 680592098 + 3486784401 z. -/
def route688 : Chain :=
  ⟨⟨7545085714, 38654705664⟩, 32, [], 32⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7545085714 38654705664 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 102380 (mod 524288): B = 7548329746 (mod 38654705664), clock 32, endpoint 680884724 + 3486784401 z. -/
def route689 : Chain :=
  ⟨⟨7548329746, 38654705664⟩, 32, [], 32⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7548329746 38654705664 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 102499 (mod 524288): B = 7557103378 (mod 38654705664), clock 32, endpoint 227225378 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨7557103378, 38654705664⟩, 32, [], 32⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7557103378 38654705664 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 102627 (mod 524288): B = 7566540562 (mod 38654705664), clock 32, endpoint 75836378 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨7566540562, 38654705664⟩, 32, [], 32⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7566540562 38654705664 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 102855 (mod 524288): B = 7583350546 (mod 38654705664), clock 32, endpoint 76004858 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨7583350546, 38654705664⟩, 32, [], 32⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7583350546 38654705664 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 102960 (mod 524288): B = 7591091986 (mod 38654705664), clock 32, endpoint 76082447 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨7591091986, 38654705664⟩, 32, [], 32⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7591091986 38654705664 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 103131 (mod 524288): B = 7603699474 (mod 38654705664), clock 32, endpoint 685879256 + 3486784401 z. -/
def route694 : Chain :=
  ⟨⟨7603699474, 38654705664⟩, 32, [], 32⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7603699474 38654705664 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 103224 (mod 524288): B = 7610556178 (mod 38654705664), clock 32, endpoint 686497754 + 3486784401 z. -/
def route695 : Chain :=
  ⟨⟨7610556178, 38654705664⟩, 32, [], 32⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7610556178 38654705664 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 103259 (mod 524288): B = 7613136658 (mod 38654705664), clock 32, endpoint 6180574691 + 31381059609 z. -/
def route696 : Chain :=
  ⟨⟨7613136658, 38654705664⟩, 32, [], 32⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7613136658 38654705664 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 103550 (mod 524288): B = 7634591506 (mod 38654705664), clock 32, endpoint 76518425 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨7634591506, 38654705664⟩, 32, [], 32⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634591506 38654705664 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 103588 (mod 524288): B = 7637393170 (mod 38654705664), clock 32, endpoint 76546505 + 387420489 z. -/
def route698 : Chain :=
  ⟨⟨7637393170, 38654705664⟩, 32, [], 32⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7637393170 38654705664 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 103921 (mod 524288): B = 7661944594 (mod 38654705664), clock 32, endpoint 76792574 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨7661944594, 38654705664⟩, 32, [], 32⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7661944594 38654705664 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 103945 (mod 524288): B = 7663714066 (mod 38654705664), clock 32, endpoint 230430926 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨7663714066, 38654705664⟩, 32, [], 32⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7663714066 38654705664 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 103959 (mod 524288): B = 7664746258 (mod 38654705664), clock 32, endpoint 76820654 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨7664746258, 38654705664⟩, 32, [], 32⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7664746258 38654705664 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 104086 (mod 524288): B = 7674109714 (mod 38654705664), clock 32, endpoint 25638167 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨7674109714, 38654705664⟩, 32, [], 32⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7674109714 38654705664 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 104135 (mod 524288): B = 7677722386 (mod 38654705664), clock 32, endpoint 230852126 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨7677722386, 38654705664⟩, 32, [], 32⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7677722386 38654705664 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 104188 (mod 524288): B = 7681629970 (mod 38654705664), clock 32, endpoint 6236179652 + 31381059609 z. -/
def route704 : Chain :=
  ⟨⟨7681629970, 38654705664⟩, 32, [], 32⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7681629970 38654705664 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 104250 (mod 524288): B = 7686201106 (mod 38654705664), clock 32, endpoint 2079963542 + 10460353203 z. -/
def route705 : Chain :=
  ⟨⟨7686201106, 38654705664⟩, 32, [], 32⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7686201106 38654705664 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 104420 (mod 524288): B = 7698734866 (mod 38654705664), clock 32, endpoint 231483926 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨7698734866, 38654705664⟩, 32, [], 32⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7698734866 38654705664 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 104549 (mod 524288): B = 7708245778 (mod 38654705664), clock 32, endpoint 77256632 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨7708245778, 38654705664⟩, 32, [], 32⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7708245778 38654705664 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 104827 (mod 524288): B = 7728742162 (mod 38654705664), clock 32, endpoint 232386176 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨7728742162, 38654705664⟩, 32, [], 32⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7728742162 38654705664 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 104882 (mod 524288): B = 7732797202 (mod 38654705664), clock 32, endpoint 77502701 + 387420489 z. -/
def route709 : Chain :=
  ⟨⟨7732797202, 38654705664⟩, 32, [], 32⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7732797202 38654705664 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 105020 (mod 524288): B = 7742971666 (mod 38654705664), clock 32, endpoint 232814027 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨7742971666, 38654705664⟩, 32, [], 32⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742971666 38654705664 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 105256 (mod 524288): B = 7760371474 (mod 38654705664), clock 32, endpoint 25926356 + 129140163 z. -/
def route711 : Chain :=
  ⟨⟨7760371474, 38654705664⟩, 32, [], 32⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7760371474 38654705664 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 105493 (mod 524288): B = 7777845010 (mod 38654705664), clock 32, endpoint 233862590 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨7777845010, 38654705664⟩, 32, [], 32⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7777845010 38654705664 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 105515 (mod 524288): B = 7779467026 (mod 38654705664), clock 32, endpoint 233911361 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨7779467026, 38654705664⟩, 32, [], 32⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7779467026 38654705664 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 105852 (mod 524288): B = 7804313362 (mod 38654705664), clock 32, endpoint 78219479 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨7804313362, 38654705664⟩, 32, [], 32⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7804313362 38654705664 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 105959 (mod 524288): B = 7812202258 (mod 38654705664), clock 32, endpoint 26099516 + 129140163 z. -/
def route715 : Chain :=
  ⟨⟨7812202258, 38654705664⟩, 32, [], 32⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7812202258 38654705664 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 106010 (mod 524288): B = 7815962386 (mod 38654705664), clock 32, endpoint 235008695 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨7815962386, 38654705664⟩, 32, [], 32⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7815962386 38654705664 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 106528 (mod 524288): B = 7854153490 (mod 38654705664), clock 32, endpoint 78719006 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨7854153490, 38654705664⟩, 32, [], 32⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7854153490 38654705664 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 106781 (mod 524288): B = 7872806674 (mod 38654705664), clock 32, endpoint 710153630 + 3486784401 z. -/
def route718 : Chain :=
  ⟨⟨7872806674, 38654705664⟩, 32, [], 32⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7872806674 38654705664 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 106813 (mod 524288): B = 7875165970 (mod 38654705664), clock 32, endpoint 78929606 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨7875165970, 38654705664⟩, 32, [], 32⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7875165970 38654705664 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 106904 (mod 524288): B = 7881875218 (mod 38654705664), clock 32, endpoint 236990549 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨7881875218, 38654705664⟩, 32, [], 32⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7881875218 38654705664 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 106927 (mod 524288): B = 7883570962 (mod 38654705664), clock 32, endpoint 79013846 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨7883570962, 38654705664⟩, 32, [], 32⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7883570962 38654705664 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 107132 (mod 524288): B = 7898685202 (mod 38654705664), clock 32, endpoint 237495989 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨7898685202, 38654705664⟩, 32, [], 32⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7898685202 38654705664 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 107140 (mod 524288): B = 7899275026 (mod 38654705664), clock 32, endpoint 26390414 + 129140163 z. -/
def route723 : Chain :=
  ⟨⟨7899275026, 38654705664⟩, 32, [], 32⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7899275026 38654705664 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 107311 (mod 524288): B = 7911882514 (mod 38654705664), clock 32, endpoint 26432534 + 129140163 z. -/
def route724 : Chain :=
  ⟨⟨7911882514, 38654705664⟩, 32, [], 32⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7911882514 38654705664 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 107475 (mod 524288): B = 7923973906 (mod 38654705664), clock 32, endpoint 238256363 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨7923973906, 38654705664⟩, 32, [], 32⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7923973906 38654705664 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 107799 (mod 524288): B = 7947861778 (mod 38654705664), clock 32, endpoint 716923853 + 3486784401 z. -/
def route726 : Chain :=
  ⟨⟨7947861778, 38654705664⟩, 32, [], 32⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7947861778 38654705664 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 107812 (mod 524288): B = 7948820242 (mod 38654705664), clock 32, endpoint 79667813 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨7948820242, 38654705664⟩, 32, [], 32⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7948820242 38654705664 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 107869 (mod 524288): B = 7953022738 (mod 38654705664), clock 32, endpoint 79709933 + 387420489 z. -/
def route728 : Chain :=
  ⟨⟨7953022738, 38654705664⟩, 32, [], 32⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7953022738 38654705664 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 107917 (mod 524288): B = 7956561682 (mod 38654705664), clock 32, endpoint 79745402 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨7956561682, 38654705664⟩, 32, [], 32⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7956561682 38654705664 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 107922 (mod 524288): B = 7956930322 (mod 38654705664), clock 32, endpoint 239247290 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨7956930322, 38654705664⟩, 32, [], 32⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7956930322 38654705664 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 108093 (mod 524288): B = 7969537810 (mod 38654705664), clock 32, endpoint 239626370 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨7969537810, 38654705664⟩, 32, [], 32⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7969537810 38654705664 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 108446 (mod 524288): B = 7995563794 (mod 38654705664), clock 32, endpoint 721226735 + 3486784401 z. -/
def route732 : Chain :=
  ⟨⟨7995563794, 38654705664⟩, 32, [], 32⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7995563794 38654705664 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 108471 (mod 524288): B = 7997406994 (mod 38654705664), clock 32, endpoint 240464333 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨7997406994, 38654705664⟩, 32, [], 32⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7997406994 38654705664 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 108655 (mod 524288): B = 8010972946 (mod 38654705664), clock 32, endpoint 2167850081 + 10460353203 z. -/
def route734 : Chain :=
  ⟨⟨8010972946, 38654705664⟩, 32, [], 32⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8010972946 38654705664 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 108792 (mod 524288): B = 8021073682 (mod 38654705664), clock 32, endpoint 80391980 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨8021073682, 38654705664⟩, 32, [], 32⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8021073682 38654705664 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 108823 (mod 524288): B = 8023359250 (mod 38654705664), clock 32, endpoint 241244660 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨8023359250, 38654705664⟩, 32, [], 32⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023359250 38654705664 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 109083 (mod 524288): B = 8042528530 (mod 38654705664), clock 32, endpoint 2176389335 + 10460353203 z. -/
def route737 : Chain :=
  ⟨⟨8042528530, 38654705664⟩, 32, [], 32⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042528530 38654705664 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 109102 (mod 524288): B = 8043929362 (mod 38654705664), clock 32, endpoint 241863158 + 1162261467 z. -/
def route738 : Chain :=
  ⟨⟨8043929362, 38654705664⟩, 32, [], 32⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8043929362 38654705664 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 109451 (mod 524288): B = 8069660434 (mod 38654705664), clock 32, endpoint 242636834 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨8069660434, 38654705664⟩, 32, [], 32⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8069660434 38654705664 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 109473 (mod 524288): B = 8071282450 (mod 38654705664), clock 32, endpoint 242685605 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨8071282450, 38654705664⟩, 32, [], 32⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8071282450 38654705664 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 109570 (mod 524288): B = 8078434066 (mod 38654705664), clock 32, endpoint 2186105735 + 10460353203 z. -/
def route741 : Chain :=
  ⟨⟨8078434066, 38654705664⟩, 32, [], 32⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078434066 38654705664 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 109803 (mod 524288): B = 8095612690 (mod 38654705664), clock 32, endpoint 243417161 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨8095612690, 38654705664⟩, 32, [], 32⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8095612690 38654705664 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 109996 (mod 524288): B = 8109842194 (mod 38654705664), clock 32, endpoint 243845012 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨8109842194, 38654705664⟩, 32, [], 32⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8109842194 38654705664 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 110106 (mod 524288): B = 8117952274 (mod 38654705664), clock 32, endpoint 732266588 + 3486784401 z. -/
def route744 : Chain :=
  ⟨⟨8117952274, 38654705664⟩, 32, [], 32⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8117952274 38654705664 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 110339 (mod 524288): B = 8135130898 (mod 38654705664), clock 32, endpoint 244605386 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨8135130898, 38654705664⟩, 32, [], 32⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8135130898 38654705664 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 110361 (mod 524288): B = 8136752914 (mod 38654705664), clock 32, endpoint 81551387 + 387420489 z. -/
def route746 : Chain :=
  ⟨⟨8136752914, 38654705664⟩, 32, [], 32⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8136752914 38654705664 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 110469 (mod 524288): B = 8144715538 (mod 38654705664), clock 32, endpoint 244893575 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨8144715538, 38654705664⟩, 32, [], 32⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8144715538 38654705664 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 111060 (mod 524288): B = 8188288786 (mod 38654705664), clock 32, endpoint 27355970 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨8188288786, 38654705664⟩, 32, [], 32⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8188288786 38654705664 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 111418 (mod 524288): B = 8214683410 (mod 38654705664), clock 32, endpoint 740992061 + 3486784401 z. -/
def route749 : Chain :=
  ⟨⟨8214683410, 38654705664⟩, 32, [], 32⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8214683410 38654705664 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 111747 (mod 524288): B = 8238939922 (mod 38654705664), clock 32, endpoint 247726694 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨8238939922, 38654705664⟩, 32, [], 32⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8238939922 38654705664 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 111757 (mod 524288): B = 8239677202 (mod 38654705664), clock 32, endpoint 743246585 + 3486784401 z. -/
def route751 : Chain :=
  ⟨⟨8239677202, 38654705664⟩, 32, [], 32⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8239677202 38654705664 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 112275 (mod 524288): B = 8277868306 (mod 38654705664), clock 32, endpoint 746691554 + 3486784401 z. -/
def route752 : Chain :=
  ⟨⟨8277868306, 38654705664⟩, 32, [], 32⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8277868306 38654705664 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 112429 (mod 524288): B = 8289222418 (mod 38654705664), clock 32, endpoint 249238577 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨8289222418, 38654705664⟩, 32, [], 32⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8289222418 38654705664 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 112528 (mod 524288): B = 8296521490 (mod 38654705664), clock 32, endpoint 748374131 + 3486784401 z. -/
def route754 : Chain :=
  ⟨⟨8296521490, 38654705664⟩, 32, [], 32⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8296521490 38654705664 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 112613 (mod 524288): B = 8302788370 (mod 38654705664), clock 32, endpoint 2246818277 + 10460353203 z. -/
def route755 : Chain :=
  ⟨⟨8302788370, 38654705664⟩, 32, [], 32⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8302788370 38654705664 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 112781 (mod 524288): B = 8315174674 (mod 38654705664), clock 32, endpoint 250018904 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨8315174674, 38654705664⟩, 32, [], 32⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8315174674 38654705664 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 112848 (mod 524288): B = 8320114450 (mod 38654705664), clock 32, endpoint 750502295 + 3486784401 z. -/
def route757 : Chain :=
  ⟨⟨8320114450, 38654705664⟩, 32, [], 32⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8320114450 38654705664 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 113027 (mod 524288): B = 8333311762 (mod 38654705664), clock 32, endpoint 6765234635 + 31381059609 z. -/
def route758 : Chain :=
  ⟨⟨8333311762, 38654705664⟩, 32, [], 32⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8333311762 38654705664 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 113028 (mod 524288): B = 8333385490 (mod 38654705664), clock 32, endpoint 27840719 + 129140163 z. -/
def route759 : Chain :=
  ⟨⟨8333385490, 38654705664⟩, 32, [], 32⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8333385490 38654705664 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 113083 (mod 524288): B = 8337440530 (mod 38654705664), clock 32, endpoint 752065166 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨8337440530, 38654705664⟩, 32, [], 32⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8337440530 38654705664 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 113172 (mod 524288): B = 8344002322 (mod 38654705664), clock 32, endpoint 27876188 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨8344002322, 38654705664⟩, 32, [], 32⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8344002322 38654705664 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 113502 (mod 524288): B = 8368332562 (mod 38654705664), clock 32, endpoint 83872415 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨8368332562, 38654705664⟩, 32, [], 32⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8368332562 38654705664 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 113783 (mod 524288): B = 8389050130 (mod 38654705664), clock 32, endpoint 252240176 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨8389050130, 38654705664⟩, 32, [], 32⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389050130 38654705664 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 113911 (mod 524288): B = 8398487314 (mod 38654705664), clock 32, endpoint 84174644 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨8398487314, 38654705664⟩, 32, [], 32⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8398487314 38654705664 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 113996 (mod 524288): B = 8404754194 (mod 38654705664), clock 32, endpoint 84237455 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨8404754194, 38654705664⟩, 32, [], 32⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8404754194 38654705664 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 114201 (mod 524288): B = 8419868434 (mod 38654705664), clock 32, endpoint 253166816 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨8419868434, 38654705664⟩, 32, [], 32⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8419868434 38654705664 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 114435 (mod 524288): B = 8437120786 (mod 38654705664), clock 32, endpoint 761056661 + 3486784401 z. -/
def route767 : Chain :=
  ⟨⟨8437120786, 38654705664⟩, 32, [], 32⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8437120786 38654705664 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 114592 (mod 524288): B = 8448696082 (mod 38654705664), clock 32, endpoint 2286302375 + 10460353203 z. -/
def route768 : Chain :=
  ⟨⟨8448696082, 38654705664⟩, 32, [], 32⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8448696082 38654705664 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 114619 (mod 524288): B = 8450686738 (mod 38654705664), clock 32, endpoint 762280355 + 3486784401 z. -/
def route769 : Chain :=
  ⟨⟨8450686738, 38654705664⟩, 32, [], 32⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8450686738 38654705664 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 114834 (mod 524288): B = 8466538258 (mod 38654705664), clock 32, endpoint 84856691 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨8466538258, 38654705664⟩, 32, [], 32⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8466538258 38654705664 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 115265 (mod 524288): B = 8498315026 (mod 38654705664), clock 32, endpoint 28391726 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨8498315026, 38654705664⟩, 32, [], 32⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8498315026 38654705664 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 115410 (mod 524288): B = 8509005586 (mod 38654705664), clock 32, endpoint 255846971 + 1162261467 z. -/
def route772 : Chain :=
  ⟨⟨8509005586, 38654705664⟩, 32, [], 32⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8509005586 38654705664 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 115445 (mod 524288): B = 8511586066 (mod 38654705664), clock 32, endpoint 255924560 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨8511586066, 38654705664⟩, 32, [], 32⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511586066 38654705664 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 115533 (mod 524288): B = 8518074130 (mod 38654705664), clock 32, endpoint 2305076771 + 10460353203 z. -/
def route774 : Chain :=
  ⟨⟨8518074130, 38654705664⟩, 32, [], 32⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518074130 38654705664 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 115838 (mod 524288): B = 8540561170 (mod 38654705664), clock 32, endpoint 256795778 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨8540561170, 38654705664⟩, 32, [], 32⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8540561170 38654705664 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 115876 (mod 524288): B = 8543362834 (mod 38654705664), clock 32, endpoint 256880018 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨8543362834, 38654705664⟩, 32, [], 32⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8543362834 38654705664 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 115890 (mod 524288): B = 8544395026 (mod 38654705664), clock 32, endpoint 85637018 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨8544395026, 38654705664⟩, 32, [], 32⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8544395026 38654705664 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 116511 (mod 524288): B = 8590180114 (mod 38654705664), clock 32, endpoint 28698635 + 129140163 z. -/
def route778 : Chain :=
  ⟨⟨8590180114, 38654705664⟩, 32, [], 32⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8590180114 38654705664 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 116913 (mod 524288): B = 8619818770 (mod 38654705664), clock 32, endpoint 259178879 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨8619818770, 38654705664⟩, 32, [], 32⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8619818770 38654705664 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 117264 (mod 524288): B = 8645697298 (mod 38654705664), clock 32, endpoint 779870963 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨8645697298, 38654705664⟩, 32, [], 32⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8645697298 38654705664 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 117432 (mod 524288): B = 8658083602 (mod 38654705664), clock 32, endpoint 780988250 + 3486784401 z. -/
def route781 : Chain :=
  ⟨⟨8658083602, 38654705664⟩, 32, [], 32⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8658083602 38654705664 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 117498 (mod 524288): B = 8662949650 (mod 38654705664), clock 32, endpoint 86825243 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨8662949650, 38654705664⟩, 32, [], 32⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8662949650 38654705664 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 117741 (mod 524288): B = 8680865554 (mod 38654705664), clock 32, endpoint 261014420 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨8680865554, 38654705664⟩, 32, [], 32⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8680865554 38654705664 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 117912 (mod 524288): B = 8693473042 (mod 38654705664), clock 32, endpoint 261393500 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨8693473042, 38654705664⟩, 32, [], 32⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8693473042 38654705664 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 118801 (mod 524288): B = 8759017234 (mod 38654705664), clock 32, endpoint 87788090 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨8759017234, 38654705664⟩, 32, [], 32⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8759017234 38654705664 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 118849 (mod 524288): B = 8762556178 (mod 38654705664), clock 32, endpoint 87823559 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨8762556178, 38654705664⟩, 32, [], 32⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8762556178 38654705664 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 118873 (mod 524288): B = 8764325650 (mod 38654705664), clock 32, endpoint 263523881 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨8764325650, 38654705664⟩, 32, [], 32⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8764325650 38654705664 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 118939 (mod 524288): B = 8769191698 (mod 38654705664), clock 32, endpoint 7119095150 + 31381059609 z. -/
def route788 : Chain :=
  ⟨⟨8769191698, 38654705664⟩, 32, [], 32⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8769191698 38654705664 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 119070 (mod 524288): B = 8778850066 (mod 38654705664), clock 32, endpoint 263960597 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨8778850066, 38654705664⟩, 32, [], 32⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8778850066 38654705664 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 119568 (mod 524288): B = 8815566610 (mod 38654705664), clock 32, endpoint 2385581240 + 10460353203 z. -/
def route790 : Chain :=
  ⟨⟨8815566610, 38654705664⟩, 32, [], 32⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8815566610 38654705664 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 119755 (mod 524288): B = 8829353746 (mod 38654705664), clock 32, endpoint 265479131 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨8829353746, 38654705664⟩, 32, [], 32⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8829353746 38654705664 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 119762 (mod 524288): B = 8829869842 (mod 38654705664), clock 32, endpoint 88498217 + 387420489 z. -/
def route792 : Chain :=
  ⟨⟨8829869842, 38654705664⟩, 32, [], 32⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8829869842 38654705664 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 119891 (mod 524288): B = 8839380754 (mod 38654705664), clock 32, endpoint 265780622 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨8839380754, 38654705664⟩, 32, [], 32⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8839380754 38654705664 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 120088 (mod 524288): B = 8853905170 (mod 38654705664), clock 32, endpoint 266217338 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨8853905170, 38654705664⟩, 32, [], 32⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8853905170 38654705664 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 120272 (mod 524288): B = 8867471122 (mod 38654705664), clock 32, endpoint 266625236 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨8867471122, 38654705664⟩, 32, [], 32⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8867471122 38654705664 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 120847 (mod 524288): B = 8909864722 (mod 38654705664), clock 32, endpoint 89299973 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨8909864722, 38654705664⟩, 32, [], 32⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8909864722 38654705664 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 120865 (mod 524288): B = 8911191826 (mod 38654705664), clock 32, endpoint 267939821 + 1162261467 z. -/
def route797 : Chain :=
  ⟨⟨8911191826, 38654705664⟩, 32, [], 32⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8911191826 38654705664 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 120962 (mod 524288): B = 8918343442 (mod 38654705664), clock 32, endpoint 7240181051 + 31381059609 z. -/
def route798 : Chain :=
  ⟨⟨8918343442, 38654705664⟩, 32, [], 32⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8918343442 38654705664 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 121112 (mod 524288): B = 8929402642 (mod 38654705664), clock 32, endpoint 805462139 + 3486784401 z. -/
def route799 : Chain :=
  ⟨⟨8929402642, 38654705664⟩, 32, [], 32⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8929402642 38654705664 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 121157 (mod 524288): B = 8932720402 (mod 38654705664), clock 32, endpoint 2417284235 + 10460353203 z. -/
def route800 : Chain :=
  ⟨⟨8932720402, 38654705664⟩, 32, [], 32⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8932720402 38654705664 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 121160 (mod 524288): B = 8932941586 (mod 38654705664), clock 32, endpoint 89531264 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨8932941586, 38654705664⟩, 32, [], 32⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8932941586 38654705664 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 121164 (mod 524288): B = 8933236498 (mod 38654705664), clock 32, endpoint 29844740 + 129140163 z. -/
def route802 : Chain :=
  ⟨⟨8933236498, 38654705664⟩, 32, [], 32⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8933236498 38654705664 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 121171 (mod 524288): B = 8933752594 (mod 38654705664), clock 32, endpoint 805854521 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨8933752594, 38654705664⟩, 32, [], 32⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8933752594 38654705664 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 121385 (mod 524288): B = 8949530386 (mod 38654705664), clock 32, endpoint 269092577 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨8949530386, 38654705664⟩, 32, [], 32⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8949530386 38654705664 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 121528 (mod 524288): B = 8960073490 (mod 38654705664), clock 32, endpoint 2424686258 + 10460353203 z. -/
def route805 : Chain :=
  ⟨⟨8960073490, 38654705664⟩, 32, [], 32⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8960073490 38654705664 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 121915 (mod 524288): B = 8988606226 (mod 38654705664), clock 32, endpoint 2432407502 + 10460353203 z. -/
def route806 : Chain :=
  ⟨⟨8988606226, 38654705664⟩, 32, [], 32⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8988606226 38654705664 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 121941 (mod 524288): B = 8990523154 (mod 38654705664), clock 32, endpoint 90108380 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨8990523154, 38654705664⟩, 32, [], 32⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8990523154 38654705664 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 121964 (mod 524288): B = 8992218898 (mod 38654705664), clock 32, endpoint 811128377 + 3486784401 z. -/
def route808 : Chain :=
  ⟨⟨8992218898, 38654705664⟩, 32, [], 32⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8992218898 38654705664 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 122048 (mod 524288): B = 8998412050 (mod 38654705664), clock 32, endpoint 270562340 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨8998412050, 38654705664⟩, 32, [], 32⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8998412050 38654705664 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 122067 (mod 524288): B = 8999812882 (mod 38654705664), clock 32, endpoint 270604460 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨8999812882, 38654705664⟩, 32, [], 32⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8999812882 38654705664 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 122284 (mod 524288): B = 9015811858 (mod 38654705664), clock 32, endpoint 813256544 + 3486784401 z. -/
def route811 : Chain :=
  ⟨⟨9015811858, 38654705664⟩, 32, [], 32⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9015811858 38654705664 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 122480 (mod 524288): B = 9030262546 (mod 38654705664), clock 32, endpoint 814560041 + 3486784401 z. -/
def route812 : Chain :=
  ⟨⟨9030262546, 38654705664⟩, 32, [], 32⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9030262546 38654705664 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 122622 (mod 524288): B = 9040731922 (mod 38654705664), clock 32, endpoint 2446513247 + 10460353203 z. -/
def route813 : Chain :=
  ⟨⟨9040731922, 38654705664⟩, 32, [], 32⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9040731922 38654705664 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 122733 (mod 524288): B = 9048915730 (mod 38654705664), clock 32, endpoint 272080874 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨9048915730, 38654705664⟩, 32, [], 32⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9048915730 38654705664 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 122759 (mod 524288): B = 9050832658 (mod 38654705664), clock 32, endpoint 90712838 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨9050832658, 38654705664⟩, 32, [], 32⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9050832658 38654705664 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 122807 (mod 524288): B = 9054371602 (mod 38654705664), clock 32, endpoint 90748307 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨9054371602, 38654705664⟩, 32, [], 32⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9054371602 38654705664 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 122845 (mod 524288): B = 9057173266 (mod 38654705664), clock 32, endpoint 90776387 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨9057173266, 38654705664⟩, 32, [], 32⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9057173266 38654705664 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 123163 (mod 524288): B = 9080618770 (mod 38654705664), clock 32, endpoint 7371921071 + 31381059609 z. -/
def route818 : Chain :=
  ⟨⟨9080618770, 38654705664⟩, 32, [], 32⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9080618770 38654705664 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 123678 (mod 524288): B = 9118588690 (mod 38654705664), clock 32, endpoint 274175786 + 1162261467 z. -/
def route819 : Chain :=
  ⟨⟨9118588690, 38654705664⟩, 32, [], 32⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9118588690 38654705664 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 123891 (mod 524288): B = 9134292754 (mod 38654705664), clock 32, endpoint 91549325 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨9134292754, 38654705664⟩, 32, [], 32⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9134292754 38654705664 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 124368 (mod 524288): B = 9169461010 (mod 38654705664), clock 32, endpoint 827116211 + 3486784401 z. -/
def route821 : Chain :=
  ⟨⟨9169461010, 38654705664⟩, 32, [], 32⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9169461010 38654705664 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 124379 (mod 524288): B = 9170272018 (mod 38654705664), clock 32, endpoint 275729789 + 1162261467 z. -/
def route822 : Chain :=
  ⟨⟨9170272018, 38654705664⟩, 32, [], 32⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9170272018 38654705664 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 124810 (mod 524288): B = 9202048786 (mod 38654705664), clock 32, endpoint 276685247 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨9202048786, 38654705664⟩, 32, [], 32⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9202048786 38654705664 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 124843 (mod 524288): B = 9204481810 (mod 38654705664), clock 32, endpoint 92252801 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨9204481810, 38654705664⟩, 32, [], 32⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9204481810 38654705664 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 124924 (mod 524288): B = 9210453778 (mod 38654705664), clock 32, endpoint 276937967 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨9210453778, 38654705664⟩, 32, [], 32⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9210453778 38654705664 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 125072 (mod 524288): B = 9221365522 (mod 38654705664), clock 32, endpoint 831798173 + 3486784401 z. -/
def route826 : Chain :=
  ⟨⟨9221365522, 38654705664⟩, 32, [], 32⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9221365522 38654705664 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 125118 (mod 524288): B = 9224757010 (mod 38654705664), clock 32, endpoint 92456012 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨9224757010, 38654705664⟩, 32, [], 32⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9224757010 38654705664 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 125378 (mod 524288): B = 9243926290 (mod 38654705664), clock 32, endpoint 277944410 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨9243926290, 38654705664⟩, 32, [], 32⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9243926290 38654705664 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 125790 (mod 524288): B = 9274302226 (mod 38654705664), clock 32, endpoint 278857748 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨9274302226, 38654705664⟩, 32, [], 32⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9274302226 38654705664 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 126063 (mod 524288): B = 9294429970 (mod 38654705664), clock 32, endpoint 279462944 + 1162261467 z. -/
def route830 : Chain :=
  ⟨⟨9294429970, 38654705664⟩, 32, [], 32⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9294429970 38654705664 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 126266 (mod 524288): B = 9309396754 (mod 38654705664), clock 32, endpoint 279912962 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨9309396754, 38654705664⟩, 32, [], 32⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9309396754 38654705664 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 126656 (mod 524288): B = 9338150674 (mod 38654705664), clock 32, endpoint 280777529 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨9338150674, 38654705664⟩, 32, [], 32⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9338150674 38654705664 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 126675 (mod 524288): B = 9339551506 (mod 38654705664), clock 32, endpoint 280819649 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨9339551506, 38654705664⟩, 32, [], 32⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9339551506 38654705664 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 126685 (mod 524288): B = 9340288786 (mod 38654705664), clock 32, endpoint 842525450 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨9340288786, 38654705664⟩, 32, [], 32⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9340288786 38654705664 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 126717 (mod 524288): B = 9342648082 (mod 38654705664), clock 32, endpoint 93637586 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨9342648082, 38654705664⟩, 32, [], 32⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9342648082 38654705664 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 126785 (mod 524288): B = 9347661586 (mod 38654705664), clock 32, endpoint 281063501 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨9347661586, 38654705664⟩, 32, [], 32⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9347661586 38654705664 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 126968 (mod 524288): B = 9361153810 (mod 38654705664), clock 32, endpoint 31274354 + 129140163 z. -/
def route837 : Chain :=
  ⟨⟨9361153810, 38654705664⟩, 32, [], 32⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9361153810 38654705664 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 127216 (mod 524288): B = 9379438354 (mod 38654705664), clock 32, endpoint 846056873 + 3486784401 z. -/
def route838 : Chain :=
  ⟨⟨9379438354, 38654705664⟩, 32, [], 32⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9379438354 38654705664 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 127272 (mod 524288): B = 9383567122 (mod 38654705664), clock 32, endpoint 31349234 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨9383567122, 38654705664⟩, 32, [], 32⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9383567122 38654705664 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 127346 (mod 524288): B = 9389022994 (mod 38654705664), clock 32, endpoint 846921440 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨9389022994, 38654705664⟩, 32, [], 32⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389022994 38654705664 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 127362 (mod 524288): B = 9390202642 (mod 38654705664), clock 32, endpoint 7623250625 + 31381059609 z. -/
def route841 : Chain :=
  ⟨⟨9390202642, 38654705664⟩, 32, [], 32⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9390202642 38654705664 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 127450 (mod 524288): B = 9396690706 (mod 38654705664), clock 32, endpoint 94179233 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨9396690706, 38654705664⟩, 32, [], 32⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9396690706 38654705664 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 127709 (mod 524288): B = 9415786258 (mod 38654705664), clock 32, endpoint 283111859 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨9415786258, 38654705664⟩, 32, [], 32⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9415786258 38654705664 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 128100 (mod 524288): B = 9444613906 (mod 38654705664), clock 32, endpoint 31553183 + 129140163 z. -/
def route844 : Chain :=
  ⟨⟨9444613906, 38654705664⟩, 32, [], 32⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9444613906 38654705664 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 128127 (mod 524288): B = 9446604562 (mod 38654705664), clock 32, endpoint 31559834 + 129140163 z. -/
def route845 : Chain :=
  ⟨⟨9446604562, 38654705664⟩, 32, [], 32⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9446604562 38654705664 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 128139 (mod 524288): B = 9447489298 (mod 38654705664), clock 32, endpoint 7669757666 + 31381059609 z. -/
def route846 : Chain :=
  ⟨⟨9447489298, 38654705664⟩, 32, [], 32⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9447489298 38654705664 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 128172 (mod 524288): B = 9449922322 (mod 38654705664), clock 32, endpoint 94712753 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨9449922322, 38654705664⟩, 32, [], 32⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9449922322 38654705664 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 128233 (mod 524288): B = 9454419730 (mod 38654705664), clock 32, endpoint 852820445 + 3486784401 z. -/
def route848 : Chain :=
  ⟨⟨9454419730, 38654705664⟩, 32, [], 32⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9454419730 38654705664 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 128325 (mod 524288): B = 9461202706 (mod 38654705664), clock 32, endpoint 853432292 + 3486784401 z. -/
def route849 : Chain :=
  ⟨⟨9461202706, 38654705664⟩, 32, [], 32⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9461202706 38654705664 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 128375 (mod 524288): B = 9464889106 (mod 38654705664), clock 32, endpoint 284588273 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨9464889106, 38654705664⟩, 32, [], 32⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464889106 38654705664 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 128578 (mod 524288): B = 9479855890 (mod 38654705664), clock 32, endpoint 285038291 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨9479855890, 38654705664⟩, 32, [], 32⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9479855890 38654705664 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 128801 (mod 524288): B = 9496297234 (mod 38654705664), clock 32, endpoint 95177549 + 387420489 z. -/
def route852 : Chain :=
  ⟨⟨9496297234, 38654705664⟩, 32, [], 32⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9496297234 38654705664 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 128839 (mod 524288): B = 9499098898 (mod 38654705664), clock 32, endpoint 95205629 + 387420489 z. -/
def route853 : Chain :=
  ⟨⟨9499098898, 38654705664⟩, 32, [], 32⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9499098898 38654705664 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 128954 (mod 524288): B = 9507577618 (mod 38654705664), clock 32, endpoint 7718539187 + 31381059609 z. -/
def route854 : Chain :=
  ⟨⟨9507577618, 38654705664⟩, 32, [], 32⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9507577618 38654705664 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 129325 (mod 524288): B = 9534930706 (mod 38654705664), clock 32, endpoint 860082806 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨9534930706, 38654705664⟩, 32, [], 32⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9534930706 38654705664 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 129429 (mod 524288): B = 9542598418 (mod 38654705664), clock 32, endpoint 95641607 + 387420489 z. -/
def route856 : Chain :=
  ⟨⟨9542598418, 38654705664⟩, 32, [], 32⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9542598418 38654705664 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 129435 (mod 524288): B = 9543040786 (mod 38654705664), clock 32, endpoint 23241987758 + 94143178827 z. -/
def route857 : Chain :=
  ⟨⟨9543040786, 38654705664⟩, 32, [], 32⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9543040786 38654705664 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 129448 (mod 524288): B = 9543999250 (mod 38654705664), clock 32, endpoint 95655647 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨9543999250, 38654705664⟩, 32, [], 32⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9543999250 38654705664 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 129462 (mod 524288): B = 9545031442 (mod 38654705664), clock 32, endpoint 2582981777 + 10460353203 z. -/
def route859 : Chain :=
  ⟨⟨9545031442, 38654705664⟩, 32, [], 32⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9545031442 38654705664 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 129520 (mod 524288): B = 9549307666 (mod 38654705664), clock 32, endpoint 2584138970 + 10460353203 z. -/
def route860 : Chain :=
  ⟨⟨9549307666, 38654705664⟩, 32, [], 32⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9549307666 38654705664 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 129857 (mod 524288): B = 9574154002 (mod 38654705664), clock 32, endpoint 95957876 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨9574154002, 38654705664⟩, 32, [], 32⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574154002 38654705664 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 130200 (mod 524288): B = 9599442706 (mod 38654705664), clock 32, endpoint 865902008 + 3486784401 z. -/
def route862 : Chain :=
  ⟨⟨9599442706, 38654705664⟩, 32, [], 32⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9599442706 38654705664 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 130461 (mod 524288): B = 9618685714 (mod 38654705664), clock 32, endpoint 2602913366 + 10460353203 z. -/
def route863 : Chain :=
  ⟨⟨9618685714, 38654705664⟩, 32, [], 32⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9618685714 38654705664 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 130656 (mod 524288): B = 9633062674 (mod 38654705664), clock 32, endpoint 96548294 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨9633062674, 38654705664⟩, 32, [], 32⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9633062674 38654705664 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 130671 (mod 524288): B = 9634168594 (mod 38654705664), clock 32, endpoint 289678133 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨9634168594, 38654705664⟩, 32, [], 32⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9634168594 38654705664 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 130706 (mod 524288): B = 9636749074 (mod 38654705664), clock 32, endpoint 289755722 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨9636749074, 38654705664⟩, 32, [], 32⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9636749074 38654705664 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 130884 (mod 524288): B = 9649872658 (mod 38654705664), clock 32, endpoint 96716774 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨9649872658, 38654705664⟩, 32, [], 32⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9649872658 38654705664 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 130933 (mod 524288): B = 9653485330 (mod 38654705664), clock 32, endpoint 7836991481 + 31381059609 z. -/
def route868 : Chain :=
  ⟨⟨9653485330, 38654705664⟩, 32, [], 32⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9653485330 38654705664 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 131059 (mod 524288): B = 9662775058 (mod 38654705664), clock 32, endpoint 32282030 + 129140163 z. -/
def route869 : Chain :=
  ⟨⟨9662775058, 38654705664⟩, 32, [], 32⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9662775058 38654705664 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 131112 (mod 524288): B = 9666682642 (mod 38654705664), clock 32, endpoint 96885254 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨9666682642, 38654705664⟩, 32, [], 32⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9666682642 38654705664 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 131268 (mod 524288): B = 9678184210 (mod 38654705664), clock 32, endpoint 32333510 + 129140163 z. -/
def route871 : Chain :=
  ⟨⟨9678184210, 38654705664⟩, 32, [], 32⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9678184210 38654705664 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 131337 (mod 524288): B = 9683271442 (mod 38654705664), clock 32, endpoint 291154547 + 1162261467 z. -/
def route872 : Chain :=
  ⟨⟨9683271442, 38654705664⟩, 32, [], 32⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9683271442 38654705664 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 131427 (mod 524288): B = 9689906962 (mod 38654705664), clock 32, endpoint 97118021 + 387420489 z. -/
def route873 : Chain :=
  ⟨⟨9689906962, 38654705664⟩, 32, [], 32⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9689906962 38654705664 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 131867 (mod 524288): B = 9722347282 (mod 38654705664), clock 32, endpoint 2630965232 + 10460353203 z. -/
def route874 : Chain :=
  ⟨⟨9722347282, 38654705664⟩, 32, [], 32⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9722347282 38654705664 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 132000 (mod 524288): B = 9732153106 (mod 38654705664), clock 32, endpoint 292624310 + 1162261467 z. -/
def route875 : Chain :=
  ⟨⟨9732153106, 38654705664⟩, 32, [], 32⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9732153106 38654705664 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 132179 (mod 524288): B = 9745350418 (mod 38654705664), clock 32, endpoint 879063374 + 3486784401 z. -/
def route876 : Chain :=
  ⟨⟨9745350418, 38654705664⟩, 32, [], 32⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9745350418 38654705664 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 132333 (mod 524288): B = 9756704530 (mod 38654705664), clock 32, endpoint 293362517 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨9756704530, 38654705664⟩, 32, [], 32⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9756704530 38654705664 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 132412 (mod 524288): B = 9762529042 (mod 38654705664), clock 32, endpoint 293537648 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨9762529042, 38654705664⟩, 32, [], 32⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9762529042 38654705664 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 132797 (mod 524288): B = 9790914322 (mod 38654705664), clock 32, endpoint 98130377 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨9790914322, 38654705664⟩, 32, [], 32⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9790914322 38654705664 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 132911 (mod 524288): B = 9799319314 (mod 38654705664), clock 32, endpoint 98214617 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨9799319314, 38654705664⟩, 32, [], 32⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9799319314 38654705664 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 133592 (mod 524288): B = 9849528082 (mod 38654705664), clock 32, endpoint 2665381646 + 10460353203 z. -/
def route881 : Chain :=
  ⟨⟨9849528082, 38654705664⟩, 32, [], 32⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9849528082 38654705664 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 133729 (mod 524288): B = 9859628818 (mod 38654705664), clock 32, endpoint 98819075 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨9859628818, 38654705664⟩, 32, [], 32⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9859628818 38654705664 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 133767 (mod 524288): B = 9862430482 (mod 38654705664), clock 32, endpoint 98847155 + 387420489 z. -/
def route883 : Chain :=
  ⟨⟨9862430482, 38654705664⟩, 32, [], 32⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9862430482 38654705664 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 133834 (mod 524288): B = 9867370258 (mod 38654705664), clock 32, endpoint 98896664 + 387420489 z. -/
def route884 : Chain :=
  ⟨⟨9867370258, 38654705664⟩, 32, [], 32⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9867370258 38654705664 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 133934 (mod 524288): B = 9874743058 (mod 38654705664), clock 32, endpoint 296911676 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨9874743058, 38654705664⟩, 32, [], 32⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9874743058 38654705664 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 133957 (mod 524288): B = 9876438802 (mod 38654705664), clock 32, endpoint 2672663951 + 10460353203 z. -/
def route886 : Chain :=
  ⟨⟨9876438802, 38654705664⟩, 32, [], 32⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9876438802 38654705664 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 134276 (mod 524288): B = 9899958034 (mod 38654705664), clock 32, endpoint 297669836 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨9899958034, 38654705664⟩, 32, [], 32⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9899958034 38654705664 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 134280 (mod 524288): B = 9900252946 (mod 38654705664), clock 32, endpoint 99226235 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨9900252946, 38654705664⟩, 32, [], 32⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9900252946 38654705664 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 134523 (mod 524288): B = 9918168850 (mod 38654705664), clock 32, endpoint 894652175 + 3486784401 z. -/
def route889 : Chain :=
  ⟨⟨9918168850, 38654705664⟩, 32, [], 32⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9918168850 38654705664 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 134629 (mod 524288): B = 9925984018 (mod 38654705664), clock 32, endpoint 298452377 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨9925984018, 38654705664⟩, 32, [], 32⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9925984018 38654705664 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 134671 (mod 524288): B = 9929080594 (mod 38654705664), clock 32, endpoint 99515162 + 387420489 z. -/
def route891 : Chain :=
  ⟨⟨9929080594, 38654705664⟩, 32, [], 32⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9929080594 38654705664 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 134740 (mod 524288): B = 9934167826 (mod 38654705664), clock 32, endpoint 33188717 + 129140163 z. -/
def route892 : Chain :=
  ⟨⟨9934167826, 38654705664⟩, 32, [], 32⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9934167826 38654705664 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 134818 (mod 524288): B = 9939918610 (mod 38654705664), clock 32, endpoint 896614076 + 3486784401 z. -/
def route893 : Chain :=
  ⟨⟨9939918610, 38654705664⟩, 32, [], 32⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9939918610 38654705664 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 135024 (mod 524288): B = 9955106578 (mod 38654705664), clock 32, endpoint 897984083 + 3486784401 z. -/
def route894 : Chain :=
  ⟨⟨9955106578, 38654705664⟩, 32, [], 32⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9955106578 38654705664 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 135283 (mod 524288): B = 9974202130 (mod 38654705664), clock 32, endpoint 33322466 + 129140163 z. -/
def route895 : Chain :=
  ⟨⟨9974202130, 38654705664⟩, 32, [], 32⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9974202130 38654705664 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 135314 (mod 524288): B = 9976487698 (mod 38654705664), clock 32, endpoint 299970911 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨9976487698, 38654705664⟩, 32, [], 32⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9976487698 38654705664 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 135765 (mod 524288): B = 10009739026 (mod 38654705664), clock 32, endpoint 100323569 + 387420489 z. -/
def route897 : Chain :=
  ⟨⟨10009739026, 38654705664⟩, 32, [], 32⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10009739026 38654705664 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 135780 (mod 524288): B = 10010844946 (mod 38654705664), clock 32, endpoint 301003958 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨10010844946, 38654705664⟩, 32, [], 32⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10010844946 38654705664 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 135793 (mod 524288): B = 10011803410 (mod 38654705664), clock 32, endpoint 301032776 + 1162261467 z. -/
def route899 : Chain :=
  ⟨⟨10011803410, 38654705664⟩, 32, [], 32⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10011803410 38654705664 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 135799 (mod 524288): B = 10012245778 (mod 38654705664), clock 32, endpoint 301046078 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨10012245778, 38654705664⟩, 32, [], 32⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10012245778 38654705664 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 136608 (mod 524288): B = 10071891730 (mod 38654705664), clock 32, endpoint 302839499 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨10071891730, 38654705664⟩, 32, [], 32⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10071891730 38654705664 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 136650 (mod 524288): B = 10074988306 (mod 38654705664), clock 32, endpoint 100977536 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨10074988306, 38654705664⟩, 32, [], 32⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10074988306 38654705664 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 136684 (mod 524288): B = 10077495058 (mod 38654705664), clock 32, endpoint 303007979 + 1162261467 z. -/
def route903 : Chain :=
  ⟨⟨10077495058, 38654705664⟩, 32, [], 32⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10077495058 38654705664 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 136835 (mod 524288): B = 10088627986 (mod 38654705664), clock 32, endpoint 910028162 + 3486784401 z. -/
def route904 : Chain :=
  ⟨⟨10088627986, 38654705664⟩, 32, [], 32⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10088627986 38654705664 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 136840 (mod 524288): B = 10088996626 (mod 38654705664), clock 32, endpoint 101117936 + 387420489 z. -/
def route905 : Chain :=
  ⟨⟨10088996626, 38654705664⟩, 32, [], 32⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10088996626 38654705664 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 136843 (mod 524288): B = 10089217810 (mod 38654705664), clock 32, endpoint 2730244097 + 10460353203 z. -/
def route906 : Chain :=
  ⟨⟨10089217810, 38654705664⟩, 32, [], 32⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10089217810 38654705664 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 137019 (mod 524288): B = 10102193938 (mod 38654705664), clock 32, endpoint 911251856 + 3486784401 z. -/
def route907 : Chain :=
  ⟨⟨10102193938, 38654705664⟩, 32, [], 32⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10102193938 38654705664 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 137034 (mod 524288): B = 10103299858 (mod 38654705664), clock 32, endpoint 33753764 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨10103299858, 38654705664⟩, 32, [], 32⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10103299858 38654705664 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 137212 (mod 524288): B = 10116423442 (mod 38654705664), clock 32, endpoint 912535409 + 3486784401 z. -/
def route909 : Chain :=
  ⟨⟨10116423442, 38654705664⟩, 32, [], 32⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10116423442 38654705664 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 137274 (mod 524288): B = 10120994578 (mod 38654705664), clock 32, endpoint 304315913 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨10120994578, 38654705664⟩, 32, [], 32⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10120994578 38654705664 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 137725 (mod 524288): B = 10154245906 (mod 38654705664), clock 32, endpoint 101771903 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨10154245906, 38654705664⟩, 32, [], 32⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10154245906 38654705664 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 138280 (mod 524288): B = 10195164946 (mod 38654705664), clock 32, endpoint 34060673 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨10195164946, 38654705664⟩, 32, [], 32⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10195164946 38654705664 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 138346 (mod 524288): B = 10200030994 (mod 38654705664), clock 32, endpoint 306692363 + 1162261467 z. -/
def route913 : Chain :=
  ⟨⟨10200030994, 38654705664⟩, 32, [], 32⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10200030994 38654705664 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 138499 (mod 524288): B = 10211311378 (mod 38654705664), clock 32, endpoint 921094616 + 3486784401 z. -/
def route914 : Chain :=
  ⟨⟨10211311378, 38654705664⟩, 32, [], 32⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10211311378 38654705664 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 138648 (mod 524288): B = 10222296850 (mod 38654705664), clock 32, endpoint 102453950 + 387420489 z. -/
def route915 : Chain :=
  ⟨⟨10222296850, 38654705664⟩, 32, [], 32⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10222296850 38654705664 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 138679 (mod 524288): B = 10224582418 (mod 38654705664), clock 32, endpoint 307430570 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨10224582418, 38654705664⟩, 32, [], 32⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10224582418 38654705664 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 138772 (mod 524288): B = 10231439122 (mod 38654705664), clock 32, endpoint 102545579 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨10231439122, 38654705664⟩, 32, [], 32⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10231439122 38654705664 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 138862 (mod 524288): B = 10238074642 (mod 38654705664), clock 32, endpoint 307836251 + 1162261467 z. -/
def route918 : Chain :=
  ⟨⟨10238074642, 38654705664⟩, 32, [], 32⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10238074642 38654705664 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 138867 (mod 524288): B = 10238443282 (mod 38654705664), clock 32, endpoint 102615779 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨10238443282, 38654705664⟩, 32, [], 32⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10238443282 38654705664 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 138974 (mod 524288): B = 10246332178 (mod 38654705664), clock 32, endpoint 308084537 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨10246332178, 38654705664⟩, 32, [], 32⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10246332178 38654705664 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 139028 (mod 524288): B = 10250313490 (mod 38654705664), clock 32, endpoint 102734750 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨10250313490, 38654705664⟩, 32, [], 32⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10250313490 38654705664 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 139272 (mod 524288): B = 10268303122 (mod 38654705664), clock 32, endpoint 308745155 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨10268303122, 38654705664⟩, 32, [], 32⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10268303122 38654705664 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 139345 (mod 524288): B = 10273685266 (mod 38654705664), clock 32, endpoint 308906984 + 1162261467 z. -/
def route923 : Chain :=
  ⟨⟨10273685266, 38654705664⟩, 32, [], 32⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10273685266 38654705664 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 139704 (mod 524288): B = 10300153618 (mod 38654705664), clock 32, endpoint 103234277 + 387420489 z. -/
def route924 : Chain :=
  ⟨⟨10300153618, 38654705664⟩, 32, [], 32⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10300153618 38654705664 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 139738 (mod 524288): B = 10302660370 (mod 38654705664), clock 32, endpoint 309778202 + 1162261467 z. -/
def route925 : Chain :=
  ⟨⟨10302660370, 38654705664⟩, 32, [], 32⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10302660370 38654705664 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 139757 (mod 524288): B = 10304061202 (mod 38654705664), clock 32, endpoint 309820322 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨10304061202, 38654705664⟩, 32, [], 32⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10304061202 38654705664 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 139809 (mod 524288): B = 10307895058 (mod 38654705664), clock 32, endpoint 103311866 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨10307895058, 38654705664⟩, 32, [], 32⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10307895058 38654705664 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 139928 (mod 524288): B = 10316668690 (mod 38654705664), clock 32, endpoint 310199402 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨10316668690, 38654705664⟩, 32, [], 32⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10316668690 38654705664 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 139998 (mod 524288): B = 10321829650 (mod 38654705664), clock 32, endpoint 931063736 + 3486784401 z. -/
def route929 : Chain :=
  ⟨⟨10321829650, 38654705664⟩, 32, [], 32⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10321829650 38654705664 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 140154 (mod 524288): B = 10333331218 (mod 38654705664), clock 32, endpoint 2796303647 + 10460353203 z. -/
def route930 : Chain :=
  ⟨⟨10333331218, 38654705664⟩, 32, [], 32⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10333331218 38654705664 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 140176 (mod 524288): B = 10334953234 (mod 38654705664), clock 32, endpoint 310749176 + 1162261467 z. -/
def route931 : Chain :=
  ⟨⟨10334953234, 38654705664⟩, 32, [], 32⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10334953234 38654705664 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 140306 (mod 524288): B = 10344537874 (mod 38654705664), clock 32, endpoint 311037365 + 1162261467 z. -/
def route932 : Chain :=
  ⟨⟨10344537874, 38654705664⟩, 32, [], 32⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10344537874 38654705664 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 140325 (mod 524288): B = 10345938706 (mod 38654705664), clock 32, endpoint 311079485 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨10345938706, 38654705664⟩, 32, [], 32⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10345938706 38654705664 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 140490 (mod 524288): B = 10358103826 (mod 38654705664), clock 32, endpoint 2803007369 + 10460353203 z. -/
def route934 : Chain :=
  ⟨⟨10358103826, 38654705664⟩, 32, [], 32⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10358103826 38654705664 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 140498 (mod 524288): B = 10358693650 (mod 38654705664), clock 32, endpoint 934388993 + 3486784401 z. -/
def route935 : Chain :=
  ⟨⟨10358693650, 38654705664⟩, 32, [], 32⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10358693650 38654705664 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 141061 (mod 524288): B = 10400202514 (mod 38654705664), clock 32, endpoint 2814399695 + 10460353203 z. -/
def route936 : Chain :=
  ⟨⟨10400202514, 38654705664⟩, 32, [], 32⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10400202514 38654705664 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 141264 (mod 524288): B = 10415169298 (mod 38654705664), clock 32, endpoint 2818449857 + 10460353203 z. -/
def route937 : Chain :=
  ⟨⟨10415169298, 38654705664⟩, 32, [], 32⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10415169298 38654705664 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 141327 (mod 524288): B = 10419814162 (mod 38654705664), clock 32, endpoint 313300757 + 1162261467 z. -/
def route938 : Chain :=
  ⟨⟨10419814162, 38654705664⟩, 32, [], 32⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10419814162 38654705664 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 141366 (mod 524288): B = 10422689554 (mod 38654705664), clock 32, endpoint 940161638 + 3486784401 z. -/
def route939 : Chain :=
  ⟨⟨10422689554, 38654705664⟩, 32, [], 32⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10422689554 38654705664 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 141584 (mod 524288): B = 10438762258 (mod 38654705664), clock 32, endpoint 313870484 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨10438762258, 38654705664⟩, 32, [], 32⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10438762258 38654705664 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 141589 (mod 524288): B = 10439130898 (mod 38654705664), clock 32, endpoint 941644703 + 3486784401 z. -/
def route941 : Chain :=
  ⟨⟨10439130898, 38654705664⟩, 32, [], 32⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10439130898 38654705664 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 141683 (mod 524288): B = 10446061330 (mod 38654705664), clock 32, endpoint 104696651 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨10446061330, 38654705664⟩, 32, [], 32⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10446061330 38654705664 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 142032 (mod 524288): B = 10471792402 (mod 38654705664), clock 32, endpoint 944590880 + 3486784401 z. -/
def route943 : Chain :=
  ⟨⟨10471792402, 38654705664⟩, 32, [], 32⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10471792402 38654705664 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 142125 (mod 524288): B = 10478649106 (mod 38654705664), clock 32, endpoint 945209378 + 3486784401 z. -/
def route944 : Chain :=
  ⟨⟨10478649106, 38654705664⟩, 32, [], 32⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10478649106 38654705664 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 142133 (mod 524288): B = 10479238930 (mod 38654705664), clock 32, endpoint 2835787745 + 10460353203 z. -/
def route945 : Chain :=
  ⟨⟨10479238930, 38654705664⟩, 32, [], 32⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10479238930 38654705664 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 142307 (mod 524288): B = 10492067602 (mod 38654705664), clock 32, endpoint 315473258 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨10492067602, 38654705664⟩, 32, [], 32⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10492067602 38654705664 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 142466 (mod 524288): B = 10503790354 (mod 38654705664), clock 32, endpoint 2842431608 + 10460353203 z. -/
def route947 : Chain :=
  ⟨⟨10503790354, 38654705664⟩, 32, [], 32⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10503790354 38654705664 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 142618 (mod 524288): B = 10514997010 (mod 38654705664), clock 32, endpoint 316162694 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨10514997010, 38654705664⟩, 32, [], 32⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10514997010 38654705664 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 142711 (mod 524288): B = 10521853714 (mod 38654705664), clock 32, endpoint 105456287 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨10521853714, 38654705664⟩, 32, [], 32⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10521853714 38654705664 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 142933 (mod 524288): B = 10538221330 (mod 38654705664), clock 32, endpoint 35206778 + 129140163 z. -/
def route950 : Chain :=
  ⟨⟨10538221330, 38654705664⟩, 32, [], 32⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10538221330 38654705664 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 143199 (mod 524288): B = 10557832978 (mod 38654705664), clock 32, endpoint 35272298 + 129140163 z. -/
def route951 : Chain :=
  ⟨⟨10557832978, 38654705664⟩, 32, [], 32⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10557832978 38654705664 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 143268 (mod 524288): B = 10562920210 (mod 38654705664), clock 32, endpoint 317603639 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨10562920210, 38654705664⟩, 32, [], 32⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10562920210 38654705664 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 143287 (mod 524288): B = 10564321042 (mod 38654705664), clock 32, endpoint 317645759 + 1162261467 z. -/
def route953 : Chain :=
  ⟨⟨10564321042, 38654705664⟩, 32, [], 32⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10564321042 38654705664 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 143358 (mod 524288): B = 10569555730 (mod 38654705664), clock 32, endpoint 105934385 + 387420489 z. -/
def route954 : Chain :=
  ⟨⟨10569555730, 38654705664⟩, 32, [], 32⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10569555730 38654705664 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 143715 (mod 524288): B = 10595876626 (mod 38654705664), clock 32, endpoint 318594566 + 1162261467 z. -/
def route955 : Chain :=
  ⟨⟨10595876626, 38654705664⟩, 32, [], 32⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10595876626 38654705664 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 143729 (mod 524288): B = 10596908818 (mod 38654705664), clock 32, endpoint 106208534 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨10596908818, 38654705664⟩, 32, [], 32⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10596908818 38654705664 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 143786 (mod 524288): B = 10601111314 (mod 38654705664), clock 32, endpoint 106250654 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨10601111314, 38654705664⟩, 32, [], 32⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10601111314 38654705664 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 143789 (mod 524288): B = 10601332498 (mod 38654705664), clock 32, endpoint 956275832 + 3486784401 z. -/
def route958 : Chain :=
  ⟨⟨10601332498, 38654705664⟩, 32, [], 32⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10601332498 38654705664 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 144008 (mod 524288): B = 10617478930 (mod 38654705664), clock 32, endpoint 35471567 + 129140163 z. -/
def route959 : Chain :=
  ⟨⟨10617478930, 38654705664⟩, 32, [], 32⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10617478930 38654705664 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 144103 (mod 524288): B = 10624483090 (mod 38654705664), clock 32, endpoint 35494967 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨10624483090, 38654705664⟩, 32, [], 32⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10624483090 38654705664 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 144272 (mod 524288): B = 10636943122 (mod 38654705664), clock 32, endpoint 959488031 + 3486784401 z. -/
def route961 : Chain :=
  ⟨⟨10636943122, 38654705664⟩, 32, [], 32⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10636943122 38654705664 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 144357 (mod 524288): B = 10643210002 (mod 38654705664), clock 32, endpoint 106672592 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨10643210002, 38654705664⟩, 32, [], 32⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10643210002 38654705664 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 144391 (mod 524288): B = 10645716754 (mod 38654705664), clock 32, endpoint 25927544927 + 94143178827 z. -/
def route963 : Chain :=
  ⟨⟨10645716754, 38654705664⟩, 32, [], 32⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10645716754 38654705664 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 144414 (mod 524288): B = 10647412498 (mod 38654705664), clock 32, endpoint 106714712 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨10647412498, 38654705664⟩, 32, [], 32⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10647412498 38654705664 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 144690 (mod 524288): B = 10667761426 (mod 38654705664), clock 32, endpoint 106918661 + 387420489 z. -/
def route965 : Chain :=
  ⟨⟨10667761426, 38654705664⟩, 32, [], 32⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10667761426 38654705664 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 144737 (mod 524288): B = 10671226642 (mod 38654705664), clock 32, endpoint 106953392 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨10671226642, 38654705664⟩, 32, [], 32⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10671226642 38654705664 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 144770 (mod 524288): B = 10673659666 (mod 38654705664), clock 32, endpoint 962799986 + 3486784401 z. -/
def route967 : Chain :=
  ⟨⟨10673659666, 38654705664⟩, 32, [], 32⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10673659666 38654705664 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 144961 (mod 524288): B = 10687741714 (mod 38654705664), clock 32, endpoint 321356747 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨10687741714, 38654705664⟩, 32, [], 32⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10687741714 38654705664 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 145121 (mod 524288): B = 10699538194 (mod 38654705664), clock 32, endpoint 35745716 + 129140163 z. -/
def route969 : Chain :=
  ⟨⟨10699538194, 38654705664⟩, 32, [], 32⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10699538194 38654705664 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 145765 (mod 524288): B = 10747019026 (mod 38654705664), clock 32, endpoint 107713028 + 387420489 z. -/
def route970 : Chain :=
  ⟨⟨10747019026, 38654705664⟩, 32, [], 32⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10747019026 38654705664 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 145769 (mod 524288): B = 10747313938 (mod 38654705664), clock 32, endpoint 969443849 + 3486784401 z. -/
def route971 : Chain :=
  ⟨⟨10747313938, 38654705664⟩, 32, [], 32⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10747313938 38654705664 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 145861 (mod 524288): B = 10754096914 (mod 38654705664), clock 32, endpoint 8730501266 + 31381059609 z. -/
def route972 : Chain :=
  ⟨⟨10754096914, 38654705664⟩, 32, [], 32⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10754096914 38654705664 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 146018 (mod 524288): B = 10765672210 (mod 38654705664), clock 32, endpoint 2913299480 + 10460353203 z. -/
def route973 : Chain :=
  ⟨⟨10765672210, 38654705664⟩, 32, [], 32⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10765672210 38654705664 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 146669 (mod 524288): B = 10813669138 (mod 38654705664), clock 32, endpoint 108381035 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨10813669138, 38654705664⟩, 32, [], 32⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10813669138 38654705664 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 146735 (mod 524288): B = 10818535186 (mod 38654705664), clock 32, endpoint 108429806 + 387420489 z. -/
def route975 : Chain :=
  ⟨⟨10818535186, 38654705664⟩, 32, [], 32⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10818535186 38654705664 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 146768 (mod 524288): B = 10820968210 (mod 38654705664), clock 32, endpoint 976087712 + 3486784401 z. -/
def route976 : Chain :=
  ⟨⟨10820968210, 38654705664⟩, 32, [], 32⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10820968210 38654705664 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 146929 (mod 524288): B = 10832838418 (mod 38654705664), clock 32, endpoint 36191054 + 129140163 z. -/
def route977 : Chain :=
  ⟨⟨10832838418, 38654705664⟩, 32, [], 32⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10832838418 38654705664 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 146940 (mod 524288): B = 10833649426 (mod 38654705664), clock 32, endpoint 325743869 + 1162261467 z. -/
def route978 : Chain :=
  ⟨⟨10833649426, 38654705664⟩, 32, [], 32⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10833649426 38654705664 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 147101 (mod 524288): B = 10845519634 (mod 38654705664), clock 32, endpoint 978302333 + 3486784401 z. -/
def route979 : Chain :=
  ⟨⟨10845519634, 38654705664⟩, 32, [], 32⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10845519634 38654705664 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 147225 (mod 524288): B = 10854661906 (mod 38654705664), clock 32, endpoint 326375669 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨10854661906, 38654705664⟩, 32, [], 32⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10854661906 38654705664 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 147226 (mod 524288): B = 10854735634 (mod 38654705664), clock 32, endpoint 326377883 + 1162261467 z. -/
def route981 : Chain :=
  ⟨⟨10854735634, 38654705664⟩, 32, [], 32⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10854735634 38654705664 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 147250 (mod 524288): B = 10856505106 (mod 38654705664), clock 32, endpoint 979293260 + 3486784401 z. -/
def route982 : Chain :=
  ⟨⟨10856505106, 38654705664⟩, 32, [], 32⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10856505106 38654705664 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 147254 (mod 524288): B = 10856800018 (mod 38654705664), clock 32, endpoint 979319861 + 3486784401 z. -/
def route983 : Chain :=
  ⟨⟨10856800018, 38654705664⟩, 32, [], 32⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10856800018 38654705664 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 147331 (mod 524288): B = 10862477074 (mod 38654705664), clock 32, endpoint 26455462670 + 94143178827 z. -/
def route984 : Chain :=
  ⟨⟨10862477074, 38654705664⟩, 32, [], 32⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10862477074 38654705664 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 147445 (mod 524288): B = 10870882066 (mod 38654705664), clock 32, endpoint 2941770332 + 10460353203 z. -/
def route985 : Chain :=
  ⟨⟨10870882066, 38654705664⟩, 32, [], 32⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10870882066 38654705664 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 147613 (mod 524288): B = 10883268370 (mod 38654705664), clock 32, endpoint 327235799 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨10883268370, 38654705664⟩, 32, [], 32⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10883268370 38654705664 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 147794 (mod 524288): B = 10896613138 (mod 38654705664), clock 32, endpoint 2948733416 + 10460353203 z. -/
def route987 : Chain :=
  ⟨⟨10896613138, 38654705664⟩, 32, [], 32⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10896613138 38654705664 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 148239 (mod 524288): B = 10929422098 (mod 38654705664), clock 32, endpoint 985870622 + 3486784401 z. -/
def route988 : Chain :=
  ⟨⟨10929422098, 38654705664⟩, 32, [], 32⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10929422098 38654705664 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 148349 (mod 524288): B = 10937532178 (mod 38654705664), clock 32, endpoint 26638258691 + 94143178827 z. -/
def route989 : Chain :=
  ⟨⟨10937532178, 38654705664⟩, 32, [], 32⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10937532178 38654705664 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 148705 (mod 524288): B = 10963779346 (mod 38654705664), clock 32, endpoint 109885529 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨10963779346, 38654705664⟩, 32, [], 32⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10963779346 38654705664 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 149136 (mod 524288): B = 10995556114 (mod 38654705664), clock 32, endpoint 991836128 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨10995556114, 38654705664⟩, 32, [], 32⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10995556114 38654705664 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 149451 (mod 524288): B = 11018780434 (mod 38654705664), clock 32, endpoint 993931040 + 3486784401 z. -/
def route992 : Chain :=
  ⟨⟨11018780434, 38654705664⟩, 32, [], 32⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11018780434 38654705664 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 149611 (mod 524288): B = 11030576914 (mod 38654705664), clock 32, endpoint 331665041 + 1162261467 z. -/
def route993 : Chain :=
  ⟨⟨11030576914, 38654705664⟩, 32, [], 32⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11030576914 38654705664 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 149746 (mod 524288): B = 11040530194 (mod 38654705664), clock 32, endpoint 995892941 + 3486784401 z. -/
def route994 : Chain :=
  ⟨⟨11040530194, 38654705664⟩, 32, [], 32⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11040530194 38654705664 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 149928 (mod 524288): B = 11053948690 (mod 38654705664), clock 32, endpoint 332367779 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨11053948690, 38654705664⟩, 32, [], 32⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11053948690 38654705664 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 149937 (mod 524288): B = 11054612242 (mod 38654705664), clock 32, endpoint 332387732 + 1162261467 z. -/
def route996 : Chain :=
  ⟨⟨11054612242, 38654705664⟩, 32, [], 32⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11054612242 38654705664 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 149986 (mod 524288): B = 11058224914 (mod 38654705664), clock 32, endpoint 997489064 + 3486784401 z. -/
def route997 : Chain :=
  ⟨⟨11058224914, 38654705664⟩, 32, [], 32⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11058224914 38654705664 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 150128 (mod 524288): B = 11068694290 (mod 38654705664), clock 32, endpoint 332811146 + 1162261467 z. -/
def route998 : Chain :=
  ⟨⟨11068694290, 38654705664⟩, 32, [], 32⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11068694290 38654705664 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 150480 (mod 524288): B = 11094646546 (mod 38654705664), clock 32, endpoint 333591473 + 1162261467 z. -/
def route999 : Chain :=
  ⟨⟨11094646546, 38654705664⟩, 32, [], 32⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11094646546 38654705664 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 150617 (mod 524288): B = 11104747282 (mod 38654705664), clock 32, endpoint 111298394 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨11104747282, 38654705664⟩, 32, [], 32⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11104747282 38654705664 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 150760 (mod 524288): B = 11115290386 (mod 38654705664), clock 32, endpoint 111404063 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨11115290386, 38654705664⟩, 32, [], 32⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11115290386 38654705664 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 150970 (mod 524288): B = 11130773266 (mod 38654705664), clock 32, endpoint 1004033171 + 3486784401 z. -/
def route1002 : Chain :=
  ⟨⟨11130773266, 38654705664⟩, 32, [], 32⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11130773266 38654705664 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 151312 (mod 524288): B = 11155988242 (mod 38654705664), clock 32, endpoint 111811961 + 387420489 z. -/
def route1003 : Chain :=
  ⟨⟨11155988242, 38654705664⟩, 32, [], 32⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11155988242 38654705664 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 151536 (mod 524288): B = 11172503314 (mod 38654705664), clock 32, endpoint 335932454 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨11172503314, 38654705664⟩, 32, [], 32⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11172503314 38654705664 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 151645 (mod 524288): B = 11180539666 (mod 38654705664), clock 32, endpoint 112058030 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨11180539666, 38654705664⟩, 32, [], 32⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11180539666 38654705664 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 151966 (mod 524288): B = 11204206354 (mod 38654705664), clock 32, endpoint 1010657081 + 3486784401 z. -/
def route1006 : Chain :=
  ⟨⟨11204206354, 38654705664⟩, 32, [], 32⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11204206354 38654705664 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 152218 (mod 524288): B = 11222785810 (mod 38654705664), clock 32, endpoint 337444337 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨11222785810, 38654705664⟩, 32, [], 32⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11222785810 38654705664 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 152596 (mod 524288): B = 11250654994 (mod 38654705664), clock 32, endpoint 112760768 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨11250654994, 38654705664⟩, 32, [], 32⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11250654994 38654705664 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 152720 (mod 524288): B = 11259797266 (mod 38654705664), clock 32, endpoint 112852397 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨11259797266, 38654705664⟩, 32, [], 32⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11259797266 38654705664 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 152773 (mod 524288): B = 11263704850 (mod 38654705664), clock 32, endpoint 338674682 + 1162261467 z. -/
def route1010 : Chain :=
  ⟨⟨11263704850, 38654705664⟩, 32, [], 32⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11263704850 38654705664 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 153681 (mod 524288): B = 11330649874 (mod 38654705664), clock 32, endpoint 113562524 + 387420489 z. -/
def route1011 : Chain :=
  ⟨⟨11330649874, 38654705664⟩, 32, [], 32⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11330649874 38654705664 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 153903 (mod 524288): B = 11347017490 (mod 38654705664), clock 32, endpoint 37908857 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨11347017490, 38654705664⟩, 32, [], 32⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11347017490 38654705664 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 154224 (mod 524288): B = 11370684178 (mod 38654705664), clock 32, endpoint 1025673941 + 3486784401 z. -/
def route1013 : Chain :=
  ⟨⟨11370684178, 38654705664⟩, 32, [], 32⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11370684178 38654705664 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 154235 (mod 524288): B = 11371495186 (mod 38654705664), clock 32, endpoint 341915699 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨11371495186, 38654705664⟩, 32, [], 32⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11371495186 38654705664 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 154243 (mod 524288): B = 11372085010 (mod 38654705664), clock 32, endpoint 1025800301 + 3486784401 z. -/
def route1015 : Chain :=
  ⟨⟨11372085010, 38654705664⟩, 32, [], 32⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11372085010 38654705664 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 154629 (mod 524288): B = 11400544018 (mod 38654705664), clock 32, endpoint 1028367398 + 3486784401 z. -/
def route1016 : Chain :=
  ⟨⟨11400544018, 38654705664⟩, 32, [], 32⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11400544018 38654705664 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 154722 (mod 524288): B = 11407400722 (mod 38654705664), clock 32, endpoint 1028985896 + 3486784401 z. -/
def route1017 : Chain :=
  ⟨⟨11407400722, 38654705664⟩, 32, [], 32⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11407400722 38654705664 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 154737 (mod 524288): B = 11408506642 (mod 38654705664), clock 32, endpoint 114342851 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨11408506642, 38654705664⟩, 32, [], 32⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11408506642 38654705664 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 154741 (mod 524288): B = 11408801554 (mod 38654705664), clock 32, endpoint 1029112256 + 3486784401 z. -/
def route1019 : Chain :=
  ⟨⟨11408801554, 38654705664⟩, 32, [], 32⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11408801554 38654705664 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 154856 (mod 524288): B = 11417280274 (mod 38654705664), clock 32, endpoint 343292357 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨11417280274, 38654705664⟩, 32, [], 32⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11417280274 38654705664 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 155270 (mod 524288): B = 11447803666 (mod 38654705664), clock 32, endpoint 114736709 + 387420489 z. -/
def route1021 : Chain :=
  ⟨⟨11447803666, 38654705664⟩, 32, [], 32⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11447803666 38654705664 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 155646 (mod 524288): B = 11475525394 (mod 38654705664), clock 32, endpoint 345043658 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨11475525394, 38654705664⟩, 32, [], 32⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11475525394 38654705664 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 155739 (mod 524288): B = 11482382098 (mod 38654705664), clock 32, endpoint 1035749468 + 3486784401 z. -/
def route1023 : Chain :=
  ⟨⟨11482382098, 38654705664⟩, 32, [], 32⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11482382098 38654705664 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 155970 (mod 524288): B = 11499413266 (mod 38654705664), clock 32, endpoint 3111857210 + 10460353203 z. -/
def route1024 : Chain :=
  ⟨⟨11499413266, 38654705664⟩, 32, [], 32⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11499413266 38654705664 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 156165 (mod 524288): B = 11513790226 (mod 38654705664), clock 32, endpoint 1038582587 + 3486784401 z. -/
def route1025 : Chain :=
  ⟨⟨11513790226, 38654705664⟩, 32, [], 32⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11513790226 38654705664 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 156265 (mod 524288): B = 11521163026 (mod 38654705664), clock 32, endpoint 252537175973 + 847288609443 z. -/
def route1026 : Chain :=
  ⟨⟨11521163026, 38654705664⟩, 32, [], 32⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11521163026 38654705664 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 156307 (mod 524288): B = 11524259602 (mod 38654705664), clock 32, endpoint 115502996 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨11524259602, 38654705664⟩, 32, [], 32⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11524259602 38654705664 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 156333 (mod 524288): B = 11526176530 (mod 38654705664), clock 32, endpoint 3119099618 + 10460353203 z. -/
def route1028 : Chain :=
  ⟨⟨11526176530, 38654705664⟩, 32, [], 32⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11526176530 38654705664 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 156554 (mod 524288): B = 11542470418 (mod 38654705664), clock 32, endpoint 115685516 + 387420489 z. -/
def route1029 : Chain :=
  ⟨⟨11542470418, 38654705664⟩, 32, [], 32⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11542470418 38654705664 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 156645 (mod 524288): B = 11549179666 (mod 38654705664), clock 32, endpoint 347258279 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨11549179666, 38654705664⟩, 32, [], 32⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11549179666 38654705664 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 156843 (mod 524288): B = 11563777810 (mod 38654705664), clock 32, endpoint 38633024 + 129140163 z. -/
def route1031 : Chain :=
  ⟨⟨11563777810, 38654705664⟩, 32, [], 32⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11563777810 38654705664 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 156869 (mod 524288): B = 11565694738 (mod 38654705664), clock 32, endpoint 1043264549 + 3486784401 z. -/
def route1032 : Chain :=
  ⟨⟨11565694738, 38654705664⟩, 32, [], 32⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11565694738 38654705664 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 156886 (mod 524288): B = 11566948114 (mod 38654705664), clock 32, endpoint 1043377607 + 3486784401 z. -/
def route1033 : Chain :=
  ⟨⟨11566948114, 38654705664⟩, 32, [], 32⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11566948114 38654705664 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 156888 (mod 524288): B = 11567095570 (mod 38654705664), clock 32, endpoint 9390518183 + 31381059609 z. -/
def route1034 : Chain :=
  ⟨⟨11567095570, 38654705664⟩, 32, [], 32⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11567095570 38654705664 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 157052 (mod 524288): B = 11579186962 (mod 38654705664), clock 32, endpoint 38684504 + 129140163 z. -/
def route1035 : Chain :=
  ⟨⟨11579186962, 38654705664⟩, 32, [], 32⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11579186962 38654705664 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 157061 (mod 524288): B = 11579850514 (mod 38654705664), clock 32, endpoint 3133624340 + 10460353203 z. -/
def route1036 : Chain :=
  ⟨⟨11579850514, 38654705664⟩, 32, [], 32⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11579850514 38654705664 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 157124 (mod 524288): B = 11584495378 (mod 38654705664), clock 32, endpoint 116106716 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨11584495378, 38654705664⟩, 32, [], 32⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11584495378 38654705664 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 157397 (mod 524288): B = 11604623122 (mod 38654705664), clock 32, endpoint 3140328062 + 10460353203 z. -/
def route1038 : Chain :=
  ⟨⟨11604623122, 38654705664⟩, 32, [], 32⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11604623122 38654705664 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 157534 (mod 524288): B = 11614723858 (mod 38654705664), clock 32, endpoint 116409683 + 387420489 z. -/
def route1039 : Chain :=
  ⟨⟨11614723858, 38654705664⟩, 32, [], 32⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11614723858 38654705664 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 157956 (mod 524288): B = 11645837074 (mod 38654705664), clock 32, endpoint 38907173 + 129140163 z. -/
def route1040 : Chain :=
  ⟨⟨11645837074, 38654705664⟩, 32, [], 32⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11645837074 38654705664 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 157983 (mod 524288): B = 11647827730 (mod 38654705664), clock 32, endpoint 38913824 + 129140163 z. -/
def route1041 : Chain :=
  ⟨⟨11647827730, 38654705664⟩, 32, [], 32⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11647827730 38654705664 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 158028 (mod 524288): B = 11651145490 (mod 38654705664), clock 32, endpoint 116774723 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨11651145490, 38654705664⟩, 32, [], 32⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11651145490 38654705664 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 158235 (mod 524288): B = 11666407186 (mod 38654705664), clock 32, endpoint 9471142343 + 31381059609 z. -/
def route1043 : Chain :=
  ⟨⟨11666407186, 38654705664⟩, 32, [], 32⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11666407186 38654705664 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 158339 (mod 524288): B = 11674074898 (mod 38654705664), clock 32, endpoint 3159122411 + 10460353203 z. -/
def route1044 : Chain :=
  ⟨⟨11674074898, 38654705664⟩, 32, [], 32⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11674074898 38654705664 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 158520 (mod 524288): B = 11687419666 (mod 38654705664), clock 32, endpoint 1054244546 + 3486784401 z. -/
def route1045 : Chain :=
  ⟨⟨11687419666, 38654705664⟩, 32, [], 32⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11687419666 38654705664 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 158552 (mod 524288): B = 11689778962 (mod 38654705664), clock 32, endpoint 117161930 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨11689778962, 38654705664⟩, 32, [], 32⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11689778962 38654705664 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 158583 (mod 524288): B = 11692064530 (mod 38654705664), clock 32, endpoint 351554510 + 1162261467 z. -/
def route1047 : Chain :=
  ⟨⟨11692064530, 38654705664⟩, 32, [], 32⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11692064530 38654705664 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 159088 (mod 524288): B = 11729297170 (mod 38654705664), clock 32, endpoint 1058022038 + 3486784401 z. -/
def route1048 : Chain :=
  ⟨⟨11729297170, 38654705664⟩, 32, [], 32⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11729297170 38654705664 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 159380 (mod 524288): B = 11750825746 (mod 38654705664), clock 32, endpoint 1059963995 + 3486784401 z. -/
def route1049 : Chain :=
  ⟨⟨11750825746, 38654705664⟩, 32, [], 32⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11750825746 38654705664 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 159832 (mod 524288): B = 11784150802 (mod 38654705664), clock 32, endpoint 354323342 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨11784150802, 38654705664⟩, 32, [], 32⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11784150802 38654705664 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 159840 (mod 524288): B = 11784740626 (mod 38654705664), clock 32, endpoint 39371231 + 129140163 z. -/
def route1051 : Chain :=
  ⟨⟨11784740626, 38654705664⟩, 32, [], 32⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11784740626 38654705664 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 159961 (mod 524288): B = 11793661714 (mod 38654705664), clock 32, endpoint 1063827938 + 3486784401 z. -/
def route1052 : Chain :=
  ⟨⟨11793661714, 38654705664⟩, 32, [], 32⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11793661714 38654705664 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 160210 (mod 524288): B = 11812019986 (mod 38654705664), clock 32, endpoint 355161305 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨11812019986, 38654705664⟩, 32, [], 32⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11812019986 38654705664 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 160964 (mod 524288): B = 11867610898 (mod 38654705664), clock 32, endpoint 356832803 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨11867610898, 38654705664⟩, 32, [], 32⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11867610898 38654705664 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 161264 (mod 524288): B = 11889729298 (mod 38654705664), clock 32, endpoint 119165951 + 387420489 z. -/
def route1055 : Chain :=
  ⟨⟨11889729298, 38654705664⟩, 32, [], 32⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11889729298 38654705664 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 161270 (mod 524288): B = 11890171666 (mod 38654705664), clock 32, endpoint 1072533458 + 3486784401 z. -/
def route1056 : Chain :=
  ⟨⟨11890171666, 38654705664⟩, 32, [], 32⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11890171666 38654705664 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 161507 (mod 524288): B = 11907645202 (mod 38654705664), clock 32, endpoint 358036544 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨11907645202, 38654705664⟩, 32, [], 32⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11907645202 38654705664 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 161590 (mod 524288): B = 11913764626 (mod 38654705664), clock 32, endpoint 1074661622 + 3486784401 z. -/
def route1058 : Chain :=
  ⟨⟨11913764626, 38654705664⟩, 32, [], 32⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11913764626 38654705664 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 161605 (mod 524288): B = 11914870546 (mod 38654705664), clock 32, endpoint 3224284139 + 10460353203 z. -/
def route1059 : Chain :=
  ⟨⟨11914870546, 38654705664⟩, 32, [], 32⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11914870546 38654705664 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 161857 (mod 524288): B = 11933450002 (mod 38654705664), clock 32, endpoint 39868049 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨11933450002, 38654705664⟩, 32, [], 32⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11933450002 38654705664 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 162282 (mod 524288): B = 11964784402 (mod 38654705664), clock 32, endpoint 119918198 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨11964784402, 38654705664⟩, 32, [], 32⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11964784402 38654705664 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 162362 (mod 524288): B = 11970682642 (mod 38654705664), clock 32, endpoint 1079795819 + 3486784401 z. -/
def route1062 : Chain :=
  ⟨⟨11970682642, 38654705664⟩, 32, [], 32⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11970682642 38654705664 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 162370 (mod 524288): B = 11971272466 (mod 38654705664), clock 32, endpoint 3239547068 + 10460353203 z. -/
def route1063 : Chain :=
  ⟨⟨11971272466, 38654705664⟩, 32, [], 32⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11971272466 38654705664 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 162541 (mod 524288): B = 11983879954 (mod 38654705664), clock 32, endpoint 360328754 + 1162261467 z. -/
def route1064 : Chain :=
  ⟨⟨11983879954, 38654705664⟩, 32, [], 32⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11983879954 38654705664 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 162653 (mod 524288): B = 11992137490 (mod 38654705664), clock 32, endpoint 120192347 + 387420489 z. -/
def route1065 : Chain :=
  ⟨⟨11992137490, 38654705664⟩, 32, [], 32⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11992137490 38654705664 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 162672 (mod 524288): B = 11993538322 (mod 38654705664), clock 32, endpoint 120206387 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨11993538322, 38654705664⟩, 32, [], 32⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11993538322 38654705664 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 162842 (mod 524288): B = 12006072082 (mod 38654705664), clock 32, endpoint 1082988065 + 3486784401 z. -/
def route1067 : Chain :=
  ⟨⟨12006072082, 38654705664⟩, 32, [], 32⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12006072082 38654705664 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 162869 (mod 524288): B = 12008062738 (mod 38654705664), clock 32, endpoint 3249502886 + 10460353203 z. -/
def route1068 : Chain :=
  ⟨⟨12008062738, 38654705664⟩, 32, [], 32⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12008062738 38654705664 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 163077 (mod 524288): B = 12023398162 (mod 38654705664), clock 32, endpoint 361516979 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨12023398162, 38654705664⟩, 32, [], 32⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12023398162 38654705664 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 163191 (mod 524288): B = 12031803154 (mod 38654705664), clock 32, endpoint 361769699 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨12031803154, 38654705664⟩, 32, [], 32⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12031803154 38654705664 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 163600 (mod 524288): B = 12061957906 (mod 38654705664), clock 32, endpoint 362676386 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨12061957906, 38654705664⟩, 32, [], 32⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12061957906 38654705664 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 163633 (mod 524288): B = 12064390930 (mod 38654705664), clock 32, endpoint 120916514 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨12064390930, 38654705664⟩, 32, [], 32⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12064390930 38654705664 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 163873 (mod 524288): B = 12082085650 (mod 38654705664), clock 32, endpoint 363281582 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨12082085650, 38654705664⟩, 32, [], 32⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12082085650 38654705664 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 164261 (mod 524288): B = 12110692114 (mod 38654705664), clock 32, endpoint 121380572 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨12110692114, 38654705664⟩, 32, [], 32⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12110692114 38654705664 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 164651 (mod 524288): B = 12139446034 (mod 38654705664), clock 32, endpoint 121668761 + 387420489 z. -/
def route1075 : Chain :=
  ⟨⟨12139446034, 38654705664⟩, 32, [], 32⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12139446034 38654705664 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 164686 (mod 524288): B = 12142026514 (mod 38654705664), clock 32, endpoint 121694624 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨12142026514, 38654705664⟩, 32, [], 32⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12142026514 38654705664 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 165170 (mod 524288): B = 12177710866 (mod 38654705664), clock 32, endpoint 366156821 + 1162261467 z. -/
def route1077 : Chain :=
  ⟨⟨12177710866, 38654705664⟩, 32, [], 32⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12177710866 38654705664 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 165186 (mod 524288): B = 12178890514 (mod 38654705664), clock 32, endpoint 366192290 + 1162261467 z. -/
def route1078 : Chain :=
  ⟨⟨12178890514, 38654705664⟩, 32, [], 32⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12178890514 38654705664 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 165691 (mod 524288): B = 12216123154 (mod 38654705664), clock 32, endpoint 1101935378 + 3486784401 z. -/
def route1079 : Chain :=
  ⟨⟨12216123154, 38654705664⟩, 32, [], 32⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12216123154 38654705664 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 165898 (mod 524288): B = 12231384850 (mod 38654705664), clock 32, endpoint 1103312036 + 3486784401 z. -/
def route1080 : Chain :=
  ⟨⟨12231384850, 38654705664⟩, 32, [], 32⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12231384850 38654705664 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 166006 (mod 524288): B = 12239347474 (mod 38654705664), clock 32, endpoint 1104030290 + 3486784401 z. -/
def route1081 : Chain :=
  ⟨⟨12239347474, 38654705664⟩, 32, [], 32⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12239347474 38654705664 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 166074 (mod 524288): B = 12244360978 (mod 38654705664), clock 32, endpoint 368160842 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨12244360978, 38654705664⟩, 32, [], 32⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12244360978 38654705664 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 166174 (mod 524288): B = 12251733778 (mod 38654705664), clock 32, endpoint 1105147577 + 3486784401 z. -/
def route1083 : Chain :=
  ⟨⟨12251733778, 38654705664⟩, 32, [], 32⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12251733778 38654705664 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 166316 (mod 524288): B = 12262203154 (mod 38654705664), clock 32, endpoint 122899106 + 387420489 z. -/
def route1084 : Chain :=
  ⟨⟨12262203154, 38654705664⟩, 32, [], 32⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12262203154 38654705664 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 166554 (mod 524288): B = 12279750418 (mod 38654705664), clock 32, endpoint 123074975 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨12279750418, 38654705664⟩, 32, [], 32⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12279750418 38654705664 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 166632 (mod 524288): B = 12285501202 (mod 38654705664), clock 32, endpoint 41044205 + 129140163 z. -/
def route1086 : Chain :=
  ⟨⟨12285501202, 38654705664⟩, 32, [], 32⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12285501202 38654705664 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 166654 (mod 524288): B = 12287123218 (mod 38654705664), clock 32, endpoint 369446609 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨12287123218, 38654705664⟩, 32, [], 32⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12287123218 38654705664 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 166696 (mod 524288): B = 12290219794 (mod 38654705664), clock 32, endpoint 123179906 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨12290219794, 38654705664⟩, 32, [], 32⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12290219794 38654705664 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 167130 (mod 524288): B = 12322217746 (mod 38654705664), clock 32, endpoint 370501823 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨12322217746, 38654705664⟩, 32, [], 32⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12322217746 38654705664 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 167149 (mod 524288): B = 12323618578 (mod 38654705664), clock 32, endpoint 370543943 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨12323618578, 38654705664⟩, 32, [], 32⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12323618578 38654705664 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 167273 (mod 524288): B = 12332760850 (mod 38654705664), clock 32, endpoint 3337369472 + 10460353203 z. -/
def route1091 : Chain :=
  ⟨⟨12332760850, 38654705664⟩, 32, [], 32⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12332760850 38654705664 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 167524 (mod 524288): B = 12351266578 (mod 38654705664), clock 32, endpoint 123791753 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨12351266578, 38654705664⟩, 32, [], 32⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12351266578 38654705664 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 167558 (mod 524288): B = 12353773330 (mod 38654705664), clock 32, endpoint 371450630 + 1162261467 z. -/
def route1093 : Chain :=
  ⟨⟨12353773330, 38654705664⟩, 32, [], 32⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12353773330 38654705664 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 167725 (mod 524288): B = 12366085906 (mod 38654705664), clock 32, endpoint 10039162700 + 31381059609 z. -/
def route1094 : Chain :=
  ⟨⟨12366085906, 38654705664⟩, 32, [], 32⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12366085906 38654705664 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 167877 (mod 524288): B = 12377292562 (mod 38654705664), clock 32, endpoint 1116473402 + 3486784401 z. -/
def route1095 : Chain :=
  ⟨⟨12377292562, 38654705664⟩, 32, [], 32⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12377292562 38654705664 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 167923 (mod 524288): B = 12380684050 (mod 38654705664), clock 32, endpoint 124086593 + 387420489 z. -/
def route1096 : Chain :=
  ⟨⟨12380684050, 38654705664⟩, 32, [], 32⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12380684050 38654705664 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 168310 (mod 524288): B = 12409216786 (mod 38654705664), clock 32, endpoint 3358059221 + 10460353203 z. -/
def route1097 : Chain :=
  ⟨⟨12409216786, 38654705664⟩, 32, [], 32⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12409216786 38654705664 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 168595 (mod 524288): B = 12430229266 (mod 38654705664), clock 32, endpoint 373749491 + 1162261467 z. -/
def route1098 : Chain :=
  ⟨⟨12430229266, 38654705664⟩, 32, [], 32⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12430229266 38654705664 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 168609 (mod 524288): B = 12431261458 (mod 38654705664), clock 32, endpoint 124593509 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨12431261458, 38654705664⟩, 32, [], 32⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12431261458 38654705664 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 168830 (mod 524288): B = 12447555346 (mod 38654705664), clock 32, endpoint 374270447 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨12447555346, 38654705664⟩, 32, [], 32⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12447555346 38654705664 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 168868 (mod 524288): B = 12450357010 (mod 38654705664), clock 32, endpoint 374354687 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨12450357010, 38654705664⟩, 32, [], 32⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12450357010 38654705664 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 169014 (mod 524288): B = 12461121298 (mod 38654705664), clock 32, endpoint 374678345 + 1162261467 z. -/
def route1102 : Chain :=
  ⟨⟨12461121298, 38654705664⟩, 32, [], 32⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12461121298 38654705664 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 169144 (mod 524288): B = 12470705938 (mod 38654705664), clock 32, endpoint 374966534 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨12470705938, 38654705664⟩, 32, [], 32⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12470705938 38654705664 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 169152 (mod 524288): B = 12471295762 (mod 38654705664), clock 32, endpoint 1124952806 + 3486784401 z. -/
def route1104 : Chain :=
  ⟨⟨12471295762, 38654705664⟩, 32, [], 32⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12471295762 38654705664 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 169163 (mod 524288): B = 12472106770 (mod 38654705664), clock 32, endpoint 375008654 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨12472106770, 38654705664⟩, 32, [], 32⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12472106770 38654705664 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 169171 (mod 524288): B = 12472696594 (mod 38654705664), clock 32, endpoint 1125079166 + 3486784401 z. -/
def route1106 : Chain :=
  ⟨⟨12472696594, 38654705664⟩, 32, [], 32⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12472696594 38654705664 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 169854 (mod 524288): B = 12523052818 (mod 38654705664), clock 32, endpoint 1129621466 + 3486784401 z. -/
def route1107 : Chain :=
  ⟨⟨12523052818, 38654705664⟩, 32, [], 32⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12523052818 38654705664 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 170037 (mod 524288): B = 12536545042 (mod 38654705664), clock 32, endpoint 10177546583 + 31381059609 z. -/
def route1108 : Chain :=
  ⟨⟨12536545042, 38654705664⟩, 32, [], 32⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12536545042 38654705664 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 170270 (mod 524288): B = 12553723666 (mod 38654705664), clock 32, endpoint 3397164239 + 10460353203 z. -/
def route1109 : Chain :=
  ⟨⟨12553723666, 38654705664⟩, 32, [], 32⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12553723666 38654705664 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 170734 (mod 524288): B = 12587933458 (mod 38654705664), clock 32, endpoint 42054590 + 129140163 z. -/
def route1110 : Chain :=
  ⟨⟨12587933458, 38654705664⟩, 32, [], 32⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12587933458 38654705664 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 171144 (mod 524288): B = 12618161938 (mod 38654705664), clock 32, endpoint 379400213 + 1162261467 z. -/
def route1111 : Chain :=
  ⟨⟨12618161938, 38654705664⟩, 32, [], 32⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12618161938 38654705664 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 171571 (mod 524288): B = 12649643794 (mod 38654705664), clock 32, endpoint 14086919 + 43046721 z. -/
def route1112 : Chain :=
  ⟨⟨12649643794, 38654705664⟩, 32, [], 32⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12649643794 38654705664 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 171625 (mod 524288): B = 12653625106 (mod 38654705664), clock 32, endpoint 3424198574 + 10460353203 z. -/
def route1113 : Chain :=
  ⟨⟨12653625106, 38654705664⟩, 32, [], 32⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12653625106 38654705664 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 171644 (mod 524288): B = 12655025938 (mod 38654705664), clock 32, endpoint 126836210 + 387420489 z. -/
def route1114 : Chain :=
  ⟨⟨12655025938, 38654705664⟩, 32, [], 32⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12655025938 38654705664 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 171809 (mod 524288): B = 12667191058 (mod 38654705664), clock 32, endpoint 42319379 + 129140163 z. -/
def route1115 : Chain :=
  ⟨⟨12667191058, 38654705664⟩, 32, [], 32⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12667191058 38654705664 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 171980 (mod 524288): B = 12679798546 (mod 38654705664), clock 32, endpoint 42361499 + 129140163 z. -/
def route1116 : Chain :=
  ⟨⟨12679798546, 38654705664⟩, 32, [], 32⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12679798546 38654705664 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 172035 (mod 524288): B = 12683853586 (mod 38654705664), clock 32, endpoint 10297136117 + 31381059609 z. -/
def route1117 : Chain :=
  ⟨⟨12683853586, 38654705664⟩, 32, [], 32⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12683853586 38654705664 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 172122 (mod 524288): B = 12690267922 (mod 38654705664), clock 32, endpoint 381568277 + 1162261467 z. -/
def route1118 : Chain :=
  ⟨⟨12690267922, 38654705664⟩, 32, [], 32⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12690267922 38654705664 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 172141 (mod 524288): B = 12691668754 (mod 38654705664), clock 32, endpoint 381610397 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨12691668754, 38654705664⟩, 32, [], 32⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12691668754 38654705664 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 172234 (mod 524288): B = 12698525458 (mod 38654705664), clock 32, endpoint 127272188 + 387420489 z. -/
def route1120 : Chain :=
  ⟨⟨12698525458, 38654705664⟩, 32, [], 32⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12698525458 38654705664 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 172314 (mod 524288): B = 12704423698 (mod 38654705664), clock 32, endpoint 1145981729 + 3486784401 z. -/
def route1121 : Chain :=
  ⟨⟨12704423698, 38654705664⟩, 32, [], 32⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12704423698 38654705664 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 172462 (mod 524288): B = 12715335442 (mod 38654705664), clock 32, endpoint 127440668 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨12715335442, 38654705664⟩, 32, [], 32⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12715335442 38654705664 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 172480 (mod 524288): B = 12716662546 (mod 38654705664), clock 32, endpoint 1147085714 + 3486784401 z. -/
def route1123 : Chain :=
  ⟨⟨12716662546, 38654705664⟩, 32, [], 32⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12716662546 38654705664 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 172567 (mod 524288): B = 12723076882 (mod 38654705664), clock 32, endpoint 127518257 + 387420489 z. -/
def route1124 : Chain :=
  ⟨⟨12723076882, 38654705664⟩, 32, [], 32⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12723076882 38654705664 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 172658 (mod 524288): B = 12729786130 (mod 38654705664), clock 32, endpoint 382756502 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨12729786130, 38654705664⟩, 32, [], 32⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12729786130 38654705664 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 172666 (mod 524288): B = 12730375954 (mod 38654705664), clock 32, endpoint 1148322710 + 3486784401 z. -/
def route1126 : Chain :=
  ⟨⟨12730375954, 38654705664⟩, 32, [], 32⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12730375954 38654705664 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 172856 (mod 524288): B = 12744384274 (mod 38654705664), clock 32, endpoint 1149586307 + 3486784401 z. -/
def route1127 : Chain :=
  ⟨⟨12744384274, 38654705664⟩, 32, [], 32⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12744384274 38654705664 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 173110 (mod 524288): B = 12763111186 (mod 38654705664), clock 32, endpoint 1151275538 + 3486784401 z. -/
def route1128 : Chain :=
  ⟨⟨12763111186, 38654705664⟩, 32, [], 32⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12763111186 38654705664 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 173167 (mod 524288): B = 12767313682 (mod 38654705664), clock 32, endpoint 1151654618 + 3486784401 z. -/
def route1129 : Chain :=
  ⟨⟨12767313682, 38654705664⟩, 32, [], 32⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12767313682 38654705664 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 173248 (mod 524288): B = 12773285650 (mod 38654705664), clock 32, endpoint 3456579926 + 10460353203 z. -/
def route1130 : Chain :=
  ⟨⟨12773285650, 38654705664⟩, 32, [], 32⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12773285650 38654705664 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 173267 (mod 524288): B = 12774686482 (mod 38654705664), clock 32, endpoint 3456959006 + 10460353203 z. -/
def route1131 : Chain :=
  ⟨⟨12774686482, 38654705664⟩, 32, [], 32⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12774686482 38654705664 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 173552 (mod 524288): B = 12795698962 (mod 38654705664), clock 32, endpoint 384738356 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨12795698962, 38654705664⟩, 32, [], 32⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12795698962 38654705664 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 173585 (mod 524288): B = 12798131986 (mod 38654705664), clock 32, endpoint 128270504 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨12798131986, 38654705664⟩, 32, [], 32⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12798131986 38654705664 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 173642 (mod 524288): B = 12802334482 (mod 38654705664), clock 32, endpoint 128312624 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨12802334482, 38654705664⟩, 32, [], 32⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12802334482 38654705664 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 173814 (mod 524288): B = 12815015698 (mod 38654705664), clock 32, endpoint 1155957500 + 3486784401 z. -/
def route1135 : Chain :=
  ⟨⟨12815015698, 38654705664⟩, 32, [], 32⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12815015698 38654705664 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 173864 (mod 524288): B = 12818702098 (mod 38654705664), clock 32, endpoint 42825557 + 129140163 z. -/
def route1136 : Chain :=
  ⟨⟨12818702098, 38654705664⟩, 32, [], 32⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12818702098 38654705664 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 173904 (mod 524288): B = 12821651218 (mod 38654705664), clock 32, endpoint 1156556045 + 3486784401 z. -/
def route1137 : Chain :=
  ⟨⟨12821651218, 38654705664⟩, 32, [], 32⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12821651218 38654705664 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 174109 (mod 524288): B = 12836765458 (mod 38654705664), clock 32, endpoint 1157919401 + 3486784401 z. -/
def route1138 : Chain :=
  ⟨⟨12836765458, 38654705664⟩, 32, [], 32⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12836765458 38654705664 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 174161 (mod 524288): B = 12840599314 (mod 38654705664), clock 32, endpoint 386088410 + 1162261467 z. -/
def route1139 : Chain :=
  ⟨⟨12840599314, 38654705664⟩, 32, [], 32⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12840599314 38654705664 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 174171 (mod 524288): B = 12841336594 (mod 38654705664), clock 32, endpoint 31274956757 + 94143178827 z. -/
def route1140 : Chain :=
  ⟨⟨12841336594, 38654705664⟩, 32, [], 32⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12841336594 38654705664 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 174441 (mod 524288): B = 12861243154 (mod 38654705664), clock 32, endpoint 1160127371 + 3486784401 z. -/
def route1141 : Chain :=
  ⟨⟨12861243154, 38654705664⟩, 32, [], 32⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12861243154 38654705664 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 174546 (mod 524288): B = 12868984594 (mod 38654705664), clock 32, endpoint 128980631 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨12868984594, 38654705664⟩, 32, [], 32⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12868984594 38654705664 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 174612 (mod 524288): B = 12873850642 (mod 38654705664), clock 32, endpoint 129029402 + 387420489 z. -/
def route1143 : Chain :=
  ⟨⟨12873850642, 38654705664⟩, 32, [], 32⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12873850642 38654705664 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 174641 (mod 524288): B = 12875988754 (mod 38654705664), clock 32, endpoint 129050831 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨12875988754, 38654705664⟩, 32, [], 32⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12875988754 38654705664 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 174645 (mod 524288): B = 12876283666 (mod 38654705664), clock 32, endpoint 1161484076 + 3486784401 z. -/
def route1145 : Chain :=
  ⟨⟨12876283666, 38654705664⟩, 32, [], 32⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12876283666 38654705664 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 174760 (mod 524288): B = 12884762386 (mod 38654705664), clock 32, endpoint 387416297 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨12884762386, 38654705664⟩, 32, [], 32⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12884762386 38654705664 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 174817 (mod 524288): B = 12888964882 (mod 38654705664), clock 32, endpoint 387542657 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨12888964882, 38654705664⟩, 32, [], 32⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12888964882 38654705664 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 174863 (mod 524288): B = 12892356370 (mod 38654705664), clock 32, endpoint 43071626 + 129140163 z. -/
def route1148 : Chain :=
  ⟨⟨12892356370, 38654705664⟩, 32, [], 32⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12892356370 38654705664 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 174889 (mod 524288): B = 12894273298 (mod 38654705664), clock 32, endpoint 1163106803 + 3486784401 z. -/
def route1149 : Chain :=
  ⟨⟨12894273298, 38654705664⟩, 32, [], 32⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12894273298 38654705664 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 175127 (mod 524288): B = 12911820562 (mod 38654705664), clock 32, endpoint 1164689624 + 3486784401 z. -/
def route1150 : Chain :=
  ⟨⟨12911820562, 38654705664⟩, 32, [], 32⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12911820562 38654705664 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 175170 (mod 524288): B = 12914990866 (mod 38654705664), clock 32, endpoint 31454341058 + 94143178827 z. -/
def route1151 : Chain :=
  ⟨⟨12914990866, 38654705664⟩, 32, [], 32⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12914990866 38654705664 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 175488 (mod 524288): B = 12938436370 (mod 38654705664), clock 32, endpoint 129676718 + 387420489 z. -/
def route1152 : Chain :=
  ⟨⟨12938436370, 38654705664⟩, 32, [], 32⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12938436370 38654705664 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 175497 (mod 524288): B = 12939099922 (mod 38654705664), clock 32, endpoint 129683369 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨12939099922, 38654705664⟩, 32, [], 32⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12939099922 38654705664 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 175710 (mod 524288): B = 12954803986 (mod 38654705664), clock 32, endpoint 43280255 + 129140163 z. -/
def route1154 : Chain :=
  ⟨⟨12954803986, 38654705664⟩, 32, [], 32⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12954803986 38654705664 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 175717 (mod 524288): B = 12955320082 (mod 38654705664), clock 32, endpoint 10517520836 + 31381059609 z. -/
def route1155 : Chain :=
  ⟨⟨12955320082, 38654705664⟩, 32, [], 32⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12955320082 38654705664 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 175893 (mod 524288): B = 12968296210 (mod 38654705664), clock 32, endpoint 3509351750 + 10460353203 z. -/
def route1156 : Chain :=
  ⟨⟨12968296210, 38654705664⟩, 32, [], 32⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12968296210 38654705664 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 176137 (mod 524288): B = 12986285842 (mod 38654705664), clock 32, endpoint 390468881 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨12986285842, 38654705664⟩, 32, [], 32⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12986285842 38654705664 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 176211 (mod 524288): B = 12991741714 (mod 38654705664), clock 32, endpoint 130210976 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨12991741714, 38654705664⟩, 32, [], 32⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12991741714 38654705664 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 176525 (mod 524288): B = 13014892306 (mod 38654705664), clock 32, endpoint 130443005 + 387420489 z. -/
def route1159 : Chain :=
  ⟨⟨13014892306, 38654705664⟩, 32, [], 32⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13014892306 38654705664 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 176527 (mod 524288): B = 13015039762 (mod 38654705664), clock 32, endpoint 43481495 + 129140163 z. -/
def route1160 : Chain :=
  ⟨⟨13015039762, 38654705664⟩, 32, [], 32⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13015039762 38654705664 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 176572 (mod 524288): B = 13018357522 (mod 38654705664), clock 32, endpoint 130477736 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨13018357522, 38654705664⟩, 32, [], 32⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13018357522 38654705664 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 177082 (mod 524288): B = 13055958802 (mod 38654705664), clock 32, endpoint 392563793 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨13055958802, 38654705664⟩, 32, [], 32⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13055958802 38654705664 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 177178 (mod 524288): B = 13063036690 (mod 38654705664), clock 32, endpoint 1178329826 + 3486784401 z. -/
def route1163 : Chain :=
  ⟨⟨13063036690, 38654705664⟩, 32, [], 32⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13063036690 38654705664 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 177543 (mod 524288): B = 13089947410 (mod 38654705664), clock 32, endpoint 131195252 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨13089947410, 38654705664⟩, 32, [], 32⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13089947410 38654705664 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 177624 (mod 524288): B = 13095919378 (mod 38654705664), clock 32, endpoint 393765320 + 1162261467 z. -/
def route1165 : Chain :=
  ⟨⟨13095919378, 38654705664⟩, 32, [], 32⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13095919378 38654705664 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 177723 (mod 524288): B = 13103218450 (mod 38654705664), clock 32, endpoint 3545863067 + 10460353203 z. -/
def route1166 : Chain :=
  ⟨⟨13103218450, 38654705664⟩, 32, [], 32⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13103218450 38654705664 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 178081 (mod 524288): B = 13129613074 (mod 38654705664), clock 32, endpoint 394778414 + 1162261467 z. -/
def route1167 : Chain :=
  ⟨⟨13129613074, 38654705664⟩, 32, [], 32⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13129613074 38654705664 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 178095 (mod 524288): B = 13130645266 (mod 38654705664), clock 32, endpoint 1184428352 + 3486784401 z. -/
def route1168 : Chain :=
  ⟨⟨13130645266, 38654705664⟩, 32, [], 32⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13130645266 38654705664 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 178119 (mod 524288): B = 13132414738 (mod 38654705664), clock 32, endpoint 394862654 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨13132414738, 38654705664⟩, 32, [], 32⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13132414738 38654705664 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 178171 (mod 524288): B = 13136248594 (mod 38654705664), clock 32, endpoint 131659310 + 387420489 z. -/
def route1170 : Chain :=
  ⟨⟨13136248594, 38654705664⟩, 32, [], 32⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13136248594 38654705664 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 178376 (mod 524288): B = 13151362834 (mod 38654705664), clock 32, endpoint 3558891431 + 10460353203 z. -/
def route1171 : Chain :=
  ⟨⟨13151362834, 38654705664⟩, 32, [], 32⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13151362834 38654705664 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 178399 (mod 524288): B = 13153058578 (mod 38654705664), clock 32, endpoint 131827790 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨13153058578, 38654705664⟩, 32, [], 32⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13153058578 38654705664 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 178604 (mod 524288): B = 13168172818 (mod 38654705664), clock 32, endpoint 395937821 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨13168172818, 38654705664⟩, 32, [], 32⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13168172818 38654705664 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 178801 (mod 524288): B = 13182697234 (mod 38654705664), clock 32, endpoint 396374537 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨13182697234, 38654705664⟩, 32, [], 32⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13182697234 38654705664 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 178871 (mod 524288): B = 13187858194 (mod 38654705664), clock 32, endpoint 3568767437 + 10460353203 z. -/
def route1175 : Chain :=
  ⟨⟨13187858194, 38654705664⟩, 32, [], 32⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13187858194 38654705664 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 178942 (mod 524288): B = 13193092882 (mod 38654705664), clock 32, endpoint 1190061335 + 3486784401 z. -/
def route1176 : Chain :=
  ⟨⟨13193092882, 38654705664⟩, 32, [], 32⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13193092882 38654705664 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 179066 (mod 524288): B = 13202235154 (mod 38654705664), clock 32, endpoint 1190885996 + 3486784401 z. -/
def route1177 : Chain :=
  ⟨⟨13202235154, 38654705664⟩, 32, [], 32⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13202235154 38654705664 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 179085 (mod 524288): B = 13203635986 (mod 38654705664), clock 32, endpoint 1191012356 + 3486784401 z. -/
def route1178 : Chain :=
  ⟨⟨13203635986, 38654705664⟩, 32, [], 32⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13203635986 38654705664 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 179104 (mod 524288): B = 13205036818 (mod 38654705664), clock 32, endpoint 1191138716 + 3486784401 z. -/
def route1179 : Chain :=
  ⟨⟨13205036818, 38654705664⟩, 32, [], 32⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13205036818 38654705664 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 179189 (mod 524288): B = 13211303698 (mod 38654705664), clock 32, endpoint 132411557 + 387420489 z. -/
def route1180 : Chain :=
  ⟨⟨13211303698, 38654705664⟩, 32, [], 32⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13211303698 38654705664 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 179203 (mod 524288): B = 13212335890 (mod 38654705664), clock 32, endpoint 3575391347 + 10460353203 z. -/
def route1181 : Chain :=
  ⟨⟨13212335890, 38654705664⟩, 32, [], 32⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13212335890 38654705664 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 179398 (mod 524288): B = 13226712850 (mod 38654705664), clock 32, endpoint 132565997 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨13226712850, 38654705664⟩, 32, [], 32⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13226712850 38654705664 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 179413 (mod 524288): B = 13227818770 (mod 38654705664), clock 32, endpoint 397731242 + 1162261467 z. -/
def route1183 : Chain :=
  ⟨⟨13227818770, 38654705664⟩, 32, [], 32⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13227818770 38654705664 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 179487 (mod 524288): B = 13233274642 (mod 38654705664), clock 32, endpoint 14736863 + 43046721 z. -/
def route1184 : Chain :=
  ⟨⟨13233274642, 38654705664⟩, 32, [], 32⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13233274642 38654705664 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 179675 (mod 524288): B = 13247135506 (mod 38654705664), clock 32, endpoint 10754425424 + 31381059609 z. -/
def route1185 : Chain :=
  ⟨⟨13247135506, 38654705664⟩, 32, [], 32⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13247135506 38654705664 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 180079 (mod 524288): B = 13276921618 (mod 38654705664), clock 32, endpoint 399207656 + 1162261467 z. -/
def route1186 : Chain :=
  ⟨⟨13276921618, 38654705664⟩, 32, [], 32⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13276921618 38654705664 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 180114 (mod 524288): B = 13279502098 (mod 38654705664), clock 32, endpoint 399285245 + 1162261467 z. -/
def route1187 : Chain :=
  ⟨⟨13279502098, 38654705664⟩, 32, [], 32⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13279502098 38654705664 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 180738 (mod 524288): B = 13325508370 (mod 38654705664), clock 32, endpoint 3606016961 + 10460353203 z. -/
def route1188 : Chain :=
  ⟨⟨13325508370, 38654705664⟩, 32, [], 32⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13325508370 38654705664 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 180826 (mod 524288): B = 13331996434 (mod 38654705664), clock 32, endpoint 1202590901 + 3486784401 z. -/
def route1189 : Chain :=
  ⟨⟨13331996434, 38654705664⟩, 32, [], 32⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13331996434 38654705664 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 181059 (mod 524288): B = 13349175058 (mod 38654705664), clock 32, endpoint 401380157 + 1162261467 z. -/
def route1190 : Chain :=
  ⟨⟨13349175058, 38654705664⟩, 32, [], 32⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13349175058 38654705664 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 181501 (mod 524288): B = 13381762834 (mod 38654705664), clock 32, endpoint 134120000 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨13381762834, 38654705664⟩, 32, [], 32⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13381762834 38654705664 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 181581 (mod 524288): B = 13387661074 (mod 38654705664), clock 32, endpoint 1207612037 + 3486784401 z. -/
def route1192 : Chain :=
  ⟨⟨13387661074, 38654705664⟩, 32, [], 32⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13387661074 38654705664 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 182074 (mod 524288): B = 13424008978 (mod 38654705664), clock 32, endpoint 403630247 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨13424008978, 38654705664⟩, 32, [], 32⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13424008978 38654705664 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 182077 (mod 524288): B = 13424230162 (mod 38654705664), clock 32, endpoint 403636898 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨13424230162, 38654705664⟩, 32, [], 32⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13424230162 38654705664 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 182107 (mod 524288): B = 13426442002 (mod 38654705664), clock 32, endpoint 3633330620 + 10460353203 z. -/
def route1195 : Chain :=
  ⟨⟨13426442002, 38654705664⟩, 32, [], 32⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13426442002 38654705664 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 182334 (mod 524288): B = 13443178258 (mod 38654705664), clock 32, endpoint 3637859627 + 10460353203 z. -/
def route1196 : Chain :=
  ⟨⟨13443178258, 38654705664⟩, 32, [], 32⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13443178258 38654705664 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 182471 (mod 524288): B = 13453278994 (mod 38654705664), clock 32, endpoint 134836778 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨13453278994, 38654705664⟩, 32, [], 32⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13453278994 38654705664 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 182519 (mod 524288): B = 13456817938 (mod 38654705664), clock 32, endpoint 134872247 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨13456817938, 38654705664⟩, 32, [], 32⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13456817938 38654705664 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 182543 (mod 524288): B = 13458587410 (mod 38654705664), clock 32, endpoint 404669945 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨13458587410, 38654705664⟩, 32, [], 32⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13458587410 38654705664 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 182576 (mod 524288): B = 13461020434 (mod 38654705664), clock 32, endpoint 134914367 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨13461020434, 38654705664⟩, 32, [], 32⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13461020434 38654705664 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 182672 (mod 524288): B = 13468098322 (mod 38654705664), clock 32, endpoint 10933809725 + 31381059609 z. -/
def route1201 : Chain :=
  ⟨⟨13468098322, 38654705664⟩, 32, [], 32⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13468098322 38654705664 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 182829 (mod 524288): B = 13479673618 (mod 38654705664), clock 32, endpoint 3647735633 + 10460353203 z. -/
def route1202 : Chain :=
  ⟨⟨13479673618, 38654705664⟩, 32, [], 32⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13479673618 38654705664 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 183147 (mod 524288): B = 13503119122 (mod 38654705664), clock 32, endpoint 135336305 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨13503119122, 38654705664⟩, 32, [], 32⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13503119122 38654705664 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 183480 (mod 524288): B = 13527670546 (mod 38654705664), clock 32, endpoint 135582374 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨13527670546, 38654705664⟩, 32, [], 32⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13527670546 38654705664 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 184037 (mod 524288): B = 13568737042 (mod 38654705664), clock 32, endpoint 407981900 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨13568737042, 38654705664⟩, 32, [], 32⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13568737042 38654705664 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 184056 (mod 524288): B = 13570137874 (mod 38654705664), clock 32, endpoint 408024020 + 1162261467 z. -/
def route1206 : Chain :=
  ⟨⟨13570137874, 38654705664⟩, 32, [], 32⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13570137874 38654705664 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 184113 (mod 524288): B = 13574340370 (mod 38654705664), clock 32, endpoint 408150380 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨13574340370, 38654705664⟩, 32, [], 32⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13574340370 38654705664 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 184498 (mod 524288): B = 13602725650 (mod 38654705664), clock 32, endpoint 136334621 + 387420489 z. -/
def route1208 : Chain :=
  ⟨⟨13602725650, 38654705664⟩, 32, [], 32⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13602725650 38654705664 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 184522 (mod 524288): B = 13604495122 (mod 38654705664), clock 32, endpoint 409057067 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨13604495122, 38654705664⟩, 32, [], 32⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13604495122 38654705664 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 184597 (mod 524288): B = 13610024722 (mod 38654705664), clock 32, endpoint 1227669986 + 3486784401 z. -/
def route1210 : Chain :=
  ⟨⟨13610024722, 38654705664⟩, 32, [], 32⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13610024722 38654705664 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 184841 (mod 524288): B = 13628014354 (mod 38654705664), clock 32, endpoint 1229292713 + 3486784401 z. -/
def route1211 : Chain :=
  ⟨⟨13628014354, 38654705664⟩, 32, [], 32⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13628014354 38654705664 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 185079 (mod 524288): B = 13645561618 (mod 38654705664), clock 32, endpoint 1230875534 + 3486784401 z. -/
def route1212 : Chain :=
  ⟨⟨13645561618, 38654705664⟩, 32, [], 32⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13645561618 38654705664 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 185355 (mod 524288): B = 13665910546 (mod 38654705664), clock 32, endpoint 1232711075 + 3486784401 z. -/
def route1213 : Chain :=
  ⟨⟨13665910546, 38654705664⟩, 32, [], 32⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13665910546 38654705664 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 185392 (mod 524288): B = 13668638482 (mod 38654705664), clock 32, endpoint 136995239 + 387420489 z. -/
def route1214 : Chain :=
  ⟨⟨13668638482, 38654705664⟩, 32, [], 32⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13668638482 38654705664 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 185518 (mod 524288): B = 13677928210 (mod 38654705664), clock 32, endpoint 45696116 + 129140163 z. -/
def route1215 : Chain :=
  ⟨⟨13677928210, 38654705664⟩, 32, [], 32⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13677928210 38654705664 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 185776 (mod 524288): B = 13696950034 (mod 38654705664), clock 32, endpoint 45759665 + 129140163 z. -/
def route1216 : Chain :=
  ⟨⟨13696950034, 38654705664⟩, 32, [], 32⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13696950034 38654705664 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 186016 (mod 524288): B = 13714644754 (mod 38654705664), clock 32, endpoint 412369022 + 1162261467 z. -/
def route1217 : Chain :=
  ⟨⟨13714644754, 38654705664⟩, 32, [], 32⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13714644754 38654705664 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 186073 (mod 524288): B = 13718847250 (mod 38654705664), clock 32, endpoint 412495382 + 1162261467 z. -/
def route1218 : Chain :=
  ⟨⟨13718847250, 38654705664⟩, 32, [], 32⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13718847250 38654705664 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 186429 (mod 524288): B = 13745094418 (mod 38654705664), clock 32, endpoint 137761526 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨13745094418, 38654705664⟩, 32, [], 32⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13745094418 38654705664 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 186458 (mod 524288): B = 13747232530 (mod 38654705664), clock 32, endpoint 137782955 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨13747232530, 38654705664⟩, 32, [], 32⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13747232530 38654705664 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 186463 (mod 524288): B = 13747601170 (mod 38654705664), clock 32, endpoint 3720239543 + 10460353203 z. -/
def route1221 : Chain :=
  ⟨⟨13747601170, 38654705664⟩, 32, [], 32⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13747601170 38654705664 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 186737 (mod 524288): B = 13767802642 (mod 38654705664), clock 32, endpoint 45996374 + 129140163 z. -/
def route1222 : Chain :=
  ⟨⟨13767802642, 38654705664⟩, 32, [], 32⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13767802642 38654705664 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 187034 (mod 524288): B = 13789699858 (mod 38654705664), clock 32, endpoint 414625763 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨13789699858, 38654705664⟩, 32, [], 32⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13789699858 38654705664 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 187162 (mod 524288): B = 13799137042 (mod 38654705664), clock 32, endpoint 138303173 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨13799137042, 38654705664⟩, 32, [], 32⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13799137042 38654705664 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 187196 (mod 524288): B = 13801643794 (mod 38654705664), clock 32, endpoint 33613776110 + 94143178827 z. -/
def route1225 : Chain :=
  ⟨⟨13801643794, 38654705664⟩, 32, [], 32⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13801643794 38654705664 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 187219 (mod 524288): B = 13803339538 (mod 38654705664), clock 32, endpoint 138345293 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨13803339538, 38654705664⟩, 32, [], 32⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13803339538 38654705664 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 187390 (mod 524288): B = 13815947026 (mod 38654705664), clock 32, endpoint 138471653 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨13815947026, 38654705664⟩, 32, [], 32⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13815947026 38654705664 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 187575 (mod 524288): B = 13829586706 (mod 38654705664), clock 32, endpoint 1247475215 + 3486784401 z. -/
def route1228 : Chain :=
  ⟨⟨13829586706, 38654705664⟩, 32, [], 32⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13829586706 38654705664 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 187586 (mod 524288): B = 13830397714 (mod 38654705664), clock 32, endpoint 415849457 + 1162261467 z. -/
def route1229 : Chain :=
  ⟨⟨13830397714, 38654705664⟩, 32, [], 32⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13830397714 38654705664 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 187746 (mod 524288): B = 13842194194 (mod 38654705664), clock 32, endpoint 1248612452 + 3486784401 z. -/
def route1230 : Chain :=
  ⟨⟨13842194194, 38654705664⟩, 32, [], 32⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13842194194 38654705664 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 187762 (mod 524288): B = 13843373842 (mod 38654705664), clock 32, endpoint 1248718862 + 3486784401 z. -/
def route1231 : Chain :=
  ⟨⟨13843373842, 38654705664⟩, 32, [], 32⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13843373842 38654705664 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 187907 (mod 524288): B = 13854064402 (mod 38654705664), clock 32, endpoint 1249683185 + 3486784401 z. -/
def route1232 : Chain :=
  ⟨⟨13854064402, 38654705664⟩, 32, [], 32⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13854064402 38654705664 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 188423 (mod 524288): B = 13892108050 (mod 38654705664), clock 32, endpoint 417704951 + 1162261467 z. -/
def route1233 : Chain :=
  ⟨⟨13892108050, 38654705664⟩, 32, [], 32⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13892108050 38654705664 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 188446 (mod 524288): B = 13893803794 (mod 38654705664), clock 32, endpoint 139251980 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨13893803794, 38654705664⟩, 32, [], 32⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13893803794 38654705664 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 188499 (mod 524288): B = 13897711378 (mod 38654705664), clock 32, endpoint 417873431 + 1162261467 z. -/
def route1235 : Chain :=
  ⟨⟨13897711378, 38654705664⟩, 32, [], 32⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13897711378 38654705664 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 188513 (mod 524288): B = 13898743570 (mod 38654705664), clock 32, endpoint 139301489 + 387420489 z. -/
def route1236 : Chain :=
  ⟨⟨13898743570, 38654705664⟩, 32, [], 32⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13898743570 38654705664 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 188551 (mod 524288): B = 13901545234 (mod 38654705664), clock 32, endpoint 139329569 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨13901545234, 38654705664⟩, 32, [], 32⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13901545234 38654705664 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 188670 (mod 524288): B = 13910318866 (mod 38654705664), clock 32, endpoint 418252511 + 1162261467 z. -/
def route1238 : Chain :=
  ⟨⟨13910318866, 38654705664⟩, 32, [], 32⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13910318866 38654705664 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 188918 (mod 524288): B = 13928603410 (mod 38654705664), clock 32, endpoint 418802285 + 1162261467 z. -/
def route1239 : Chain :=
  ⟨⟨13928603410, 38654705664⟩, 32, [], 32⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13928603410 38654705664 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 188959 (mod 524288): B = 13931626258 (mod 38654705664), clock 32, endpoint 139631060 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨13931626258, 38654705664⟩, 32, [], 32⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13931626258 38654705664 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 189105 (mod 524288): B = 13942390546 (mod 38654705664), clock 32, endpoint 419216834 + 1162261467 z. -/
def route1241 : Chain :=
  ⟨⟨13942390546, 38654705664⟩, 32, [], 32⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13942390546 38654705664 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 189141 (mod 524288): B = 13945044754 (mod 38654705664), clock 32, endpoint 139765547 + 387420489 z. -/
def route1242 : Chain :=
  ⟨⟨13945044754, 38654705664⟩, 32, [], 32⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13945044754 38654705664 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 189229 (mod 524288): B = 13951532818 (mod 38654705664), clock 32, endpoint 3775425491 + 10460353203 z. -/
def route1243 : Chain :=
  ⟨⟨13951532818, 38654705664⟩, 32, [], 32⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13951532818 38654705664 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 189232 (mod 524288): B = 13951754002 (mod 38654705664), clock 32, endpoint 3775485350 + 10460353203 z. -/
def route1244 : Chain :=
  ⟨⟨13951754002, 38654705664⟩, 32, [], 32⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13951754002 38654705664 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 189239 (mod 524288): B = 13952270098 (mod 38654705664), clock 32, endpoint 1258541669 + 3486784401 z. -/
def route1245 : Chain :=
  ⟨⟨13952270098, 38654705664⟩, 32, [], 32⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13952270098 38654705664 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 189540 (mod 524288): B = 13974462226 (mod 38654705664), clock 32, endpoint 140060387 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨13974462226, 38654705664⟩, 32, [], 32⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13974462226 38654705664 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 189573 (mod 524288): B = 13976895250 (mod 38654705664), clock 32, endpoint 1260762941 + 3486784401 z. -/
def route1247 : Chain :=
  ⟨⟨13976895250, 38654705664⟩, 32, [], 32⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13976895250 38654705664 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 189791 (mod 524288): B = 13992967954 (mod 38654705664), clock 32, endpoint 46748621 + 129140163 z. -/
def route1248 : Chain :=
  ⟨⟨13992967954, 38654705664⟩, 32, [], 32⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13992967954 38654705664 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 189912 (mod 524288): B = 14001889042 (mod 38654705664), clock 32, endpoint 1263017468 + 3486784401 z. -/
def route1249 : Chain :=
  ⟨⟨14001889042, 38654705664⟩, 32, [], 32⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14001889042 38654705664 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 190006 (mod 524288): B = 14008819474 (mod 38654705664), clock 32, endpoint 3790927838 + 10460353203 z. -/
def route1250 : Chain :=
  ⟨⟨14008819474, 38654705664⟩, 32, [], 32⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14008819474 38654705664 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 190216 (mod 524288): B = 14024302354 (mod 38654705664), clock 32, endpoint 140559914 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨14024302354, 38654705664⟩, 32, [], 32⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14024302354 38654705664 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 190326 (mod 524288): B = 14032412434 (mod 38654705664), clock 32, endpoint 421923593 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨14032412434, 38654705664⟩, 32, [], 32⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14032412434 38654705664 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 190331 (mod 524288): B = 14032781074 (mod 38654705664), clock 32, endpoint 1265804030 + 3486784401 z. -/
def route1253 : Chain :=
  ⟨⟨14032781074, 38654705664⟩, 32, [], 32⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14032781074 38654705664 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 190425 (mod 524288): B = 14039711506 (mod 38654705664), clock 32, endpoint 140714354 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨14039711506, 38654705664⟩, 32, [], 32⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14039711506 38654705664 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 190444 (mod 524288): B = 14041112338 (mod 38654705664), clock 32, endpoint 140728394 + 387420489 z. -/
def route1255 : Chain :=
  ⟨⟨14041112338, 38654705664⟩, 32, [], 32⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14041112338 38654705664 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 190473 (mod 524288): B = 14043250450 (mod 38654705664), clock 32, endpoint 140749823 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨14043250450, 38654705664⟩, 32, [], 32⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14043250450 38654705664 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 190657 (mod 524288): B = 14056816402 (mod 38654705664), clock 32, endpoint 46961930 + 129140163 z. -/
def route1257 : Chain :=
  ⟨⟨14056816402, 38654705664⟩, 32, [], 32⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14056816402 38654705664 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 190690 (mod 524288): B = 14059249426 (mod 38654705664), clock 32, endpoint 3804574691 + 10460353203 z. -/
def route1258 : Chain :=
  ⟨⟨14059249426, 38654705664⟩, 32, [], 32⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14059249426 38654705664 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 190774 (mod 524288): B = 14065442578 (mod 38654705664), clock 32, endpoint 1268750207 + 3486784401 z. -/
def route1259 : Chain :=
  ⟨⟨14065442578, 38654705664⟩, 32, [], 32⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14065442578 38654705664 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 191363 (mod 524288): B = 14108868370 (mod 38654705664), clock 32, endpoint 424222454 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨14108868370, 38654705664⟩, 32, [], 32⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14108868370 38654705664 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 191453 (mod 524288): B = 14115503890 (mod 38654705664), clock 32, endpoint 141473990 + 387420489 z. -/
def route1261 : Chain :=
  ⟨⟨14115503890, 38654705664⟩, 32, [], 32⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14115503890 38654705664 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 191477 (mod 524288): B = 14117273362 (mod 38654705664), clock 32, endpoint 424475174 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨14117273362, 38654705664⟩, 32, [], 32⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14117273362 38654705664 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 191519 (mod 524288): B = 14120369938 (mod 38654705664), clock 32, endpoint 141522761 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨14120369938, 38654705664⟩, 32, [], 32⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14120369938 38654705664 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 191533 (mod 524288): B = 14121402130 (mod 38654705664), clock 32, endpoint 1273797947 + 3486784401 z. -/
def route1264 : Chain :=
  ⟨⟨14121402130, 38654705664⟩, 32, [], 32⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14121402130 38654705664 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 191570 (mod 524288): B = 14124130066 (mod 38654705664), clock 32, endpoint 1274044016 + 3486784401 z. -/
def route1265 : Chain :=
  ⟨⟨14124130066, 38654705664⟩, 32, [], 32⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14124130066 38654705664 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 191682 (mod 524288): B = 14132387602 (mod 38654705664), clock 32, endpoint 1274788874 + 3486784401 z. -/
def route1266 : Chain :=
  ⟨⟨14132387602, 38654705664⟩, 32, [], 32⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14132387602 38654705664 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 191713 (mod 524288): B = 14134673170 (mod 38654705664), clock 32, endpoint 47222039 + 129140163 z. -/
def route1267 : Chain :=
  ⟨⟨14134673170, 38654705664⟩, 32, [], 32⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14134673170 38654705664 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 191874 (mod 524288): B = 14146543378 (mod 38654705664), clock 32, endpoint 3828197315 + 10460353203 z. -/
def route1268 : Chain :=
  ⟨⟨14146543378, 38654705664⟩, 32, [], 32⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14146543378 38654705664 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 191953 (mod 524288): B = 14152367890 (mod 38654705664), clock 32, endpoint 425530388 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨14152367890, 38654705664⟩, 32, [], 32⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14152367890 38654705664 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 192010 (mod 524288): B = 14156570386 (mod 38654705664), clock 32, endpoint 425656748 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨14156570386, 38654705664⟩, 32, [], 32⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14156570386 38654705664 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 192026 (mod 524288): B = 14157750034 (mod 38654705664), clock 32, endpoint 425692217 + 1162261467 z. -/
def route1271 : Chain :=
  ⟨⟨14157750034, 38654705664⟩, 32, [], 32⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14157750034 38654705664 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 192059 (mod 524288): B = 14160183058 (mod 38654705664), clock 32, endpoint 3831888350 + 10460353203 z. -/
def route1272 : Chain :=
  ⟨⟨14160183058, 38654705664⟩, 32, [], 32⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14160183058 38654705664 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 192252 (mod 524288): B = 14174412562 (mod 38654705664), clock 32, endpoint 142064408 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨14174412562, 38654705664⟩, 32, [], 32⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14174412562 38654705664 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 192381 (mod 524288): B = 14183923474 (mod 38654705664), clock 32, endpoint 426479195 + 1162261467 z. -/
def route1274 : Chain :=
  ⟨⟨14183923474, 38654705664⟩, 32, [], 32⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14183923474 38654705664 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 192509 (mod 524288): B = 14193360658 (mod 38654705664), clock 32, endpoint 142254317 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨14193360658, 38654705664⟩, 32, [], 32⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14193360658 38654705664 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 192562 (mod 524288): B = 14197268242 (mod 38654705664), clock 32, endpoint 426880442 + 1162261467 z. -/
def route1276 : Chain :=
  ⟨⟨14197268242, 38654705664⟩, 32, [], 32⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14197268242 38654705664 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 192624 (mod 524288): B = 14201839378 (mod 38654705664), clock 32, endpoint 11529482915 + 31381059609 z. -/
def route1277 : Chain :=
  ⟨⟨14201839378, 38654705664⟩, 32, [], 32⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14201839378 38654705664 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 193014 (mod 524288): B = 14230593298 (mod 38654705664), clock 32, endpoint 1283647358 + 3486784401 z. -/
def route1278 : Chain :=
  ⟨⟨14230593298, 38654705664⟩, 32, [], 32⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14230593298 38654705664 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 193047 (mod 524288): B = 14233026322 (mod 38654705664), clock 32, endpoint 427955609 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨14233026322, 38654705664⟩, 32, [], 32⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14233026322 38654705664 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 193711 (mod 524288): B = 14281981714 (mod 38654705664), clock 32, endpoint 47714177 + 129140163 z. -/
def route1280 : Chain :=
  ⟨⟨14281981714, 38654705664⟩, 32, [], 32⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14281981714 38654705664 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 193775 (mod 524288): B = 14286700306 (mod 38654705664), clock 32, endpoint 1288708400 + 3486784401 z. -/
def route1281 : Chain :=
  ⟨⟨14286700306, 38654705664⟩, 32, [], 32⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14286700306 38654705664 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 193825 (mod 524288): B = 14290386706 (mod 38654705664), clock 32, endpoint 47742257 + 129140163 z. -/
def route1282 : Chain :=
  ⟨⟨14290386706, 38654705664⟩, 32, [], 32⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14290386706 38654705664 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 193988 (mod 524288): B = 14302404370 (mod 38654705664), clock 32, endpoint 430041656 + 1162261467 z. -/
def route1283 : Chain :=
  ⟨⟨14302404370, 38654705664⟩, 32, [], 32⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14302404370 38654705664 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 193989 (mod 524288): B = 14302478098 (mod 38654705664), clock 32, endpoint 430043870 + 1162261467 z. -/
def route1284 : Chain :=
  ⟨⟨14302478098, 38654705664⟩, 32, [], 32⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14302478098 38654705664 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 194013 (mod 524288): B = 14304247570 (mod 38654705664), clock 32, endpoint 1290291221 + 3486784401 z. -/
def route1285 : Chain :=
  ⟨⟨14304247570, 38654705664⟩, 32, [], 32⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14304247570 38654705664 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 194178 (mod 524288): B = 14316412690 (mod 38654705664), clock 32, endpoint 1291388555 + 3486784401 z. -/
def route1286 : Chain :=
  ⟨⟨14316412690, 38654705664⟩, 32, [], 32⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14316412690 38654705664 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 194488 (mod 524288): B = 14339268370 (mod 38654705664), clock 32, endpoint 143716691 + 387420489 z. -/
def route1287 : Chain :=
  ⟨⟨14339268370, 38654705664⟩, 32, [], 32⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14339268370 38654705664 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 194771 (mod 524288): B = 14360133394 (mod 38654705664), clock 32, endpoint 1295332310 + 3486784401 z. -/
def route1288 : Chain :=
  ⟨⟨14360133394, 38654705664⟩, 32, [], 32⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14360133394 38654705664 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 195026 (mod 524288): B = 14378934034 (mod 38654705664), clock 32, endpoint 432342731 + 1162261467 z. -/
def route1289 : Chain :=
  ⟨⟨14378934034, 38654705664⟩, 32, [], 32⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14378934034 38654705664 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 195506 (mod 524288): B = 14414323474 (mod 38654705664), clock 32, endpoint 144468938 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨14414323474, 38654705664⟩, 32, [], 32⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14414323474 38654705664 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 195510 (mod 524288): B = 14414618386 (mod 38654705664), clock 32, endpoint 1300247039 + 3486784401 z. -/
def route1291 : Chain :=
  ⟨⟨14414618386, 38654705664⟩, 32, [], 32⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14414618386 38654705664 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 195973 (mod 524288): B = 14448754450 (mod 38654705664), clock 32, endpoint 1303326227 + 3486784401 z. -/
def route1292 : Chain :=
  ⟨⟨14448754450, 38654705664⟩, 32, [], 32⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14448754450 38654705664 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 196049 (mod 524288): B = 14454357778 (mod 38654705664), clock 32, endpoint 1303831667 + 3486784401 z. -/
def route1293 : Chain :=
  ⟨⟨14454357778, 38654705664⟩, 32, [], 32⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14454357778 38654705664 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 196355 (mod 524288): B = 14476918546 (mod 38654705664), clock 32, endpoint 435288908 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨14476918546, 38654705664⟩, 32, [], 32⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14476918546 38654705664 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 196362 (mod 524288): B = 14477434642 (mod 38654705664), clock 32, endpoint 145101476 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨14477434642, 38654705664⟩, 32, [], 32⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14477434642 38654705664 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 196509 (mod 524288): B = 14488272658 (mod 38654705664), clock 32, endpoint 1306890902 + 3486784401 z. -/
def route1296 : Chain :=
  ⟨⟨14488272658, 38654705664⟩, 32, [], 32⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14488272658 38654705664 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 196704 (mod 524288): B = 14502649618 (mod 38654705664), clock 32, endpoint 145354196 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨14502649618, 38654705664⟩, 32, [], 32⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14502649618 38654705664 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 196708 (mod 524288): B = 14502944530 (mod 38654705664), clock 32, endpoint 48452384 + 129140163 z. -/
def route1298 : Chain :=
  ⟨⟨14502944530, 38654705664⟩, 32, [], 32⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14502944530 38654705664 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 196772 (mod 524288): B = 14507663122 (mod 38654705664), clock 32, endpoint 1308639989 + 3486784401 z. -/
def route1299 : Chain :=
  ⟨⟨14507663122, 38654705664⟩, 32, [], 32⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14507663122 38654705664 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 196932 (mod 524288): B = 14519459602 (mod 38654705664), clock 32, endpoint 145522676 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨14519459602, 38654705664⟩, 32, [], 32⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14519459602 38654705664 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 197005 (mod 524288): B = 14524841746 (mod 38654705664), clock 32, endpoint 436729853 + 1162261467 z. -/
def route1301 : Chain :=
  ⟨⟨14524841746, 38654705664⟩, 32, [], 32⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14524841746 38654705664 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 197091 (mod 524288): B = 14531182354 (mod 38654705664), clock 32, endpoint 35390560520 + 94143178827 z. -/
def route1302 : Chain :=
  ⟨⟨14531182354, 38654705664⟩, 32, [], 32⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14531182354 38654705664 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 197447 (mod 524288): B = 14557429522 (mod 38654705664), clock 32, endpoint 145903232 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨14557429522, 38654705664⟩, 32, [], 32⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14557429522 38654705664 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 197635 (mod 524288): B = 14571290386 (mod 38654705664), clock 32, endpoint 3943138139 + 10460353203 z. -/
def route1304 : Chain :=
  ⟨⟨14571290386, 38654705664⟩, 32, [], 32⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14571290386 38654705664 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 197637 (mod 524288): B = 14571437842 (mod 38654705664), clock 32, endpoint 1314392681 + 3486784401 z. -/
def route1305 : Chain :=
  ⟨⟨14571437842, 38654705664⟩, 32, [], 32⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14571437842 38654705664 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 197733 (mod 524288): B = 14578515730 (mod 38654705664), clock 32, endpoint 1315031132 + 3486784401 z. -/
def route1306 : Chain :=
  ⟨⟨14578515730, 38654705664⟩, 32, [], 32⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14578515730 38654705664 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 197878 (mod 524288): B = 14589206290 (mod 38654705664), clock 32, endpoint 1315995455 + 3486784401 z. -/
def route1307 : Chain :=
  ⟨⟨14589206290, 38654705664⟩, 32, [], 32⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14589206290 38654705664 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 198446 (mod 524288): B = 14631083794 (mod 38654705664), clock 32, endpoint 146641439 + 387420489 z. -/
def route1308 : Chain :=
  ⟨⟨14631083794, 38654705664⟩, 32, [], 32⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14631083794 38654705664 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 198474 (mod 524288): B = 14633148178 (mod 38654705664), clock 32, endpoint 146662130 + 387420489 z. -/
def route1309 : Chain :=
  ⟨⟨14633148178, 38654705664⟩, 32, [], 32⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14633148178 38654705664 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 198618 (mod 524288): B = 14643765010 (mod 38654705664), clock 32, endpoint 11888251517 + 31381059609 z. -/
def route1310 : Chain :=
  ⟨⟨14643765010, 38654705664⟩, 32, [], 32⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14643765010 38654705664 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 198687 (mod 524288): B = 14648852242 (mod 38654705664), clock 32, endpoint 48939842 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨14648852242, 38654705664⟩, 32, [], 32⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14648852242 38654705664 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 198889 (mod 524288): B = 14663745298 (mod 38654705664), clock 32, endpoint 440906375 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨14663745298, 38654705664⟩, 32, [], 32⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14663745298 38654705664 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 198970 (mod 524288): B = 14669717266 (mod 38654705664), clock 32, endpoint 1323257816 + 3486784401 z. -/
def route1313 : Chain :=
  ⟨⟨14669717266, 38654705664⟩, 32, [], 32⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14669717266 38654705664 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 198981 (mod 524288): B = 14670528274 (mod 38654705664), clock 32, endpoint 441110324 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨14670528274, 38654705664⟩, 32, [], 32⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14670528274 38654705664 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 199051 (mod 524288): B = 14675689234 (mod 38654705664), clock 32, endpoint 35742505682 + 94143178827 z. -/
def route1315 : Chain :=
  ⟨⟨14675689234, 38654705664⟩, 32, [], 32⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14675689234 38654705664 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 199173 (mod 524288): B = 14684684050 (mod 38654705664), clock 32, endpoint 1324607870 + 3486784401 z. -/
def route1316 : Chain :=
  ⟨⟨14684684050, 38654705664⟩, 32, [], 32⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14684684050 38654705664 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 199222 (mod 524288): B = 14688296722 (mod 38654705664), clock 32, endpoint 441644582 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨14688296722, 38654705664⟩, 32, [], 32⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14688296722 38654705664 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 199298 (mod 524288): B = 14693900050 (mod 38654705664), clock 32, endpoint 441813062 + 1162261467 z. -/
def route1318 : Chain :=
  ⟨⟨14693900050, 38654705664⟩, 32, [], 32⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14693900050 38654705664 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 199352 (mod 524288): B = 14697881362 (mod 38654705664), clock 32, endpoint 441932771 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨14697881362, 38654705664⟩, 32, [], 32⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14697881362 38654705664 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 199640 (mod 524288): B = 14719115026 (mod 38654705664), clock 32, endpoint 442571222 + 1162261467 z. -/
def route1320 : Chain :=
  ⟨⟨14719115026, 38654705664⟩, 32, [], 32⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14719115026 38654705664 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 199712 (mod 524288): B = 14724423442 (mod 38654705664), clock 32, endpoint 1328192498 + 3486784401 z. -/
def route1321 : Chain :=
  ⟨⟨14724423442, 38654705664⟩, 32, [], 32⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14724423442 38654705664 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 199743 (mod 524288): B = 14726709010 (mod 38654705664), clock 32, endpoint 49199951 + 129140163 z. -/
def route1322 : Chain :=
  ⟨⟨14726709010, 38654705664⟩, 32, [], 32⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14726709010 38654705664 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 200054 (mod 524288): B = 14749638418 (mod 38654705664), clock 32, endpoint 147829664 + 387420489 z. -/
def route1323 : Chain :=
  ⟨⟨14749638418, 38654705664⟩, 32, [], 32⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14749638418 38654705664 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 200339 (mod 524288): B = 14770650898 (mod 38654705664), clock 32, endpoint 148040264 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨14770650898, 38654705664⟩, 32, [], 32⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14770650898 38654705664 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 200597 (mod 524288): B = 14789672722 (mod 38654705664), clock 32, endpoint 12006703811 + 31381059609 z. -/
def route1325 : Chain :=
  ⟨⟨14789672722, 38654705664⟩, 32, [], 32⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14789672722 38654705664 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 200932 (mod 524288): B = 14814371602 (mod 38654705664), clock 32, endpoint 49492820 + 129140163 z. -/
def route1326 : Chain :=
  ⟨⟨14814371602, 38654705664⟩, 32, [], 32⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14814371602 38654705664 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 201355 (mod 524288): B = 14845558546 (mod 38654705664), clock 32, endpoint 1339119290 + 3486784401 z. -/
def route1327 : Chain :=
  ⟨⟨14845558546, 38654705664⟩, 32, [], 32⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14845558546 38654705664 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 201405 (mod 524288): B = 14849244946 (mod 38654705664), clock 32, endpoint 148827980 + 387420489 z. -/
def route1328 : Chain :=
  ⟨⟨14849244946, 38654705664⟩, 32, [], 32⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14849244946 38654705664 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 201429 (mod 524288): B = 14851014418 (mod 38654705664), clock 32, endpoint 446537144 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨14851014418, 38654705664⟩, 32, [], 32⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14851014418 38654705664 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 201462 (mod 524288): B = 14853447442 (mod 38654705664), clock 32, endpoint 148870100 + 387420489 z. -/
def route1330 : Chain :=
  ⟨⟨14853447442, 38654705664⟩, 32, [], 32⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14853447442 38654705664 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 201672 (mod 524288): B = 14868930322 (mod 38654705664), clock 32, endpoint 12071047538 + 31381059609 z. -/
def route1331 : Chain :=
  ⟨⟨14868930322, 38654705664⟩, 32, [], 32⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14868930322 38654705664 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 201845 (mod 524288): B = 14881685266 (mod 38654705664), clock 32, endpoint 4027134125 + 10460353203 z. -/
def route1332 : Chain :=
  ⟨⟨14881685266, 38654705664⟩, 32, [], 32⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14881685266 38654705664 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 202504 (mod 524288): B = 14930272018 (mod 38654705664), clock 32, endpoint 448920245 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨14930272018, 38654705664⟩, 32, [], 32⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14930272018 38654705664 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 202514 (mod 524288): B = 14931009298 (mod 38654705664), clock 32, endpoint 448942412 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨14931009298, 38654705664⟩, 32, [], 32⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14931009298 38654705664 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 202999 (mod 524288): B = 14966767378 (mod 38654705664), clock 32, endpoint 450017579 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨14966767378, 38654705664⟩, 32, [], 32⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14966767378 38654705664 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 203336 (mod 524288): B = 14991613714 (mod 38654705664), clock 32, endpoint 150254885 + 387420489 z. -/
def route1336 : Chain :=
  ⟨⟨14991613714, 38654705664⟩, 32, [], 32⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14991613714 38654705664 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 203483 (mod 524288): B = 15002451730 (mod 38654705664), clock 32, endpoint 1353271583 + 3486784401 z. -/
def route1337 : Chain :=
  ⟨⟨15002451730, 38654705664⟩, 32, [], 32⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15002451730 38654705664 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 203758 (mod 524288): B = 15022726930 (mod 38654705664), clock 32, endpoint 50188907 + 129140163 z. -/
def route1338 : Chain :=
  ⟨⟨15022726930, 38654705664⟩, 32, [], 32⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15022726930 38654705664 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 203960 (mod 524288): B = 15037619986 (mod 38654705664), clock 32, endpoint 452147960 + 1162261467 z. -/
def route1339 : Chain :=
  ⟨⟨15037619986, 38654705664⟩, 32, [], 32⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15037619986 38654705664 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 204003 (mod 524288): B = 15040790290 (mod 38654705664), clock 32, endpoint 1356729851 + 3486784401 z. -/
def route1340 : Chain :=
  ⟨⟨15040790290, 38654705664⟩, 32, [], 32⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15040790290 38654705664 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 204164 (mod 524288): B = 15052660498 (mod 38654705664), clock 32, endpoint 1357800590 + 3486784401 z. -/
def route1341 : Chain :=
  ⟨⟨15052660498, 38654705664⟩, 32, [], 32⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15052660498 38654705664 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 204575 (mod 524288): B = 15082962706 (mod 38654705664), clock 32, endpoint 50390147 + 129140163 z. -/
def route1342 : Chain :=
  ⟨⟨15082962706, 38654705664⟩, 32, [], 32⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15082962706 38654705664 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 204616 (mod 524288): B = 15085985554 (mod 38654705664), clock 32, endpoint 453602207 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨15085985554, 38654705664⟩, 32, [], 32⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15085985554 38654705664 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 204719 (mod 524288): B = 15093579538 (mod 38654705664), clock 32, endpoint 50425616 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨15093579538, 38654705664⟩, 32, [], 32⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15093579538 38654705664 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 204731 (mod 524288): B = 15094464274 (mod 38654705664), clock 32, endpoint 4084714271 + 10460353203 z. -/
def route1345 : Chain :=
  ⟨⟨15094464274, 38654705664⟩, 32, [], 32⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15094464274 38654705664 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 204978 (mod 524288): B = 15112675090 (mod 38654705664), clock 32, endpoint 454404701 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨15112675090, 38654705664⟩, 32, [], 32⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15112675090 38654705664 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 204983 (mod 524288): B = 15113043730 (mod 38654705664), clock 32, endpoint 1363247354 + 3486784401 z. -/
def route1347 : Chain :=
  ⟨⟨15113043730, 38654705664⟩, 32, [], 32⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15113043730 38654705664 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 205630 (mod 524288): B = 15160745746 (mod 38654705664), clock 32, endpoint 12307952126 + 31381059609 z. -/
def route1348 : Chain :=
  ⟨⟨15160745746, 38654705664⟩, 32, [], 32⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15160745746 38654705664 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 205955 (mod 524288): B = 15184707346 (mod 38654705664), clock 32, endpoint 456570551 + 1162261467 z. -/
def route1349 : Chain :=
  ⟨⟨15184707346, 38654705664⟩, 32, [], 32⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15184707346 38654705664 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 206147 (mod 524288): B = 15198863122 (mod 38654705664), clock 32, endpoint 1370988551 + 3486784401 z. -/
def route1350 : Chain :=
  ⟨⟨15198863122, 38654705664⟩, 32, [], 32⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15198863122 38654705664 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 206288 (mod 524288): B = 15209258770 (mod 38654705664), clock 32, endpoint 457308758 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨15209258770, 38654705664⟩, 32, [], 32⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15209258770 38654705664 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 206610 (mod 524288): B = 15232999186 (mod 38654705664), clock 32, endpoint 1374067739 + 3486784401 z. -/
def route1352 : Chain :=
  ⟨⟨15232999186, 38654705664⟩, 32, [], 32⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15232999186 38654705664 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 206938 (mod 524288): B = 15257181970 (mod 38654705664), clock 32, endpoint 458749703 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨15257181970, 38654705664⟩, 32, [], 32⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15257181970 38654705664 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 206992 (mod 524288): B = 15261163282 (mod 38654705664), clock 32, endpoint 458869412 + 1162261467 z. -/
def route1354 : Chain :=
  ⟨⟨15261163282, 38654705664⟩, 32, [], 32⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15261163282 38654705664 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 207262 (mod 524288): B = 15281069842 (mod 38654705664), clock 32, endpoint 1378403873 + 3486784401 z. -/
def route1355 : Chain :=
  ⟨⟨15281069842, 38654705664⟩, 32, [], 32⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15281069842 38654705664 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 207294 (mod 524288): B = 15283429138 (mod 38654705664), clock 32, endpoint 153179633 + 387420489 z. -/
def route1356 : Chain :=
  ⟨⟨15283429138, 38654705664⟩, 32, [], 32⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15283429138 38654705664 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 207342 (mod 524288): B = 15286968082 (mod 38654705664), clock 32, endpoint 153215102 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨15286968082, 38654705664⟩, 32, [], 32⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15286968082 38654705664 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 207666 (mod 524288): B = 15310855954 (mod 38654705664), clock 32, endpoint 1381090682 + 3486784401 z. -/
def route1358 : Chain :=
  ⟨⟨15310855954, 38654705664⟩, 32, [], 32⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15310855954 38654705664 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 207991 (mod 524288): B = 15334817554 (mod 38654705664), clock 32, endpoint 461084033 + 1162261467 z. -/
def route1359 : Chain :=
  ⟨⟨15334817554, 38654705664⟩, 32, [], 32⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15334817554 38654705664 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 208099 (mod 524288): B = 15342780178 (mod 38654705664), clock 32, endpoint 4151911061 + 10460353203 z. -/
def route1360 : Chain :=
  ⟨⟨15342780178, 38654705664⟩, 32, [], 32⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15342780178 38654705664 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 208369 (mod 524288): B = 15362686738 (mod 38654705664), clock 32, endpoint 153974000 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨15362686738, 38654705664⟩, 32, [], 32⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15362686738 38654705664 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 208417 (mod 524288): B = 15366225682 (mod 38654705664), clock 32, endpoint 154009469 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨15366225682, 38654705664⟩, 32, [], 32⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15366225682 38654705664 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 208574 (mod 524288): B = 15377800978 (mod 38654705664), clock 32, endpoint 462376451 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨15377800978, 38654705664⟩, 32, [], 32⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15377800978 38654705664 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 208582 (mod 524288): B = 15378390802 (mod 38654705664), clock 32, endpoint 51377132 + 129140163 z. -/
def route1364 : Chain :=
  ⟨⟨15378390802, 38654705664⟩, 32, [], 32⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15378390802 38654705664 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 208753 (mod 524288): B = 15390998290 (mod 38654705664), clock 32, endpoint 51419252 + 129140163 z. -/
def route1365 : Chain :=
  ⟨⟨15390998290, 38654705664⟩, 32, [], 32⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15390998290 38654705664 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 208788 (mod 524288): B = 15393578770 (mod 38654705664), clock 32, endpoint 154283618 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨15393578770, 38654705664⟩, 32, [], 32⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15393578770 38654705664 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 208941 (mod 524288): B = 15404859154 (mod 38654705664), clock 32, endpoint 1389570086 + 3486784401 z. -/
def route1367 : Chain :=
  ⟨⟨15404859154, 38654705664⟩, 32, [], 32⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15404859154 38654705664 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 209079 (mod 524288): B = 15415033618 (mod 38654705664), clock 32, endpoint 4171463570 + 10460353203 z. -/
def route1368 : Chain :=
  ⟨⟨15415033618, 38654705664⟩, 32, [], 32⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15415033618 38654705664 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 209266 (mod 524288): B = 15428820754 (mod 38654705664), clock 32, endpoint 463910501 + 1162261467 z. -/
def route1369 : Chain :=
  ⟨⟨15428820754, 38654705664⟩, 32, [], 32⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15428820754 38654705664 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 209380 (mod 524288): B = 15437225746 (mod 38654705664), clock 32, endpoint 51573692 + 129140163 z. -/
def route1370 : Chain :=
  ⟨⟨15437225746, 38654705664⟩, 32, [], 32⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15437225746 38654705664 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 209605 (mod 524288): B = 15453814546 (mod 38654705664), clock 32, endpoint 1393986026 + 3486784401 z. -/
def route1371 : Chain :=
  ⟨⟨15453814546, 38654705664⟩, 32, [], 32⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15453814546 38654705664 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 209752 (mod 524288): B = 15464652562 (mod 38654705664), clock 32, endpoint 51665321 + 129140163 z. -/
def route1372 : Chain :=
  ⟨⟨15464652562, 38654705664⟩, 32, [], 32⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15464652562 38654705664 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 210348 (mod 524288): B = 15508594450 (mod 38654705664), clock 32, endpoint 155436374 + 387420489 z. -/
def route1373 : Chain :=
  ⟨⟨15508594450, 38654705664⟩, 32, [], 32⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15508594450 38654705664 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 210439 (mod 524288): B = 15515303698 (mod 38654705664), clock 32, endpoint 466510853 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨15515303698, 38654705664⟩, 32, [], 32⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15515303698 38654705664 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 210487 (mod 524288): B = 15518842642 (mod 38654705664), clock 32, endpoint 466617260 + 1162261467 z. -/
def route1375 : Chain :=
  ⟨⟨15518842642, 38654705664⟩, 32, [], 32⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15518842642 38654705664 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 210682 (mod 524288): B = 15533219602 (mod 38654705664), clock 32, endpoint 1401148631 + 3486784401 z. -/
def route1376 : Chain :=
  ⟨⟨15533219602, 38654705664⟩, 32, [], 32⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15533219602 38654705664 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 210728 (mod 524288): B = 15536611090 (mod 38654705664), clock 32, endpoint 155717174 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨15536611090, 38654705664⟩, 32, [], 32⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15536611090 38654705664 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 210785 (mod 524288): B = 15540813586 (mod 38654705664), clock 32, endpoint 155759294 + 387420489 z. -/
def route1378 : Chain :=
  ⟨⟨15540813586, 38654705664⟩, 32, [], 32⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15540813586 38654705664 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 210953 (mod 524288): B = 15553199890 (mod 38654705664), clock 32, endpoint 467650307 + 1162261467 z. -/
def route1379 : Chain :=
  ⟨⟨15553199890, 38654705664⟩, 32, [], 32⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15553199890 38654705664 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 211611 (mod 524288): B = 15601712914 (mod 38654705664), clock 32, endpoint 4221980867 + 10460353203 z. -/
def route1380 : Chain :=
  ⟨⟨15601712914, 38654705664⟩, 32, [], 32⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15601712914 38654705664 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 211770 (mod 524288): B = 15613435666 (mod 38654705664), clock 32, endpoint 1408384388 + 3486784401 z. -/
def route1381 : Chain :=
  ⟨⟨15613435666, 38654705664⟩, 32, [], 32⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15613435666 38654705664 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 211914 (mod 524288): B = 15624052498 (mod 38654705664), clock 32, endpoint 469780688 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨15624052498, 38654705664⟩, 32, [], 32⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15624052498 38654705664 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 211933 (mod 524288): B = 15625453330 (mod 38654705664), clock 32, endpoint 469822808 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨15625453330, 38654705664⟩, 32, [], 32⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15625453330 38654705664 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 211949 (mod 524288): B = 15626632978 (mod 38654705664), clock 32, endpoint 469858277 + 1162261467 z. -/
def route1384 : Chain :=
  ⟨⟨15626632978, 38654705664⟩, 32, [], 32⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15626632978 38654705664 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 212004 (mod 524288): B = 15630688018 (mod 38654705664), clock 32, endpoint 156660068 + 387420489 z. -/
def route1385 : Chain :=
  ⟨⟨15630688018, 38654705664⟩, 32, [], 32⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15630688018 38654705664 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 212342 (mod 524288): B = 15655608082 (mod 38654705664), clock 32, endpoint 470729495 + 1162261467 z. -/
def route1386 : Chain :=
  ⟨⟨15655608082, 38654705664⟩, 32, [], 32⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15655608082 38654705664 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 212399 (mod 524288): B = 15659810578 (mod 38654705664), clock 32, endpoint 470855855 + 1162261467 z. -/
def route1387 : Chain :=
  ⟨⟨15659810578, 38654705664⟩, 32, [], 32⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15659810578 38654705664 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 212818 (mod 524288): B = 15690702610 (mod 38654705664), clock 32, endpoint 471784709 + 1162261467 z. -/
def route1388 : Chain :=
  ⟨⟨15690702610, 38654705664⟩, 32, [], 32⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15690702610 38654705664 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 212837 (mod 524288): B = 15692103442 (mod 38654705664), clock 32, endpoint 471826829 + 1162261467 z. -/
def route1389 : Chain :=
  ⟨⟨15692103442, 38654705664⟩, 32, [], 32⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15692103442 38654705664 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 213037 (mod 524288): B = 15706849042 (mod 38654705664), clock 32, endpoint 4250431766 + 10460353203 z. -/
def route1390 : Chain :=
  ⟨⟨15706849042, 38654705664⟩, 32, [], 32⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15706849042 38654705664 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 213227 (mod 524288): B = 15720857362 (mod 38654705664), clock 32, endpoint 472691396 + 1162261467 z. -/
def route1391 : Chain :=
  ⟨⟨15720857362, 38654705664⟩, 32, [], 32⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15720857362 38654705664 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 213435 (mod 524288): B = 15736192786 (mod 38654705664), clock 32, endpoint 1419457493 + 3486784401 z. -/
def route1392 : Chain :=
  ⟨⟨15736192786, 38654705664⟩, 32, [], 32⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15736192786 38654705664 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 213539 (mod 524288): B = 15743860498 (mod 38654705664), clock 32, endpoint 52598117 + 129140163 z. -/
def route1393 : Chain :=
  ⟨⟨15743860498, 38654705664⟩, 32, [], 32⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15743860498 38654705664 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 213912 (mod 524288): B = 15771361042 (mod 38654705664), clock 32, endpoint 474209930 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨15771361042, 38654705664⟩, 32, [], 32⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15771361042 38654705664 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 214287 (mod 524288): B = 15799009042 (mod 38654705664), clock 32, endpoint 158347082 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨15799009042, 38654705664⟩, 32, [], 32⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15799009042 38654705664 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 214397 (mod 524288): B = 15807119122 (mod 38654705664), clock 32, endpoint 475285097 + 1162261467 z. -/
def route1396 : Chain :=
  ⟨⟨15807119122, 38654705664⟩, 32, [], 32⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15807119122 38654705664 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 214449 (mod 524288): B = 15810952978 (mod 38654705664), clock 32, endpoint 158466791 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨15810952978, 38654705664⟩, 32, [], 32⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15810952978 38654705664 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 214583 (mod 524288): B = 15820832530 (mod 38654705664), clock 32, endpoint 1427092283 + 3486784401 z. -/
def route1398 : Chain :=
  ⟨⟨15820832530, 38654705664⟩, 32, [], 32⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15820832530 38654705664 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 215099 (mod 524288): B = 15858876178 (mod 38654705664), clock 32, endpoint 1430523947 + 3486784401 z. -/
def route1399 : Chain :=
  ⟨⟨15858876178, 38654705664⟩, 32, [], 32⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15858876178 38654705664 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 215396 (mod 524288): B = 15880773394 (mod 38654705664), clock 32, endpoint 477499718 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨15880773394, 38654705664⟩, 32, [], 32⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15880773394 38654705664 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 216914 (mod 524288): B = 15992692498 (mod 38654705664), clock 32, endpoint 1442594630 + 3486784401 z. -/
def route1401 : Chain :=
  ⟨⟨15992692498, 38654705664⟩, 32, [], 32⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15992692498 38654705664 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 216944 (mod 524288): B = 15994904338 (mod 38654705664), clock 32, endpoint 480931382 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨15994904338, 38654705664⟩, 32, [], 32⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15994904338 38654705664 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 217018 (mod 524288): B = 16000360210 (mod 38654705664), clock 32, endpoint 160365143 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨16000360210, 38654705664⟩, 32, [], 32⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16000360210 38654705664 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 217886 (mod 524288): B = 16064356114 (mod 38654705664), clock 32, endpoint 483019643 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨16064356114, 38654705664⟩, 32, [], 32⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16064356114 38654705664 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 218264 (mod 524288): B = 16092225298 (mod 38654705664), clock 32, endpoint 161285870 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨16092225298, 38654705664⟩, 32, [], 32⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16092225298 38654705664 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 218407 (mod 524288): B = 16102768402 (mod 38654705664), clock 32, endpoint 161391539 + 387420489 z. -/
def route1406 : Chain :=
  ⟨⟨16102768402, 38654705664⟩, 32, [], 32⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16102768402 38654705664 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 218515 (mod 524288): B = 16110731026 (mod 38654705664), clock 32, endpoint 53823782 + 129140163 z. -/
def route1407 : Chain :=
  ⟨⟨16110731026, 38654705664⟩, 32, [], 32⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16110731026 38654705664 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 218599 (mod 524288): B = 16116924178 (mod 38654705664), clock 32, endpoint 53844473 + 129140163 z. -/
def route1408 : Chain :=
  ⟨⟨16116924178, 38654705664⟩, 32, [], 32⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16116924178 38654705664 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 218779 (mod 524288): B = 16130195218 (mod 38654705664), clock 32, endpoint 13094980526 + 31381059609 z. -/
def route1409 : Chain :=
  ⟨⟨16130195218, 38654705664⟩, 32, [], 32⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16130195218 38654705664 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 218869 (mod 524288): B = 16136830738 (mod 38654705664), clock 32, endpoint 485198795 + 1162261467 z. -/
def route1410 : Chain :=
  ⟨⟨16136830738, 38654705664⟩, 32, [], 32⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16136830738 38654705664 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 218885 (mod 524288): B = 16138010386 (mod 38654705664), clock 32, endpoint 485234264 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨16138010386, 38654705664⟩, 32, [], 32⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16138010386 38654705664 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 219202 (mod 524288): B = 16161382162 (mod 38654705664), clock 32, endpoint 485937002 + 1162261467 z. -/
def route1412 : Chain :=
  ⟨⟨16161382162, 38654705664⟩, 32, [], 32⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16161382162 38654705664 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 219354 (mod 524288): B = 16172588818 (mod 38654705664), clock 32, endpoint 486273962 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨16172588818, 38654705664⟩, 32, [], 32⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16172588818 38654705664 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 219421 (mod 524288): B = 16177528594 (mod 38654705664), clock 32, endpoint 486422489 + 1162261467 z. -/
def route1414 : Chain :=
  ⟨⟨16177528594, 38654705664⟩, 32, [], 32⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16177528594 38654705664 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 219425 (mod 524288): B = 16177823506 (mod 38654705664), clock 32, endpoint 162143786 + 387420489 z. -/
def route1415 : Chain :=
  ⟨⟨16177823506, 38654705664⟩, 32, [], 32⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16177823506 38654705664 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 219792 (mod 524288): B = 16204881682 (mod 38654705664), clock 32, endpoint 487244936 + 1162261467 z. -/
def route1416 : Chain :=
  ⟨⟨16204881682, 38654705664⟩, 32, [], 32⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16204881682 38654705664 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 219887 (mod 524288): B = 16211885842 (mod 38654705664), clock 32, endpoint 487455536 + 1162261467 z. -/
def route1417 : Chain :=
  ⟨⟨16211885842, 38654705664⟩, 32, [], 32⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16211885842 38654705664 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 220201 (mod 524288): B = 16235036434 (mod 38654705664), clock 32, endpoint 488151623 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨16235036434, 38654705664⟩, 32, [], 32⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16235036434 38654705664 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 220243 (mod 524288): B = 16238133010 (mod 38654705664), clock 32, endpoint 162748244 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨16238133010, 38654705664⟩, 32, [], 32⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16238133010 38654705664 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 220299 (mod 524288): B = 16242261778 (mod 38654705664), clock 32, endpoint 4395319850 + 10460353203 z. -/
def route1420 : Chain :=
  ⟨⟨16242261778, 38654705664⟩, 32, [], 32⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16242261778 38654705664 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 220439 (mod 524288): B = 16252583698 (mod 38654705664), clock 32, endpoint 488679230 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨16252583698, 38654705664⟩, 32, [], 32⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16252583698 38654705664 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 220634 (mod 524288): B = 16266960658 (mod 38654705664), clock 32, endpoint 1467334541 + 3486784401 z. -/
def route1422 : Chain :=
  ⟨⟨16266960658, 38654705664⟩, 32, [], 32⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16266960658 38654705664 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 220864 (mod 524288): B = 16283918098 (mod 38654705664), clock 32, endpoint 489621386 + 1162261467 z. -/
def route1423 : Chain :=
  ⟨⟨16283918098, 38654705664⟩, 32, [], 32⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16283918098 38654705664 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 220883 (mod 524288): B = 16285318930 (mod 38654705664), clock 32, endpoint 489663506 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨16285318930, 38654705664⟩, 32, [], 32⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16285318930 38654705664 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 220900 (mod 524288): B = 16286572306 (mod 38654705664), clock 32, endpoint 1469103581 + 3486784401 z. -/
def route1425 : Chain :=
  ⟨⟨16286572306, 38654705664⟩, 32, [], 32⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16286572306 38654705664 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 220976 (mod 524288): B = 16292175634 (mod 38654705664), clock 32, endpoint 163289891 + 387420489 z. -/
def route1426 : Chain :=
  ⟨⟨16292175634, 38654705664⟩, 32, [], 32⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16292175634 38654705664 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 221160 (mod 524288): B = 16305741586 (mod 38654705664), clock 32, endpoint 18158429 + 43046721 z. -/
def route1427 : Chain :=
  ⟨⟨16305741586, 38654705664⟩, 32, [], 32⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16305741586 38654705664 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 221530 (mod 524288): B = 16333020946 (mod 38654705664), clock 32, endpoint 491097800 + 1162261467 z. -/
def route1428 : Chain :=
  ⟨⟨16333020946, 38654705664⟩, 32, [], 32⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16333020946 38654705664 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 221588 (mod 524288): B = 16337297170 (mod 38654705664), clock 32, endpoint 54580709 + 129140163 z. -/
def route1429 : Chain :=
  ⟨⟨16337297170, 38654705664⟩, 32, [], 32⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16337297170 38654705664 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 221598 (mod 524288): B = 16338034450 (mod 38654705664), clock 32, endpoint 1473745634 + 3486784401 z. -/
def route1430 : Chain :=
  ⟨⟨16338034450, 38654705664⟩, 32, [], 32⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16338034450 38654705664 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 221722 (mod 524288): B = 16347176722 (mod 38654705664), clock 32, endpoint 1474570298 + 3486784401 z. -/
def route1431 : Chain :=
  ⟨⟨16347176722, 38654705664⟩, 32, [], 32⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16347176722 38654705664 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 222235 (mod 524288): B = 16384999186 (mod 38654705664), clock 32, endpoint 4433946032 + 10460353203 z. -/
def route1432 : Chain :=
  ⟨⟨16384999186, 38654705664⟩, 32, [], 32⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16384999186 38654705664 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 222292 (mod 524288): B = 16389201682 (mod 38654705664), clock 32, endpoint 18251372 + 43046721 z. -/
def route1433 : Chain :=
  ⟨⟨16389201682, 38654705664⟩, 32, [], 32⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16389201682 38654705664 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 222384 (mod 524288): B = 16395984658 (mod 38654705664), clock 32, endpoint 164330327 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨16395984658, 38654705664⟩, 32, [], 32⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16395984658 38654705664 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 222408 (mod 524288): B = 16397754130 (mod 38654705664), clock 32, endpoint 493044185 + 1162261467 z. -/
def route1435 : Chain :=
  ⟨⟨16397754130, 38654705664⟩, 32, [], 32⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16397754130 38654705664 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 222431 (mod 524288): B = 16399449874 (mod 38654705664), clock 32, endpoint 164365058 + 387420489 z. -/
def route1436 : Chain :=
  ⟨⟨16399449874, 38654705664⟩, 32, [], 32⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16399449874 38654705664 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 222613 (mod 524288): B = 16412868370 (mod 38654705664), clock 32, endpoint 1480495907 + 3486784401 z. -/
def route1437 : Chain :=
  ⟨⟨16412868370, 38654705664⟩, 32, [], 32⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16412868370 38654705664 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 222646 (mod 524288): B = 16415301394 (mod 38654705664), clock 32, endpoint 1480715372 + 3486784401 z. -/
def route1438 : Chain :=
  ⟨⟨16415301394, 38654705664⟩, 32, [], 32⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16415301394 38654705664 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 222815 (mod 524288): B = 16427761426 (mod 38654705664), clock 32, endpoint 54882938 + 129140163 z. -/
def route1439 : Chain :=
  ⟨⟨16427761426, 38654705664⟩, 32, [], 32⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16427761426 38654705664 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 223297 (mod 524288): B = 16463298322 (mod 38654705664), clock 32, endpoint 165004985 + 387420489 z. -/
def route1440 : Chain :=
  ⟨⟨16463298322, 38654705664⟩, 32, [], 32⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16463298322 38654705664 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 223345 (mod 524288): B = 16466837266 (mod 38654705664), clock 32, endpoint 165040454 + 387420489 z. -/
def route1441 : Chain :=
  ⟨⟨16466837266, 38654705664⟩, 32, [], 32⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16466837266 38654705664 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 223441 (mod 524288): B = 16473915154 (mod 38654705664), clock 32, endpoint 120366204950 + 282429536481 z. -/
def route1442 : Chain :=
  ⟨⟨16473915154, 38654705664⟩, 32, [], 32⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16473915154 38654705664 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 223738 (mod 524288): B = 16495812370 (mod 38654705664), clock 32, endpoint 1487977733 + 3486784401 z. -/
def route1443 : Chain :=
  ⟨⟨16495812370, 38654705664⟩, 32, [], 32⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16495812370 38654705664 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 223845 (mod 524288): B = 16503701266 (mod 38654705664), clock 32, endpoint 496229780 + 1162261467 z. -/
def route1444 : Chain :=
  ⟨⟨16503701266, 38654705664⟩, 32, [], 32⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16503701266 38654705664 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 223850 (mod 524288): B = 16504069906 (mod 38654705664), clock 32, endpoint 1488722591 + 3486784401 z. -/
def route1445 : Chain :=
  ⟨⟨16504069906, 38654705664⟩, 32, [], 32⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16504069906 38654705664 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 223941 (mod 524288): B = 16510779154 (mod 38654705664), clock 32, endpoint 1489327787 + 3486784401 z. -/
def route1446 : Chain :=
  ⟨⟨16510779154, 38654705664⟩, 32, [], 32⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16510779154 38654705664 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 224230 (mod 524288): B = 16532086546 (mod 38654705664), clock 32, endpoint 165694421 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨16532086546, 38654705664⟩, 32, [], 32⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16532086546 38654705664 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 224239 (mod 524288): B = 16532750098 (mod 38654705664), clock 32, endpoint 165701072 + 387420489 z. -/
def route1448 : Chain :=
  ⟨⟨16532750098, 38654705664⟩, 32, [], 32⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16532750098 38654705664 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 224344 (mod 524288): B = 16540491538 (mod 38654705664), clock 32, endpoint 165778661 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨16540491538, 38654705664⟩, 32, [], 32⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16540491538 38654705664 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 224397 (mod 524288): B = 16544399122 (mod 38654705664), clock 32, endpoint 497453474 + 1162261467 z. -/
def route1450 : Chain :=
  ⟨⟨16544399122, 38654705664⟩, 32, [], 32⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16544399122 38654705664 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 224635 (mod 524288): B = 16561946386 (mod 38654705664), clock 32, endpoint 4481829731 + 10460353203 z. -/
def route1451 : Chain :=
  ⟨⟨16561946386, 38654705664⟩, 32, [], 32⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16561946386 38654705664 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 224879 (mod 524288): B = 16579936018 (mod 38654705664), clock 32, endpoint 498521990 + 1162261467 z. -/
def route1452 : Chain :=
  ⟨⟨16579936018, 38654705664⟩, 32, [], 32⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16579936018 38654705664 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 225139 (mod 524288): B = 16599105298 (mod 38654705664), clock 32, endpoint 4491885314 + 10460353203 z. -/
def route1453 : Chain :=
  ⟨⟨16599105298, 38654705664⟩, 32, [], 32⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16599105298 38654705664 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 225276 (mod 524288): B = 16609206034 (mod 38654705664), clock 32, endpoint 166467359 + 387420489 z. -/
def route1454 : Chain :=
  ⟨⟨16609206034, 38654705664⟩, 32, [], 32⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16609206034 38654705664 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 225304 (mod 524288): B = 16611270418 (mod 38654705664), clock 32, endpoint 499464146 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨16611270418, 38654705664⟩, 32, [], 32⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16611270418 38654705664 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 225717 (mod 524288): B = 16641720082 (mod 38654705664), clock 32, endpoint 1501139099 + 3486784401 z. -/
def route1456 : Chain :=
  ⟨⟨16641720082, 38654705664⟩, 32, [], 32⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16641720082 38654705664 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 225823 (mod 524288): B = 16649535250 (mod 38654705664), clock 32, endpoint 500614688 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨16649535250, 38654705664⟩, 32, [], 32⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16649535250 38654705664 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 225824 (mod 524288): B = 16649608978 (mod 38654705664), clock 32, endpoint 500616902 + 1162261467 z. -/
def route1458 : Chain :=
  ⟨⟨16649608978, 38654705664⟩, 32, [], 32⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16649608978 38654705664 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 225829 (mod 524288): B = 16649977618 (mod 38654705664), clock 32, endpoint 1501883957 + 3486784401 z. -/
def route1459 : Chain :=
  ⟨⟨16649977618, 38654705664⟩, 32, [], 32⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16649977618 38654705664 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 225848 (mod 524288): B = 16651378450 (mod 38654705664), clock 32, endpoint 1502010317 + 3486784401 z. -/
def route1460 : Chain :=
  ⟨⟨16651378450, 38654705664⟩, 32, [], 32⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16651378450 38654705664 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 226051 (mod 524288): B = 16666345234 (mod 38654705664), clock 32, endpoint 1503360371 + 3486784401 z. -/
def route1461 : Chain :=
  ⟨⟨16666345234, 38654705664⟩, 32, [], 32⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16666345234 38654705664 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 226138 (mod 524288): B = 16672759570 (mod 38654705664), clock 32, endpoint 501312989 + 1162261467 z. -/
def route1462 : Chain :=
  ⟨⟨16672759570, 38654705664⟩, 32, [], 32⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16672759570 38654705664 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 226192 (mod 524288): B = 16676740882 (mod 38654705664), clock 32, endpoint 501432698 + 1162261467 z. -/
def route1463 : Chain :=
  ⟨⟨16676740882, 38654705664⟩, 32, [], 32⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16676740882 38654705664 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 226218 (mod 524288): B = 16678657810 (mod 38654705664), clock 32, endpoint 167163446 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨16678657810, 38654705664⟩, 32, [], 32⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16678657810 38654705664 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 226344 (mod 524288): B = 16687947538 (mod 38654705664), clock 32, endpoint 55752185 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨16687947538, 38654705664⟩, 32, [], 32⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16687947538 38654705664 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 226351 (mod 524288): B = 16688463634 (mod 38654705664), clock 32, endpoint 167261726 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨16688463634, 38654705664⟩, 32, [], 32⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16688463634 38654705664 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 226366 (mod 524288): B = 16689569554 (mod 38654705664), clock 32, endpoint 501818429 + 1162261467 z. -/
def route1467 : Chain :=
  ⟨⟨16689569554, 38654705664⟩, 32, [], 32⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16689569554 38654705664 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 226747 (mod 524288): B = 16717659922 (mod 38654705664), clock 32, endpoint 502663043 + 1162261467 z. -/
def route1468 : Chain :=
  ⟨⟨16717659922, 38654705664⟩, 32, [], 32⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16717659922 38654705664 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 227501 (mod 524288): B = 16773250834 (mod 38654705664), clock 32, endpoint 4539010844 + 10460353203 z. -/
def route1469 : Chain :=
  ⟨⟨16773250834, 38654705664⟩, 32, [], 32⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16773250834 38654705664 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 227684 (mod 524288): B = 16786743058 (mod 38654705664), clock 32, endpoint 1514220662 + 3486784401 z. -/
def route1470 : Chain :=
  ⟨⟨16786743058, 38654705664⟩, 32, [], 32⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16786743058 38654705664 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 228264 (mod 524288): B = 16829505298 (mod 38654705664), clock 32, endpoint 168675329 + 387420489 z. -/
def route1471 : Chain :=
  ⟨⟨16829505298, 38654705664⟩, 32, [], 32⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16829505298 38654705664 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 228363 (mod 524288): B = 16836804370 (mod 38654705664), clock 32, endpoint 1518736358 + 3486784401 z. -/
def route1472 : Chain :=
  ⟨⟨16836804370, 38654705664⟩, 32, [], 32⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16836804370 38654705664 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 228677 (mod 524288): B = 16859954962 (mod 38654705664), clock 32, endpoint 1520824619 + 3486784401 z. -/
def route1473 : Chain :=
  ⟨⟨16859954962, 38654705664⟩, 32, [], 32⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16859954962 38654705664 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 228821 (mod 524288): B = 16870571794 (mod 38654705664), clock 32, endpoint 507260765 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨16870571794, 38654705664⟩, 32, [], 32⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16870571794 38654705664 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 228837 (mod 524288): B = 16871751442 (mod 38654705664), clock 32, endpoint 507296234 + 1162261467 z. -/
def route1475 : Chain :=
  ⟨⟨16871751442, 38654705664⟩, 32, [], 32⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16871751442 38654705664 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 229170 (mod 524288): B = 16896302866 (mod 38654705664), clock 32, endpoint 508034441 + 1162261467 z. -/
def route1476 : Chain :=
  ⟨⟨16896302866, 38654705664⟩, 32, [], 32⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16896302866 38654705664 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 229319 (mod 524288): B = 16907288338 (mod 38654705664), clock 32, endpoint 508364750 + 1162261467 z. -/
def route1477 : Chain :=
  ⟨⟨16907288338, 38654705664⟩, 32, [], 32⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16907288338 38654705664 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 229744 (mod 524288): B = 16938622738 (mod 38654705664), clock 32, endpoint 509306906 + 1162261467 z. -/
def route1478 : Chain :=
  ⟨⟨16938622738, 38654705664⟩, 32, [], 32⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16938622738 38654705664 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 229782 (mod 524288): B = 16941424402 (mod 38654705664), clock 32, endpoint 509391146 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨16941424402, 38654705664⟩, 32, [], 32⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16941424402 38654705664 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 229896 (mod 524288): B = 16949829394 (mod 38654705664), clock 32, endpoint 509643866 + 1162261467 z. -/
def route1480 : Chain :=
  ⟨⟨16949829394, 38654705664⟩, 32, [], 32⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16949829394 38654705664 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 230027 (mod 524288): B = 16959487762 (mod 38654705664), clock 32, endpoint 1529802812 + 3486784401 z. -/
def route1481 : Chain :=
  ⟨⟨16959487762, 38654705664⟩, 32, [], 32⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16959487762 38654705664 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 230176 (mod 524288): B = 16970473234 (mod 38654705664), clock 32, endpoint 170088194 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨16970473234, 38654705664⟩, 32, [], 32⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16970473234 38654705664 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 230575 (mod 524288): B = 16999890706 (mod 38654705664), clock 32, endpoint 170383034 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨16999890706, 38654705664⟩, 32, [], 32⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16999890706 38654705664 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 230610 (mod 524288): B = 17002471186 (mod 38654705664), clock 32, endpoint 4601040185 + 10460353203 z. -/
def route1484 : Chain :=
  ⟨⟨17002471186, 38654705664⟩, 32, [], 32⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17002471186 38654705664 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 230800 (mod 524288): B = 17016479506 (mod 38654705664), clock 32, endpoint 511647887 + 1162261467 z. -/
def route1485 : Chain :=
  ⟨⟨17016479506, 38654705664⟩, 32, [], 32⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17016479506 38654705664 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 230816 (mod 524288): B = 17017659154 (mod 38654705664), clock 32, endpoint 511683356 + 1162261467 z. -/
def route1486 : Chain :=
  ⟨⟨17017659154, 38654705664⟩, 32, [], 32⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17017659154 38654705664 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 230860 (mod 524288): B = 17020903186 (mod 38654705664), clock 32, endpoint 170593634 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨17020903186, 38654705664⟩, 32, [], 32⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17020903186 38654705664 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 230892 (mod 524288): B = 17023262482 (mod 38654705664), clock 32, endpoint 511851836 + 1162261467 z. -/
def route1488 : Chain :=
  ⟨⟨17023262482, 38654705664⟩, 32, [], 32⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17023262482 38654705664 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 231076 (mod 524288): B = 17036828434 (mod 38654705664), clock 32, endpoint 4610337608 + 10460353203 z. -/
def route1489 : Chain :=
  ⟨⟨17036828434, 38654705664⟩, 32, [], 32⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17036828434 38654705664 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 231228 (mod 524288): B = 17048035090 (mod 38654705664), clock 32, endpoint 512596694 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨17048035090, 38654705664⟩, 32, [], 32⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17048035090 38654705664 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 231251 (mod 524288): B = 17049730834 (mod 38654705664), clock 32, endpoint 170882561 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨17049730834, 38654705664⟩, 32, [], 32⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17049730834 38654705664 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 231261 (mod 524288): B = 17050468114 (mod 38654705664), clock 32, endpoint 170889950 + 387420489 z. -/
def route1492 : Chain :=
  ⟨⟨17050468114, 38654705664⟩, 32, [], 32⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17050468114 38654705664 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 231414 (mod 524288): B = 17061748498 (mod 38654705664), clock 32, endpoint 13851243668 + 31381059609 z. -/
def route1493 : Chain :=
  ⟨⟨17061748498, 38654705664⟩, 32, [], 32⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17061748498 38654705664 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 231521 (mod 524288): B = 17069637394 (mod 38654705664), clock 32, endpoint 57027359 + 129140163 z. -/
def route1494 : Chain :=
  ⟨⟨17069637394, 38654705664⟩, 32, [], 32⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17069637394 38654705664 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 231642 (mod 524288): B = 17078558482 (mod 38654705664), clock 32, endpoint 1540543394 + 3486784401 z. -/
def route1495 : Chain :=
  ⟨⟨17078558482, 38654705664⟩, 32, [], 32⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17078558482 38654705664 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 231835 (mod 524288): B = 17092787986 (mod 38654705664), clock 32, endpoint 41629327373 + 94143178827 z. -/
def route1496 : Chain :=
  ⟨⟨17092787986, 38654705664⟩, 32, [], 32⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17092787986 38654705664 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 232222 (mod 524288): B = 17121320722 (mod 38654705664), clock 32, endpoint 171600077 + 387420489 z. -/
def route1497 : Chain :=
  ⟨⟨17121320722, 38654705664⟩, 32, [], 32⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17121320722 38654705664 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 232247 (mod 524288): B = 17123163922 (mod 38654705664), clock 32, endpoint 1544566952 + 3486784401 z. -/
def route1498 : Chain :=
  ⟨⟨17123163922, 38654705664⟩, 32, [], 32⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17123163922 38654705664 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 232484 (mod 524288): B = 17140637458 (mod 38654705664), clock 32, endpoint 515381042 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨17140637458, 38654705664⟩, 32, [], 32⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17140637458 38654705664 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 232596 (mod 524288): B = 17148894994 (mod 38654705664), clock 32, endpoint 57292148 + 129140163 z. -/
def route1500 : Chain :=
  ⟨⟨17148894994, 38654705664⟩, 32, [], 32⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17148894994 38654705664 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 232798 (mod 524288): B = 17163788050 (mod 38654705664), clock 32, endpoint 516077129 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨17163788050, 38654705664⟩, 32, [], 32⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17163788050 38654705664 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 233192 (mod 524288): B = 17192836882 (mod 38654705664), clock 32, endpoint 172316855 + 387420489 z. -/
def route1502 : Chain :=
  ⟨⟨17192836882, 38654705664⟩, 32, [], 32⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17192836882 38654705664 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 233240 (mod 524288): B = 17196375826 (mod 38654705664), clock 32, endpoint 172352324 + 387420489 z. -/
def route1503 : Chain :=
  ⟨⟨17196375826, 38654705664⟩, 32, [], 32⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17196375826 38654705664 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 233249 (mod 524288): B = 17197039378 (mod 38654705664), clock 32, endpoint 172358975 + 387420489 z. -/
def route1504 : Chain :=
  ⟨⟨17197039378, 38654705664⟩, 32, [], 32⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17197039378 38654705664 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 233264 (mod 524288): B = 17198145298 (mod 38654705664), clock 32, endpoint 517110176 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨17198145298, 38654705664⟩, 32, [], 32⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17198145298 38654705664 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 233277 (mod 524288): B = 17199103762 (mod 38654705664), clock 32, endpoint 517138994 + 1162261467 z. -/
def route1506 : Chain :=
  ⟨⟨17199103762, 38654705664⟩, 32, [], 32⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17199103762 38654705664 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 233339 (mod 524288): B = 17203674898 (mod 38654705664), clock 32, endpoint 1551829313 + 3486784401 z. -/
def route1507 : Chain :=
  ⟨⟨17203674898, 38654705664⟩, 32, [], 32⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17203674898 38654705664 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 233531 (mod 524288): B = 17217830674 (mod 38654705664), clock 32, endpoint 41933867690 + 94143178827 z. -/
def route1508 : Chain :=
  ⟨⟨17217830674, 38654705664⟩, 32, [], 32⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17217830674 38654705664 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 233572 (mod 524288): B = 17220853522 (mod 38654705664), clock 32, endpoint 172597655 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨17220853522, 38654705664⟩, 32, [], 32⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17220853522 38654705664 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 233583 (mod 524288): B = 17221664530 (mod 38654705664), clock 32, endpoint 1553452040 + 3486784401 z. -/
def route1510 : Chain :=
  ⟨⟨17221664530, 38654705664⟩, 32, [], 32⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17221664530 38654705664 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 233925 (mod 524288): B = 17246879506 (mod 38654705664), clock 32, endpoint 172858502 + 387420489 z. -/
def route1511 : Chain :=
  ⟨⟨17246879506, 38654705664⟩, 32, [], 32⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17246879506 38654705664 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 234134 (mod 524288): B = 17262288658 (mod 38654705664), clock 32, endpoint 173012942 + 387420489 z. -/
def route1512 : Chain :=
  ⟨⟨17262288658, 38654705664⟩, 32, [], 32⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17262288658 38654705664 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 234349 (mod 524288): B = 17278140178 (mod 38654705664), clock 32, endpoint 519515444 + 1162261467 z. -/
def route1513 : Chain :=
  ⟨⟨17278140178, 38654705664⟩, 32, [], 32⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17278140178 38654705664 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 234353 (mod 524288): B = 17278435090 (mod 38654705664), clock 32, endpoint 173174771 + 387420489 z. -/
def route1514 : Chain :=
  ⟨⟨17278435090, 38654705664⟩, 32, [], 32⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17278435090 38654705664 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 234466 (mod 524288): B = 17286766354 (mod 38654705664), clock 32, endpoint 1559324441 + 3486784401 z. -/
def route1515 : Chain :=
  ⟨⟨17286766354, 38654705664⟩, 32, [], 32⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17286766354 38654705664 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 234525 (mod 524288): B = 17291116306 (mod 38654705664), clock 32, endpoint 1559716823 + 3486784401 z. -/
def route1516 : Chain :=
  ⟨⟨17291116306, 38654705664⟩, 32, [], 32⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17291116306 38654705664 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 234696 (mod 524288): B = 17303723794 (mod 38654705664), clock 32, endpoint 1560854063 + 3486784401 z. -/
def route1517 : Chain :=
  ⟨⟨17303723794, 38654705664⟩, 32, [], 32⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17303723794 38654705664 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 235200 (mod 524288): B = 17340882706 (mod 38654705664), clock 32, endpoint 173800658 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨17340882706, 38654705664⟩, 32, [], 32⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17340882706 38654705664 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 235256 (mod 524288): B = 17345011474 (mod 38654705664), clock 32, endpoint 521526116 + 1162261467 z. -/
def route1519 : Chain :=
  ⟨⟨17345011474, 38654705664⟩, 32, [], 32⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17345011474 38654705664 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 235456 (mod 524288): B = 17359757074 (mod 38654705664), clock 32, endpoint 4697725349 + 10460353203 z. -/
def route1520 : Chain :=
  ⟨⟨17359757074, 38654705664⟩, 32, [], 32⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17359757074 38654705664 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 235543 (mod 524288): B = 17366171410 (mod 38654705664), clock 32, endpoint 1566487046 + 3486784401 z. -/
def route1521 : Chain :=
  ⟨⟨17366171410, 38654705664⟩, 32, [], 32⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17366171410 38654705664 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 235792 (mod 524288): B = 17384529682 (mod 38654705664), clock 32, endpoint 522714341 + 1162261467 z. -/
def route1522 : Chain :=
  ⟨⟨17384529682, 38654705664⟩, 32, [], 32⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17384529682 38654705664 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 235984 (mod 524288): B = 17398685458 (mod 38654705664), clock 32, endpoint 1569419921 + 3486784401 z. -/
def route1523 : Chain :=
  ⟨⟨17398685458, 38654705664⟩, 32, [], 32⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17398685458 38654705664 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 236144 (mod 524288): B = 17410481938 (mod 38654705664), clock 32, endpoint 523494668 + 1162261467 z. -/
def route1524 : Chain :=
  ⟨⟨17410481938, 38654705664⟩, 32, [], 32⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17410481938 38654705664 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 236163 (mod 524288): B = 17411882770 (mod 38654705664), clock 32, endpoint 523536788 + 1162261467 z. -/
def route1525 : Chain :=
  ⟨⟨17411882770, 38654705664⟩, 32, [], 32⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17411882770 38654705664 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 236205 (mod 524288): B = 17414979346 (mod 38654705664), clock 32, endpoint 1570889684 + 3486784401 z. -/
def route1526 : Chain :=
  ⟨⟨17414979346, 38654705664⟩, 32, [], 32⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17414979346 38654705664 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 236284 (mod 524288): B = 17420803858 (mod 38654705664), clock 32, endpoint 174601676 + 387420489 z. -/
def route1527 : Chain :=
  ⟨⟨17420803858, 38654705664⟩, 32, [], 32⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17420803858 38654705664 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 236303 (mod 524288): B = 17422204690 (mod 38654705664), clock 32, endpoint 174615716 + 387420489 z. -/
def route1528 : Chain :=
  ⟨⟨17422204690, 38654705664⟩, 32, [], 32⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17422204690 38654705664 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 236516 (mod 524288): B = 17437908754 (mod 38654705664), clock 32, endpoint 58257704 + 129140163 z. -/
def route1529 : Chain :=
  ⟨⟨17437908754, 38654705664⟩, 32, [], 32⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17437908754 38654705664 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 236668 (mod 524288): B = 17449115410 (mod 38654705664), clock 32, endpoint 58295144 + 129140163 z. -/
def route1530 : Chain :=
  ⟨⟨17449115410, 38654705664⟩, 32, [], 32⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17449115410 38654705664 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 237255 (mod 524288): B = 17492393746 (mod 38654705664), clock 32, endpoint 175319192 + 387420489 z. -/
def route1531 : Chain :=
  ⟨⟨17492393746, 38654705664⟩, 32, [], 32⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17492393746 38654705664 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 237370 (mod 524288): B = 17500872466 (mod 38654705664), clock 32, endpoint 14207737790 + 31381059609 z. -/
def route1532 : Chain :=
  ⟨⟨17500872466, 38654705664⟩, 32, [], 32⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17500872466 38654705664 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 237541 (mod 524288): B = 17513479954 (mod 38654705664), clock 32, endpoint 1579774772 + 3486784401 z. -/
def route1533 : Chain :=
  ⟨⟨17513479954, 38654705664⟩, 32, [], 32⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17513479954 38654705664 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 238297 (mod 524288): B = 17569218322 (mod 38654705664), clock 32, endpoint 528267521 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨17569218322, 38654705664⟩, 32, [], 32⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17569218322 38654705664 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 238445 (mod 524288): B = 17580130066 (mod 38654705664), clock 32, endpoint 1585786835 + 3486784401 z. -/
def route1535 : Chain :=
  ⟨⟨17580130066, 38654705664⟩, 32, [], 32⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17580130066 38654705664 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 238648 (mod 524288): B = 17595096850 (mod 38654705664), clock 32, endpoint 1587136889 + 3486784401 z. -/
def route1536 : Chain :=
  ⟨⟨17595096850, 38654705664⟩, 32, [], 32⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17595096850 38654705664 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 238654 (mod 524288): B = 17595539218 (mod 38654705664), clock 32, endpoint 1587176795 + 3486784401 z. -/
def route1537 : Chain :=
  ⟨⟨17595539218, 38654705664⟩, 32, [], 32⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17595539218 38654705664 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 238789 (mod 524288): B = 17605492498 (mod 38654705664), clock 32, endpoint 529358204 + 1162261467 z. -/
def route1538 : Chain :=
  ⟨⟨17605492498, 38654705664⟩, 32, [], 32⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17605492498 38654705664 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 239272 (mod 524288): B = 17641103122 (mod 38654705664), clock 32, endpoint 176809646 + 387420489 z. -/
def route1539 : Chain :=
  ⟨⟨17641103122, 38654705664⟩, 32, [], 32⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17641103122 38654705664 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 239325 (mod 524288): B = 17645010706 (mod 38654705664), clock 32, endpoint 530546429 + 1162261467 z. -/
def route1540 : Chain :=
  ⟨⟨17645010706, 38654705664⟩, 32, [], 32⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17645010706 38654705664 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 239501 (mod 524288): B = 17657986834 (mod 38654705664), clock 32, endpoint 1592809778 + 3486784401 z. -/
def route1541 : Chain :=
  ⟨⟨17657986834, 38654705664⟩, 32, [], 32⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17657986834 38654705664 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 239520 (mod 524288): B = 17659387666 (mod 38654705664), clock 32, endpoint 1592936138 + 3486784401 z. -/
def route1542 : Chain :=
  ⟨⟨17659387666, 38654705664⟩, 32, [], 32⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17659387666 38654705664 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 239563 (mod 524288): B = 17662557970 (mod 38654705664), clock 32, endpoint 4779666326 + 10460353203 z. -/
def route1543 : Chain :=
  ⟨⟨17662557970, 38654705664⟩, 32, [], 32⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17662557970 38654705664 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 239684 (mod 524288): B = 17671479058 (mod 38654705664), clock 32, endpoint 59038031 + 129140163 z. -/
def route1544 : Chain :=
  ⟨⟨17671479058, 38654705664⟩, 32, [], 32⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17671479058 38654705664 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 239786 (mod 524288): B = 17678999314 (mod 38654705664), clock 32, endpoint 1594705178 + 3486784401 z. -/
def route1545 : Chain :=
  ⟨⟨17678999314, 38654705664⟩, 32, [], 32⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17678999314 38654705664 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 239881 (mod 524288): B = 17686003474 (mod 38654705664), clock 32, endpoint 177259664 + 387420489 z. -/
def route1546 : Chain :=
  ⟨⟨17686003474, 38654705664⟩, 32, [], 32⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17686003474 38654705664 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 240103 (mod 524288): B = 17702371090 (mod 38654705664), clock 32, endpoint 19713746 + 43046721 z. -/
def route1547 : Chain :=
  ⟨⟨17702371090, 38654705664⟩, 32, [], 32⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17702371090 38654705664 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 240204 (mod 524288): B = 17709817618 (mod 38654705664), clock 32, endpoint 177498344 + 387420489 z. -/
def route1548 : Chain :=
  ⟨⟨17709817618, 38654705664⟩, 32, [], 32⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17709817618 38654705664 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 240252 (mod 524288): B = 17713356562 (mod 38654705664), clock 32, endpoint 177533813 + 387420489 z. -/
def route1549 : Chain :=
  ⟨⟨17713356562, 38654705664⟩, 32, [], 32⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17713356562 38654705664 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 240417 (mod 524288): B = 17725521682 (mod 38654705664), clock 32, endpoint 59218580 + 129140163 z. -/
def route1550 : Chain :=
  ⟨⟨17725521682, 38654705664⟩, 32, [], 32⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17725521682 38654705664 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 240455 (mod 524288): B = 17728323346 (mod 38654705664), clock 32, endpoint 59227940 + 129140163 z. -/
def route1551 : Chain :=
  ⟨⟨17728323346, 38654705664⟩, 32, [], 32⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17728323346 38654705664 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 240714 (mod 524288): B = 17747418898 (mod 38654705664), clock 32, endpoint 533625617 + 1162261467 z. -/
def route1552 : Chain :=
  ⟨⟨17747418898, 38654705664⟩, 32, [], 32⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17747418898 38654705664 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 240752 (mod 524288): B = 17750220562 (mod 38654705664), clock 32, endpoint 533709857 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨17750220562, 38654705664⟩, 32, [], 32⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17750220562 38654705664 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 240941 (mod 524288): B = 17764155154 (mod 38654705664), clock 32, endpoint 1602386516 + 3486784401 z. -/
def route1554 : Chain :=
  ⟨⟨17764155154, 38654705664⟩, 32, [], 32⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17764155154 38654705664 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 241123 (mod 524288): B = 17777573650 (mod 38654705664), clock 32, endpoint 534532304 + 1162261467 z. -/
def route1555 : Chain :=
  ⟨⟨17777573650, 38654705664⟩, 32, [], 32⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17777573650 38654705664 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 241213 (mod 524288): B = 17784209170 (mod 38654705664), clock 32, endpoint 178243940 + 387420489 z. -/
def route1556 : Chain :=
  ⟨⟨17784209170, 38654705664⟩, 32, [], 32⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17784209170 38654705664 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 241251 (mod 524288): B = 17787010834 (mod 38654705664), clock 32, endpoint 178272020 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨17787010834, 38654705664⟩, 32, [], 32⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17787010834 38654705664 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 241274 (mod 524288): B = 17788706578 (mod 38654705664), clock 32, endpoint 1604601137 + 3486784401 z. -/
def route1558 : Chain :=
  ⟨⟨17788706578, 38654705664⟩, 32, [], 32⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17788706578 38654705664 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 241467 (mod 524288): B = 17802936082 (mod 38654705664), clock 32, endpoint 4817654057 + 10460353203 z. -/
def route1559 : Chain :=
  ⟨⟨17802936082, 38654705664⟩, 32, [], 32⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17802936082 38654705664 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 241484 (mod 524288): B = 17804189458 (mod 38654705664), clock 32, endpoint 535332584 + 1162261467 z. -/
def route1560 : Chain :=
  ⟨⟨17804189458, 38654705664⟩, 32, [], 32⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17804189458 38654705664 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 242269 (mod 524288): B = 17862065938 (mod 38654705664), clock 32, endpoint 179024267 + 387420489 z. -/
def route1561 : Chain :=
  ⟨⟨17862065938, 38654705664⟩, 32, [], 32⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17862065938 38654705664 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 243173 (mod 524288): B = 17928716050 (mod 38654705664), clock 32, endpoint 179692274 + 387420489 z. -/
def route1562 : Chain :=
  ⟨⟨17928716050, 38654705664⟩, 32, [], 32⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17928716050 38654705664 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 243230 (mod 524288): B = 17932918546 (mod 38654705664), clock 32, endpoint 179734394 + 387420489 z. -/
def route1563 : Chain :=
  ⟨⟨17932918546, 38654705664⟩, 32, [], 32⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17932918546 38654705664 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 243249 (mod 524288): B = 17934319378 (mod 38654705664), clock 32, endpoint 179748434 + 387420489 z. -/
def route1564 : Chain :=
  ⟨⟨17934319378, 38654705664⟩, 32, [], 32⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17934319378 38654705664 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 243253 (mod 524288): B = 17934614290 (mod 38654705664), clock 32, endpoint 1617762503 + 3486784401 z. -/
def route1565 : Chain :=
  ⟨⟨17934614290, 38654705664⟩, 32, [], 32⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17934614290 38654705664 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 243402 (mod 524288): B = 17945599762 (mod 38654705664), clock 32, endpoint 14568780872 + 31381059609 z. -/
def route1566 : Chain :=
  ⟨⟨17945599762, 38654705664⟩, 32, [], 32⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17945599762 38654705664 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 243463 (mod 524288): B = 17950097170 (mod 38654705664), clock 32, endpoint 539719706 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨17950097170, 38654705664⟩, 32, [], 32⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17950097170 38654705664 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 243471 (mod 524288): B = 17950686994 (mod 38654705664), clock 32, endpoint 59970827 + 129140163 z. -/
def route1568 : Chain :=
  ⟨⟨17950686994, 38654705664⟩, 32, [], 32⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17950686994 38654705664 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 243737 (mod 524288): B = 17970298642 (mod 38654705664), clock 32, endpoint 60036347 + 129140163 z. -/
def route1569 : Chain :=
  ⟨⟨17970298642, 38654705664⟩, 32, [], 32⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17970298642 38654705664 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 244143 (mod 524288): B = 18000232210 (mod 38654705664), clock 32, endpoint 180409052 + 387420489 z. -/
def route1570 : Chain :=
  ⟨⟨18000232210, 38654705664⟩, 32, [], 32⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18000232210 38654705664 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 244234 (mod 524288): B = 18006941458 (mod 38654705664), clock 32, endpoint 541428887 + 1162261467 z. -/
def route1571 : Chain :=
  ⟨⟨18006941458, 38654705664⟩, 32, [], 32⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18006941458 38654705664 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 244267 (mod 524288): B = 18009374482 (mod 38654705664), clock 32, endpoint 180500681 + 387420489 z. -/
def route1572 : Chain :=
  ⟨⟨18009374482, 38654705664⟩, 32, [], 32⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18009374482 38654705664 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 244305 (mod 524288): B = 18012176146 (mod 38654705664), clock 32, endpoint 180528761 + 387420489 z. -/
def route1573 : Chain :=
  ⟨⟨18012176146, 38654705664⟩, 32, [], 32⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18012176146 38654705664 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 244413 (mod 524288): B = 18020138770 (mod 38654705664), clock 32, endpoint 60202856 + 129140163 z. -/
def route1574 : Chain :=
  ⟨⟨18020138770, 38654705664⟩, 32, [], 32⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18020138770 38654705664 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 244418 (mod 524288): B = 18020507410 (mod 38654705664), clock 32, endpoint 1625510351 + 3486784401 z. -/
def route1575 : Chain :=
  ⟨⟨18020507410, 38654705664⟩, 32, [], 32⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18020507410 38654705664 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 244424 (mod 524288): B = 18020949778 (mod 38654705664), clock 32, endpoint 541850087 + 1162261467 z. -/
def route1576 : Chain :=
  ⟨⟨18020949778, 38654705664⟩, 32, [], 32⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18020949778 38654705664 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 244496 (mod 524288): B = 18026258194 (mod 38654705664), clock 32, endpoint 1626029093 + 3486784401 z. -/
def route1577 : Chain :=
  ⟨⟨18026258194, 38654705664⟩, 32, [], 32⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18026258194 38654705664 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 244800 (mod 524288): B = 18048671506 (mod 38654705664), clock 32, endpoint 180894539 + 387420489 z. -/
def route1578 : Chain :=
  ⟨⟨18048671506, 38654705664⟩, 32, [], 32⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18048671506 38654705664 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 244952 (mod 524288): B = 18059878162 (mod 38654705664), clock 32, endpoint 181006859 + 387420489 z. -/
def route1579 : Chain :=
  ⟨⟨18059878162, 38654705664⟩, 32, [], 32⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18059878162 38654705664 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 245097 (mod 524288): B = 18070568722 (mod 38654705664), clock 32, endpoint 543342017 + 1162261467 z. -/
def route1580 : Chain :=
  ⟨⟨18070568722, 38654705664⟩, 32, [], 32⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18070568722 38654705664 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 245228 (mod 524288): B = 18080227090 (mod 38654705664), clock 32, endpoint 181210808 + 387420489 z. -/
def route1581 : Chain :=
  ⟨⟨18080227090, 38654705664⟩, 32, [], 32⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18080227090 38654705664 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 245289 (mod 524288): B = 18084724498 (mod 38654705664), clock 32, endpoint 1631302949 + 3486784401 z. -/
def route1582 : Chain :=
  ⟨⟨18084724498, 38654705664⟩, 32, [], 32⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18084724498 38654705664 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 245446 (mod 524288): B = 18096299794 (mod 38654705664), clock 32, endpoint 181371899 + 387420489 z. -/
def route1583 : Chain :=
  ⟨⟨18096299794, 38654705664⟩, 32, [], 32⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18096299794 38654705664 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 245457 (mod 524288): B = 18097110802 (mod 38654705664), clock 32, endpoint 1632420236 + 3486784401 z. -/
def route1584 : Chain :=
  ⟨⟨18097110802, 38654705664⟩, 32, [], 32⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18097110802 38654705664 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 245495 (mod 524288): B = 18099912466 (mod 38654705664), clock 32, endpoint 1632672956 + 3486784401 z. -/
def route1585 : Chain :=
  ⟨⟨18099912466, 38654705664⟩, 32, [], 32⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18099912466 38654705664 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 245584 (mod 524288): B = 18106474258 (mod 38654705664), clock 32, endpoint 1633264850 + 3486784401 z. -/
def route1586 : Chain :=
  ⟨⟨18106474258, 38654705664⟩, 32, [], 32⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18106474258 38654705664 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 245744 (mod 524288): B = 18118270738 (mod 38654705664), clock 32, endpoint 544776311 + 1162261467 z. -/
def route1587 : Chain :=
  ⟨⟨18118270738, 38654705664⟩, 32, [], 32⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18118270738 38654705664 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 246061 (mod 524288): B = 18141642514 (mod 38654705664), clock 32, endpoint 545479049 + 1162261467 z. -/
def route1588 : Chain :=
  ⟨⟨18141642514, 38654705664⟩, 32, [], 32⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18141642514 38654705664 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 246227 (mod 524288): B = 18153881362 (mod 38654705664), clock 32, endpoint 181949015 + 387420489 z. -/
def route1589 : Chain :=
  ⟨⟨18153881362, 38654705664⟩, 32, [], 32⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18153881362 38654705664 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 246563 (mod 524288): B = 18178653970 (mod 38654705664), clock 32, endpoint 60732434 + 129140163 z. -/
def route1590 : Chain :=
  ⟨⟨18178653970, 38654705664⟩, 32, [], 32⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18178653970 38654705664 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 246817 (mod 524288): B = 18197380882 (mod 38654705664), clock 32, endpoint 182384993 + 387420489 z. -/
def route1591 : Chain :=
  ⟨⟨18197380882, 38654705664⟩, 32, [], 32⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18197380882 38654705664 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 247083 (mod 524288): B = 18216992530 (mod 38654705664), clock 32, endpoint 182581553 + 387420489 z. -/
def route1592 : Chain :=
  ⟨⟨18216992530, 38654705664⟩, 32, [], 32⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18216992530 38654705664 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 247216 (mod 524288): B = 18226798354 (mod 38654705664), clock 32, endpoint 182679833 + 387420489 z. -/
def route1593 : Chain :=
  ⟨⟨18226798354, 38654705664⟩, 32, [], 32⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18226798354 38654705664 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 247421 (mod 524288): B = 18241912594 (mod 38654705664), clock 32, endpoint 548493950 + 1162261467 z. -/
def route1594 : Chain :=
  ⟨⟨18241912594, 38654705664⟩, 32, [], 32⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18241912594 38654705664 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 247524 (mod 524288): B = 18249506578 (mod 38654705664), clock 32, endpoint 60969143 + 129140163 z. -/
def route1595 : Chain :=
  ⟨⟨18249506578, 38654705664⟩, 32, [], 32⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18249506578 38654705664 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 248094 (mod 524288): B = 18291531538 (mod 38654705664), clock 32, endpoint 549985880 + 1162261467 z. -/
def route1596 : Chain :=
  ⟨⟨18291531538, 38654705664⟩, 32, [], 32⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18291531538 38654705664 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 248177 (mod 524288): B = 18297650962 (mod 38654705664), clock 32, endpoint 183389960 + 387420489 z. -/
def route1597 : Chain :=
  ⟨⟨18297650962, 38654705664⟩, 32, [], 32⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18297650962 38654705664 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 248263 (mod 524288): B = 18303991570 (mod 38654705664), clock 32, endpoint 183453509 + 387420489 z. -/
def route1598 : Chain :=
  ⟨⟨18303991570, 38654705664⟩, 32, [], 32⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18303991570 38654705664 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 248382 (mod 524288): B = 18312765202 (mod 38654705664), clock 32, endpoint 550624331 + 1162261467 z. -/
def route1599 : Chain :=
  ⟨⟨18312765202, 38654705664⟩, 32, [], 32⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18312765202 38654705664 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 248435 (mod 524288): B = 18316672786 (mod 38654705664), clock 32, endpoint 14870029187 + 31381059609 z. -/
def route1600 : Chain :=
  ⟨⟨18316672786, 38654705664⟩, 32, [], 32⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18316672786 38654705664 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 248671 (mod 524288): B = 18334072594 (mod 38654705664), clock 32, endpoint 183755000 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨18334072594, 38654705664⟩, 32, [], 32⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18334072594 38654705664 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 248725 (mod 524288): B = 18338053906 (mod 38654705664), clock 32, endpoint 551384705 + 1162261467 z. -/
def route1602 : Chain :=
  ⟨⟨18338053906, 38654705664⟩, 32, [], 32⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18338053906 38654705664 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 248802 (mod 524288): B = 18343730962 (mod 38654705664), clock 32, endpoint 1654666202 + 3486784401 z. -/
def route1603 : Chain :=
  ⟨⟨18343730962, 38654705664⟩, 32, [], 32⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18343730962 38654705664 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 249339 (mod 524288): B = 18383322898 (mod 38654705664), clock 32, endpoint 14924137754 + 31381059609 z. -/
def route1604 : Chain :=
  ⟨⟨18383322898, 38654705664⟩, 32, [], 32⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18383322898 38654705664 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 249503 (mod 524288): B = 18395414290 (mod 38654705664), clock 32, endpoint 61456601 + 129140163 z. -/
def route1605 : Chain :=
  ⟨⟨18395414290, 38654705664⟩, 32, [], 32⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18395414290 38654705664 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 249617 (mod 524288): B = 18403819282 (mod 38654705664), clock 32, endpoint 61484681 + 129140163 z. -/
def route1606 : Chain :=
  ⟨⟨18403819282, 38654705664⟩, 32, [], 32⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18403819282 38654705664 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 249788 (mod 524288): B = 18416426770 (mod 38654705664), clock 32, endpoint 61526801 + 129140163 z. -/
def route1607 : Chain :=
  ⟨⟨18416426770, 38654705664⟩, 32, [], 32⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18416426770 38654705664 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 250067 (mod 524288): B = 18436996882 (mod 38654705664), clock 32, endpoint 1663079102 + 3486784401 z. -/
def route1608 : Chain :=
  ⟨⟨18436996882, 38654705664⟩, 32, [], 32⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18436996882 38654705664 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 250099 (mod 524288): B = 18439356178 (mod 38654705664), clock 32, endpoint 184810214 + 387420489 z. -/
def route1609 : Chain :=
  ⟨⟨18439356178, 38654705664⟩, 32, [], 32⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18439356178 38654705664 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 250128 (mod 524288): B = 18441494290 (mod 38654705664), clock 32, endpoint 184831643 + 387420489 z. -/
def route1610 : Chain :=
  ⟨⟨18441494290, 38654705664⟩, 32, [], 32⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18441494290 38654705664 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 250147 (mod 524288): B = 18442895122 (mod 38654705664), clock 32, endpoint 184845683 + 387420489 z. -/
def route1611 : Chain :=
  ⟨⟨18442895122, 38654705664⟩, 32, [], 32⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18442895122 38654705664 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 250585 (mod 524288): B = 18475187986 (mod 38654705664), clock 32, endpoint 1666524071 + 3486784401 z. -/
def route1612 : Chain :=
  ⟨⟨18475187986, 38654705664⟩, 32, [], 32⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18475187986 38654705664 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 250587 (mod 524288): B = 18475335442 (mod 38654705664), clock 32, endpoint 4999612106 + 10460353203 z. -/
def route1613 : Chain :=
  ⟨⟨18475335442, 38654705664⟩, 32, [], 32⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18475335442 38654705664 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 250923 (mod 524288): B = 18500108050 (mod 38654705664), clock 32, endpoint 5006315828 + 10460353203 z. -/
def route1614 : Chain :=
  ⟨⟨18500108050, 38654705664⟩, 32, [], 32⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18500108050 38654705664 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 251072 (mod 524288): B = 18511093522 (mod 38654705664), clock 32, endpoint 556587623 + 1162261467 z. -/
def route1615 : Chain :=
  ⟨⟨18511093522, 38654705664⟩, 32, [], 32⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18511093522 38654705664 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 251091 (mod 524288): B = 18512494354 (mod 38654705664), clock 32, endpoint 556629743 + 1162261467 z. -/
def route1616 : Chain :=
  ⟨⟨18512494354, 38654705664⟩, 32, [], 32⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18512494354 38654705664 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 251379 (mod 524288): B = 18533728018 (mod 38654705664), clock 32, endpoint 557268194 + 1162261467 z. -/
def route1617 : Chain :=
  ⟨⟨18533728018, 38654705664⟩, 32, [], 32⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18533728018 38654705664 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 251589 (mod 524288): B = 18549210898 (mod 38654705664), clock 32, endpoint 557733728 + 1162261467 z. -/
def route1618 : Chain :=
  ⟨⟨18549210898, 38654705664⟩, 32, [], 32⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18549210898 38654705664 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 251741 (mod 524288): B = 18560417554 (mod 38654705664), clock 32, endpoint 558070688 + 1162261467 z. -/
def route1619 : Chain :=
  ⟨⟨18560417554, 38654705664⟩, 32, [], 32⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18560417554 38654705664 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 251812 (mod 524288): B = 18565652242 (mod 38654705664), clock 32, endpoint 186076028 + 387420489 z. -/
def route1620 : Chain :=
  ⟨⟨18565652242, 38654705664⟩, 32, [], 32⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18565652242 38654705664 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 252078 (mod 524288): B = 18585263890 (mod 38654705664), clock 32, endpoint 186272588 + 387420489 z. -/
def route1621 : Chain :=
  ⟨⟨18585263890, 38654705664⟩, 32, [], 32⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18585263890 38654705664 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 252169 (mod 524288): B = 18591973138 (mod 38654705664), clock 32, endpoint 559019495 + 1162261467 z. -/
def route1622 : Chain :=
  ⟨⟨18591973138, 38654705664⟩, 32, [], 32⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18591973138 38654705664 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 252185 (mod 524288): B = 18593152786 (mod 38654705664), clock 32, endpoint 62117219 + 129140163 z. -/
def route1623 : Chain :=
  ⟨⟨18593152786, 38654705664⟩, 32, [], 32⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18593152786 38654705664 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 252221 (mod 524288): B = 18595806994 (mod 38654705664), clock 32, endpoint 186378257 + 387420489 z. -/
def route1624 : Chain :=
  ⟨⟨18595806994, 38654705664⟩, 32, [], 32⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18595806994 38654705664 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 252474 (mod 524288): B = 18614460178 (mod 38654705664), clock 32, endpoint 5037260663 + 10460353203 z. -/
def route1625 : Chain :=
  ⟨⟨18614460178, 38654705664⟩, 32, [], 32⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18614460178 38654705664 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 252511 (mod 524288): B = 18617188114 (mod 38654705664), clock 32, endpoint 559777655 + 1162261467 z. -/
def route1626 : Chain :=
  ⟨⟨18617188114, 38654705664⟩, 32, [], 32⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18617188114 38654705664 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 252702 (mod 524288): B = 18631270162 (mod 38654705664), clock 32, endpoint 560201069 + 1162261467 z. -/
def route1627 : Chain :=
  ⟨⟨18631270162, 38654705664⟩, 32, [], 32⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18631270162 38654705664 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 253153 (mod 524288): B = 18664521490 (mod 38654705664), clock 32, endpoint 187066955 + 387420489 z. -/
def route1628 : Chain :=
  ⟨⟨18664521490, 38654705664⟩, 32, [], 32⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18664521490 38654705664 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 253244 (mod 524288): B = 18671230738 (mod 38654705664), clock 32, endpoint 561402596 + 1162261467 z. -/
def route1629 : Chain :=
  ⟨⟨18671230738, 38654705664⟩, 32, [], 32⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18671230738 38654705664 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 253537 (mod 524288): B = 18692833042 (mod 38654705664), clock 32, endpoint 62450237 + 129140163 z. -/
def route1630 : Chain :=
  ⟨⟨18692833042, 38654705664⟩, 32, [], 32⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18692833042 38654705664 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 253538 (mod 524288): B = 18692906770 (mod 38654705664), clock 32, endpoint 1686163034 + 3486784401 z. -/
def route1631 : Chain :=
  ⟨⟨18692906770, 38654705664⟩, 32, [], 32⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18692906770 38654705664 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 253572 (mod 524288): B = 18695413522 (mod 38654705664), clock 32, endpoint 187376573 + 387420489 z. -/
def route1632 : Chain :=
  ⟨⟨18695413522, 38654705664⟩, 32, [], 32⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18695413522 38654705664 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 253717 (mod 524288): B = 18706104082 (mod 38654705664), clock 32, endpoint 562451159 + 1162261467 z. -/
def route1633 : Chain :=
  ⟨⟨18706104082, 38654705664⟩, 32, [], 32⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18706104082 38654705664 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 253720 (mod 524288): B = 18706325266 (mod 38654705664), clock 32, endpoint 562457810 + 1162261467 z. -/
def route1634 : Chain :=
  ⟨⟨18706325266, 38654705664⟩, 32, [], 32⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18706325266 38654705664 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 253890 (mod 524288): B = 18718859026 (mod 38654705664), clock 32, endpoint 1688504015 + 3486784401 z. -/
def route1635 : Chain :=
  ⟨⟨18718859026, 38654705664⟩, 32, [], 32⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18718859026 38654705664 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 254107 (mod 524288): B = 18734858002 (mod 38654705664), clock 32, endpoint 5069841527 + 10460353203 z. -/
def route1636 : Chain :=
  ⟨⟨18734858002, 38654705664⟩, 32, [], 32⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18734858002 38654705664 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 254200 (mod 524288): B = 18741714706 (mod 38654705664), clock 32, endpoint 187840631 + 387420489 z. -/
def route1637 : Chain :=
  ⟨⟨18741714706, 38654705664⟩, 32, [], 32⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18741714706 38654705664 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 254277 (mod 524288): B = 18747391762 (mod 38654705664), clock 32, endpoint 15219699869 + 31381059609 z. -/
def route1638 : Chain :=
  ⟨⟨18747391762, 38654705664⟩, 32, [], 32⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18747391762 38654705664 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 254315 (mod 524288): B = 18750193426 (mod 38654705664), clock 32, endpoint 15221974349 + 31381059609 z. -/
def route1639 : Chain :=
  ⟨⟨18750193426, 38654705664⟩, 32, [], 32⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18750193426 38654705664 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 254429 (mod 524288): B = 18758598418 (mod 38654705664), clock 32, endpoint 1692088643 + 3486784401 z. -/
def route1640 : Chain :=
  ⟨⟨18758598418, 38654705664⟩, 32, [], 32⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18758598418 38654705664 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 254448 (mod 524288): B = 18759999250 (mod 38654705664), clock 32, endpoint 1692215003 + 3486784401 z. -/
def route1641 : Chain :=
  ⟨⟨18759999250, 38654705664⟩, 32, [], 32⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18759999250 38654705664 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 254536 (mod 524288): B = 18766487314 (mod 38654705664), clock 32, endpoint 62696306 + 129140163 z. -/
def route1642 : Chain :=
  ⟨⟨18766487314, 38654705664⟩, 32, [], 32⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18766487314 38654705664 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 254881 (mod 524288): B = 18791923474 (mod 38654705664), clock 32, endpoint 5085284024 + 10460353203 z. -/
def route1643 : Chain :=
  ⟨⟨18791923474, 38654705664⟩, 32, [], 32⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18791923474 38654705664 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 255030 (mod 524288): B = 18802908946 (mod 38654705664), clock 32, endpoint 565361867 + 1162261467 z. -/
def route1644 : Chain :=
  ⟨⟨18802908946, 38654705664⟩, 32, [], 32⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18802908946 38654705664 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 255087 (mod 524288): B = 18807111442 (mod 38654705664), clock 32, endpoint 565488227 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨18807111442, 38654705664⟩, 32, [], 32⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18807111442 38654705664 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 255345 (mod 524288): B = 18826133266 (mod 38654705664), clock 32, endpoint 62895575 + 129140163 z. -/
def route1646 : Chain :=
  ⟨⟨18826133266, 38654705664⟩, 32, [], 32⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18826133266 38654705664 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 255387 (mod 524288): B = 18829229842 (mod 38654705664), clock 32, endpoint 45858415484 + 94143178827 z. -/
def route1647 : Chain :=
  ⟨⟨18829229842, 38654705664⟩, 32, [], 32⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18829229842 38654705664 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 255466 (mod 524288): B = 18835054354 (mod 38654705664), clock 32, endpoint 1698985226 + 3486784401 z. -/
def route1648 : Chain :=
  ⟨⟨18835054354, 38654705664⟩, 32, [], 32⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18835054354 38654705664 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 255680 (mod 524288): B = 18850832146 (mod 38654705664), clock 32, endpoint 566802812 + 1162261467 z. -/
def route1649 : Chain :=
  ⟨⟨18850832146, 38654705664⟩, 32, [], 32⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18850832146 38654705664 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 255715 (mod 524288): B = 18853412626 (mod 38654705664), clock 32, endpoint 566880401 + 1162261467 z. -/
def route1650 : Chain :=
  ⟨⟨18853412626, 38654705664⟩, 32, [], 32⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18853412626 38654705664 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 255734 (mod 524288): B = 18854813458 (mod 38654705664), clock 32, endpoint 566922521 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨18854813458, 38654705664⟩, 32, [], 32⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18854813458 38654705664 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 255888 (mod 524288): B = 18866167570 (mod 38654705664), clock 32, endpoint 1701791741 + 3486784401 z. -/
def route1652 : Chain :=
  ⟨⟨18866167570, 38654705664⟩, 32, [], 32⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18866167570 38654705664 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 256029 (mod 524288): B = 18876563218 (mod 38654705664), clock 32, endpoint 567576488 + 1162261467 z. -/
def route1653 : Chain :=
  ⟨⟨18876563218, 38654705664⟩, 32, [], 32⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18876563218 38654705664 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 256122 (mod 524288): B = 18883419922 (mod 38654705664), clock 32, endpoint 189260885 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨18883419922, 38654705664⟩, 32, [], 32⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18883419922 38654705664 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 256465 (mod 524288): B = 18908708626 (mod 38654705664), clock 32, endpoint 1705629089 + 3486784401 z. -/
def route1655 : Chain :=
  ⟨⟨18908708626, 38654705664⟩, 32, [], 32⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18908708626 38654705664 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 256522 (mod 524288): B = 18912911122 (mod 38654705664), clock 32, endpoint 1706008169 + 3486784401 z. -/
def route1656 : Chain :=
  ⟨⟨18912911122, 38654705664⟩, 32, [], 32⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18912911122 38654705664 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 256617 (mod 524288): B = 18919915282 (mod 38654705664), clock 32, endpoint 5119919894 + 10460353203 z. -/
def route1657 : Chain :=
  ⟨⟨18919915282, 38654705664⟩, 32, [], 32⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18919915282 38654705664 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 256698 (mod 524288): B = 18925887250 (mod 38654705664), clock 32, endpoint 569059553 + 1162261467 z. -/
def route1658 : Chain :=
  ⟨⟨18925887250, 38654705664⟩, 32, [], 32⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18925887250 38654705664 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 256722 (mod 524288): B = 18927656722 (mod 38654705664), clock 32, endpoint 1707338270 + 3486784401 z. -/
def route1659 : Chain :=
  ⟨⟨18927656722, 38654705664⟩, 32, [], 32⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18927656722 38654705664 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 257047 (mod 524288): B = 18951618322 (mod 38654705664), clock 32, endpoint 569833229 + 1162261467 z. -/
def route1660 : Chain :=
  ⟨⟨18951618322, 38654705664⟩, 32, [], 32⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18951618322 38654705664 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 257051 (mod 524288): B = 18951913234 (mod 38654705664), clock 32, endpoint 15385736585 + 31381059609 z. -/
def route1661 : Chain :=
  ⟨⟨18951913234, 38654705664⟩, 32, [], 32⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18951913234 38654705664 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 257159 (mod 524288): B = 18959875858 (mod 38654705664), clock 32, endpoint 190027172 + 387420489 z. -/
def route1662 : Chain :=
  ⟨⟨18959875858, 38654705664⟩, 32, [], 32⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18959875858 38654705664 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 257316 (mod 524288): B = 18971451154 (mod 38654705664), clock 32, endpoint 570429560 + 1162261467 z. -/
def route1663 : Chain :=
  ⟨⟨18971451154, 38654705664⟩, 32, [], 32⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18971451154 38654705664 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 257445 (mod 524288): B = 18980962066 (mod 38654705664), clock 32, endpoint 1712146592 + 3486784401 z. -/
def route1664 : Chain :=
  ⟨⟨18980962066, 38654705664⟩, 32, [], 32⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18980962066 38654705664 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 258181 (mod 524288): B = 19035225874 (mod 38654705664), clock 32, endpoint 1717041368 + 3486784401 z. -/
def route1665 : Chain :=
  ⟨⟨19035225874, 38654705664⟩, 32, [], 32⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19035225874 38654705664 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 258452 (mod 524288): B = 19055206162 (mod 38654705664), clock 32, endpoint 190982630 + 387420489 z. -/
def route1666 : Chain :=
  ⟨⟨19055206162, 38654705664⟩, 32, [], 32⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19055206162 38654705664 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 258494 (mod 524288): B = 19058302738 (mod 38654705664), clock 32, endpoint 63671222 + 129140163 z. -/
def route1667 : Chain :=
  ⟨⟨19058302738, 38654705664⟩, 32, [], 32⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19058302738 38654705664 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 258754 (mod 524288): B = 19077472018 (mod 38654705664), clock 32, endpoint 1720852112 + 3486784401 z. -/
def route1668 : Chain :=
  ⟨⟨19077472018, 38654705664⟩, 32, [], 32⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19077472018 38654705664 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 258874 (mod 524288): B = 19086319378 (mod 38654705664), clock 32, endpoint 5164950521 + 10460353203 z. -/
def route1669 : Chain :=
  ⟨⟨19086319378, 38654705664⟩, 32, [], 32⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19086319378 38654705664 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 258953 (mod 524288): B = 19092143890 (mod 38654705664), clock 32, endpoint 5166526700 + 10460353203 z. -/
def route1670 : Chain :=
  ⟨⟨19092143890, 38654705664⟩, 32, [], 32⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19092143890 38654705664 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 259086 (mod 524288): B = 19101949714 (mod 38654705664), clock 32, endpoint 574353362 + 1162261467 z. -/
def route1671 : Chain :=
  ⟨⟨19101949714, 38654705664⟩, 32, [], 32⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19101949714 38654705664 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 259253 (mod 524288): B = 19114262290 (mod 38654705664), clock 32, endpoint 15517536464 + 31381059609 z. -/
def route1672 : Chain :=
  ⟨⟨19114262290, 38654705664⟩, 32, [], 32⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19114262290 38654705664 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 259346 (mod 524288): B = 19121118994 (mod 38654705664), clock 32, endpoint 1724789216 + 3486784401 z. -/
def route1673 : Chain :=
  ⟨⟨19121118994, 38654705664⟩, 32, [], 32⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19121118994 38654705664 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 259368 (mod 524288): B = 19122741010 (mod 38654705664), clock 32, endpoint 63886502 + 129140163 z. -/
def route1674 : Chain :=
  ⟨⟨19122741010, 38654705664⟩, 32, [], 32⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19122741010 38654705664 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 260080 (mod 524288): B = 19175235346 (mod 38654705664), clock 32, endpoint 192185633 + 387420489 z. -/
def route1675 : Chain :=
  ⟨⟨19175235346, 38654705664⟩, 32, [], 32⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19175235346 38654705664 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 260539 (mod 524288): B = 19209076498 (mod 38654705664), clock 32, endpoint 5198169836 + 10460353203 z. -/
def route1676 : Chain :=
  ⟨⟨19209076498, 38654705664⟩, 32, [], 32⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19209076498 38654705664 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 260656 (mod 524288): B = 19217702674 (mod 38654705664), clock 32, endpoint 577833797 + 1162261467 z. -/
def route1677 : Chain :=
  ⟨⟨19217702674, 38654705664⟩, 32, [], 32⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19217702674 38654705664 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 260818 (mod 524288): B = 19229646610 (mod 38654705664), clock 32, endpoint 5203736318 + 10460353203 z. -/
def route1678 : Chain :=
  ⟨⟨19229646610, 38654705664⟩, 32, [], 32⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19229646610 38654705664 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 261005 (mod 524288): B = 19243433746 (mod 38654705664), clock 32, endpoint 578607473 + 1162261467 z. -/
def route1679 : Chain :=
  ⟨⟨19243433746, 38654705664⟩, 32, [], 32⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19243433746 38654705664 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 261024 (mod 524288): B = 19244834578 (mod 38654705664), clock 32, endpoint 578649593 + 1162261467 z. -/
def route1680 : Chain :=
  ⟨⟨19244834578, 38654705664⟩, 32, [], 32⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19244834578 38654705664 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 261117 (mod 524288): B = 19251691282 (mod 38654705664), clock 32, endpoint 192951920 + 387420489 z. -/
def route1681 : Chain :=
  ⟨⟨19251691282, 38654705664⟩, 32, [], 32⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19251691282 38654705664 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 261178 (mod 524288): B = 19256188690 (mod 38654705664), clock 32, endpoint 1736972957 + 3486784401 z. -/
def route1682 : Chain :=
  ⟨⟨19256188690, 38654705664⟩, 32, [], 32⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19256188690 38654705664 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 261227 (mod 524288): B = 19259801362 (mod 38654705664), clock 32, endpoint 579099611 + 1162261467 z. -/
def route1683 : Chain :=
  ⟨⟨19259801362, 38654705664⟩, 32, [], 32⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19259801362 38654705664 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 261429 (mod 524288): B = 19274694418 (mod 38654705664), clock 32, endpoint 15647780117 + 31381059609 z. -/
def route1684 : Chain :=
  ⟨⟨19274694418, 38654705664⟩, 32, [], 32⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19274694418 38654705664 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 261579 (mod 524288): B = 19285753618 (mod 38654705664), clock 32, endpoint 579879938 + 1162261467 z. -/
def route1685 : Chain :=
  ⟨⟨19285753618, 38654705664⟩, 32, [], 32⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19285753618 38654705664 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 261745 (mod 524288): B = 19297992466 (mod 38654705664), clock 32, endpoint 193415978 + 387420489 z. -/
def route1686 : Chain :=
  ⟨⟨19297992466, 38654705664⟩, 32, [], 32⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19297992466 38654705664 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 261974 (mod 524288): B = 19314876178 (mod 38654705664), clock 32, endpoint 1742266766 + 3486784401 z. -/
def route1687 : Chain :=
  ⟨⟨19314876178, 38654705664⟩, 32, [], 32⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19314876178 38654705664 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 262135 (mod 524288): B = 19326746386 (mod 38654705664), clock 32, endpoint 193704167 + 387420489 z. -/
def route1688 : Chain :=
  ⟨⟨19326746386, 38654705664⟩, 32, [], 32⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19326746386 38654705664 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 262159 (mod 524288): B = 19328515858 (mod 38654705664), clock 32, endpoint 581165705 + 1162261467 z. -/
def route1689 : Chain :=
  ⟨⟨19328515858, 38654705664⟩, 32, [], 32⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19328515858 38654705664 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 262426 (mod 524288): B = 19348201234 (mod 38654705664), clock 32, endpoint 5235818393 + 10460353203 z. -/
def route1690 : Chain :=
  ⟨⟨19348201234, 38654705664⟩, 32, [], 32⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19348201234 38654705664 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 262654 (mod 524288): B = 19365011218 (mod 38654705664), clock 32, endpoint 582263039 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨19365011218, 38654705664⟩, 32, [], 32⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19365011218 38654705664 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 262697 (mod 524288): B = 19368181522 (mod 38654705664), clock 32, endpoint 1747075088 + 3486784401 z. -/
def route1692 : Chain :=
  ⟨⟨19368181522, 38654705664⟩, 32, [], 32⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19368181522 38654705664 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 262778 (mod 524288): B = 19374153490 (mod 38654705664), clock 32, endpoint 5242841336 + 10460353203 z. -/
def route1693 : Chain :=
  ⟨⟨19374153490, 38654705664⟩, 32, [], 32⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19374153490 38654705664 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 263096 (mod 524288): B = 19397598994 (mod 38654705664), clock 32, endpoint 194414294 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨19397598994, 38654705664⟩, 32, [], 32⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19397598994 38654705664 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 263139 (mod 524288): B = 19400769298 (mod 38654705664), clock 32, endpoint 583338206 + 1162261467 z. -/
def route1695 : Chain :=
  ⟨⟨19400769298, 38654705664⟩, 32, [], 32⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19400769298 38654705664 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 263428 (mod 524288): B = 19422076690 (mod 38654705664), clock 32, endpoint 194659625 + 387420489 z. -/
def route1696 : Chain :=
  ⟨⟨19422076690, 38654705664⟩, 32, [], 32⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19422076690 38654705664 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 263563 (mod 524288): B = 19432029970 (mod 38654705664), clock 32, endpoint 15775509881 + 31381059609 z. -/
def route1697 : Chain :=
  ⟨⟨19432029970, 38654705664⟩, 32, [], 32⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19432029970 38654705664 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 263653 (mod 524288): B = 19438665490 (mod 38654705664), clock 32, endpoint 584477660 + 1162261467 z. -/
def route1698 : Chain :=
  ⟨⟨19438665490, 38654705664⟩, 32, [], 32⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19438665490 38654705664 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 263705 (mod 524288): B = 19442499346 (mod 38654705664), clock 32, endpoint 1753778810 + 3486784401 z. -/
def route1699 : Chain :=
  ⟨⟨19442499346, 38654705664⟩, 32, [], 32⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19442499346 38654705664 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 263781 (mod 524288): B = 19448102674 (mod 38654705664), clock 32, endpoint 194920472 + 387420489 z. -/
def route1700 : Chain :=
  ⟨⟨19448102674, 38654705664⟩, 32, [], 32⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19448102674 38654705664 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 264100 (mod 524288): B = 19471621906 (mod 38654705664), clock 32, endpoint 585468587 + 1162261467 z. -/
def route1701 : Chain :=
  ⟨⟨19471621906, 38654705664⟩, 32, [], 32⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19471621906 38654705664 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 264114 (mod 524288): B = 19472654098 (mod 38654705664), clock 32, endpoint 195166541 + 387420489 z. -/
def route1702 : Chain :=
  ⟨⟨19472654098, 38654705664⟩, 32, [], 32⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19472654098 38654705664 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 264138 (mod 524288): B = 19474423570 (mod 38654705664), clock 32, endpoint 585552827 + 1162261467 z. -/
def route1703 : Chain :=
  ⟨⟨19474423570, 38654705664⟩, 32, [], 32⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19474423570 38654705664 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 264209 (mod 524288): B = 19479658258 (mod 38654705664), clock 32, endpoint 195236741 + 387420489 z. -/
def route1704 : Chain :=
  ⟨⟨19479658258, 38654705664⟩, 32, [], 32⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19479658258 38654705664 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 264757 (mod 524288): B = 19520061202 (mod 38654705664), clock 32, endpoint 5282325434 + 10460353203 z. -/
def route1705 : Chain :=
  ⟨⟨19520061202, 38654705664⟩, 32, [], 32⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19520061202 38654705664 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 265112 (mod 524288): B = 19546234642 (mod 38654705664), clock 32, endpoint 587712026 + 1162261467 z. -/
def route1706 : Chain :=
  ⟨⟨19546234642, 38654705664⟩, 32, [], 32⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19546234642 38654705664 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 265132 (mod 524288): B = 19547709202 (mod 38654705664), clock 32, endpoint 195918788 + 387420489 z. -/
def route1707 : Chain :=
  ⟨⟨19547709202, 38654705664⟩, 32, [], 32⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19547709202 38654705664 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 265170 (mod 524288): B = 19550510866 (mod 38654705664), clock 32, endpoint 195946868 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨19550510866, 38654705664⟩, 32, [], 32⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19550510866 38654705664 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 265323 (mod 524288): B = 19561791250 (mod 38654705664), clock 32, endpoint 1764539336 + 3486784401 z. -/
def route1709 : Chain :=
  ⟨⟨19561791250, 38654705664⟩, 32, [], 32⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19561791250 38654705664 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 265418 (mod 524288): B = 19568795410 (mod 38654705664), clock 32, endpoint 1765171136 + 3486784401 z. -/
def route1710 : Chain :=
  ⟨⟨19568795410, 38654705664⟩, 32, [], 32⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19568795410 38654705664 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 265424 (mod 524288): B = 19569237778 (mod 38654705664), clock 32, endpoint 5295633110 + 10460353203 z. -/
def route1711 : Chain :=
  ⟨⟨19569237778, 38654705664⟩, 32, [], 32⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19569237778 38654705664 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 265620 (mod 524288): B = 19583688466 (mod 38654705664), clock 32, endpoint 65426465 + 129140163 z. -/
def route1712 : Chain :=
  ⟨⟨19583688466, 38654705664⟩, 32, [], 32⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19583688466 38654705664 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 265708 (mod 524288): B = 19590176530 (mod 38654705664), clock 32, endpoint 589033262 + 1162261467 z. -/
def route1713 : Chain :=
  ⟨⟨19590176530, 38654705664⟩, 32, [], 32⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19590176530 38654705664 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 265840 (mod 524288): B = 19599908626 (mod 38654705664), clock 32, endpoint 1767977651 + 3486784401 z. -/
def route1714 : Chain :=
  ⟨⟨19599908626, 38654705664⟩, 32, [], 32⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19599908626 38654705664 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 266159 (mod 524288): B = 19623427858 (mod 38654705664), clock 32, endpoint 196677686 + 387420489 z. -/
def route1715 : Chain :=
  ⟨⟨19623427858, 38654705664⟩, 32, [], 32⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19623427858 38654705664 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 266322 (mod 524288): B = 19635445522 (mod 38654705664), clock 32, endpoint 1771183199 + 3486784401 z. -/
def route1716 : Chain :=
  ⟨⟨19635445522, 38654705664⟩, 32, [], 32⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19635445522 38654705664 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 266357 (mod 524288): B = 19638026002 (mod 38654705664), clock 32, endpoint 1771415966 + 3486784401 z. -/
def route1717 : Chain :=
  ⟨⟨19638026002, 38654705664⟩, 32, [], 32⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19638026002 38654705664 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 266364 (mod 524288): B = 19638542098 (mod 38654705664), clock 32, endpoint 590487509 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨19638542098, 38654705664⟩, 32, [], 32⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19638542098 38654705664 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 266372 (mod 524288): B = 19639131922 (mod 38654705664), clock 32, endpoint 65611694 + 129140163 z. -/
def route1719 : Chain :=
  ⟨⟨19639131922, 38654705664⟩, 32, [], 32⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19639131922 38654705664 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 266410 (mod 524288): B = 19641933586 (mod 38654705664), clock 32, endpoint 65621054 + 129140163 z. -/
def route1720 : Chain :=
  ⟨⟨19641933586, 38654705664⟩, 32, [], 32⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19641933586 38654705664 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 266793 (mod 524288): B = 19670171410 (mod 38654705664), clock 32, endpoint 5322946772 + 10460353203 z. -/
def route1721 : Chain :=
  ⟨⟨19670171410, 38654705664⟩, 32, [], 32⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19670171410 38654705664 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 266999 (mod 524288): B = 19685359378 (mod 38654705664), clock 32, endpoint 591895199 + 1162261467 z. -/
def route1722 : Chain :=
  ⟨⟨19685359378, 38654705664⟩, 32, [], 32⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19685359378 38654705664 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 267006 (mod 524288): B = 19685875474 (mod 38654705664), clock 32, endpoint 197303573 + 387420489 z. -/
def route1723 : Chain :=
  ⟨⟨19685875474, 38654705664⟩, 32, [], 32⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19685875474 38654705664 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 267054 (mod 524288): B = 19689414418 (mod 38654705664), clock 32, endpoint 197339042 + 387420489 z. -/
def route1724 : Chain :=
  ⟨⟨19689414418, 38654705664⟩, 32, [], 32⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19689414418 38654705664 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 267073 (mod 524288): B = 19690815250 (mod 38654705664), clock 32, endpoint 197353082 + 387420489 z. -/
def route1725 : Chain :=
  ⟨⟨19690815250, 38654705664⟩, 32, [], 32⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19690815250 38654705664 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 267130 (mod 524288): B = 19695017746 (mod 38654705664), clock 32, endpoint 5329670438 + 10460353203 z. -/
def route1726 : Chain :=
  ⟨⟨19695017746, 38654705664⟩, 32, [], 32⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19695017746 38654705664 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 267319 (mod 524288): B = 19708952338 (mod 38654705664), clock 32, endpoint 1777813760 + 3486784401 z. -/
def route1727 : Chain :=
  ⟨⟨19708952338, 38654705664⟩, 32, [], 32⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19708952338 38654705664 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 267346 (mod 524288): B = 19710942994 (mod 38654705664), clock 32, endpoint 5333979971 + 10460353203 z. -/
def route1728 : Chain :=
  ⟨⟨19710942994, 38654705664⟩, 32, [], 32⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19710942994 38654705664 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 267724 (mod 524288): B = 19738812178 (mod 38654705664), clock 32, endpoint 593502410 + 1162261467 z. -/
def route1729 : Chain :=
  ⟨⟨19738812178, 38654705664⟩, 32, [], 32⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19738812178 38654705664 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 268167 (mod 524288): B = 19771473682 (mod 38654705664), clock 32, endpoint 198161489 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨19771473682, 38654705664⟩, 32, [], 32⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19771473682 38654705664 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 268534 (mod 524288): B = 19798531858 (mod 38654705664), clock 32, endpoint 595298045 + 1162261467 z. -/
def route1731 : Chain :=
  ⟨⟨19798531858, 38654705664⟩, 32, [], 32⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19798531858 38654705664 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 268634 (mod 524288): B = 19805904658 (mod 38654705664), clock 32, endpoint 1786559186 + 3486784401 z. -/
def route1732 : Chain :=
  ⟨⟨19805904658, 38654705664⟩, 32, [], 32⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19805904658 38654705664 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 268818 (mod 524288): B = 19819470610 (mod 38654705664), clock 32, endpoint 1787782880 + 3486784401 z. -/
def route1733 : Chain :=
  ⟨⟨19819470610, 38654705664⟩, 32, [], 32⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19819470610 38654705664 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 269109 (mod 524288): B = 19840925458 (mod 38654705664), clock 32, endpoint 5369154536 + 10460353203 z. -/
def route1734 : Chain :=
  ⟨⟨19840925458, 38654705664⟩, 32, [], 32⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19840925458 38654705664 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 269128 (mod 524288): B = 19842326290 (mod 38654705664), clock 32, endpoint 198871616 + 387420489 z. -/
def route1735 : Chain :=
  ⟨⟨19842326290, 38654705664⟩, 32, [], 32⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19842326290 38654705664 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 269171 (mod 524288): B = 19845496594 (mod 38654705664), clock 32, endpoint 596710172 + 1162261467 z. -/
def route1736 : Chain :=
  ⟨⟨19845496594, 38654705664⟩, 32, [], 32⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19845496594 38654705664 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 269521 (mod 524288): B = 19871301394 (mod 38654705664), clock 32, endpoint 1792458191 + 3486784401 z. -/
def route1737 : Chain :=
  ⟨⟨19871301394, 38654705664⟩, 32, [], 32⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19871301394 38654705664 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 269540 (mod 524288): B = 19872702226 (mod 38654705664), clock 32, endpoint 66392021 + 129140163 z. -/
def route1738 : Chain :=
  ⟨⟨19872702226, 38654705664⟩, 32, [], 32⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19872702226 38654705664 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 269946 (mod 524288): B = 19902635794 (mod 38654705664), clock 32, endpoint 1795284659 + 3486784401 z. -/
def route1739 : Chain :=
  ⟨⟨19902635794, 38654705664⟩, 32, [], 32⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19902635794 38654705664 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 270051 (mod 524288): B = 19910377234 (mod 38654705664), clock 32, endpoint 199553663 + 387420489 z. -/
def route1740 : Chain :=
  ⟨⟨19910377234, 38654705664⟩, 32, [], 32⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19910377234 38654705664 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 270272 (mod 524288): B = 19926671122 (mod 38654705664), clock 32, endpoint 599150909 + 1162261467 z. -/
def route1741 : Chain :=
  ⟨⟨19926671122, 38654705664⟩, 32, [], 32⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19926671122 38654705664 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 270311 (mod 524288): B = 19929546514 (mod 38654705664), clock 32, endpoint 66581930 + 129140163 z. -/
def route1742 : Chain :=
  ⟨⟨19929546514, 38654705664⟩, 32, [], 32⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19929546514 38654705664 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 270608 (mod 524288): B = 19951443730 (mod 38654705664), clock 32, endpoint 599895767 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨19951443730, 38654705664⟩, 32, [], 32⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19951443730 38654705664 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 270736 (mod 524288): B = 19960880914 (mod 38654705664), clock 32, endpoint 200059841 + 387420489 z. -/
def route1744 : Chain :=
  ⟨⟨19960880914, 38654705664⟩, 32, [], 32⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19960880914 38654705664 :=
  path (face J) hinv route1744 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Depth19A
