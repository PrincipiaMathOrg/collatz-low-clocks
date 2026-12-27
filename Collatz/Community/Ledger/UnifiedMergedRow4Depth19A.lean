import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 19 part A: 1469 of 2938 merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 18 merged classes were formalized separately
(UnifiedMergedRow4, UnifiedMergedRow4Depth12, UnifiedMergedRow4Depth13,
UnifiedMergedRow4Depth14, UnifiedMergedRow4Depth15,
UnifiedMergedRow4Depth16, UnifiedMergedRow4Depth17,
UnifiedMergedRow4Depth18); these are the
minimal equal-clock merged classes at depth 19, excluding largest
subclasses:
n = 109, 149, 565, 601, 808, 857, 937, 1093, 1306, 1515, 1817, 1933, 1950, 2098, 2484, 2493, 2986, 3092, 3110, 3536, 3627, 3872, 3887, 3934, 4057, 4766, 4890, 4937, 5190, 5264, 5302, 5466, 5593, 5965, 6035, 6046, 6119, 6194, 6203, 6217, 6269, 6335, 6377, 6434, 6441, 6465, 6874, 6893, 6944, 7186, 7214, 7820, 7870, 7892, 7976, 8485, 8796, 8848, 9067, 9104, 9173, 9383, 9458, 9725, 9752, 9857, 9913, 10018, 10061, 10221, 10297, 10810, 10874, 11193, 11201, 11343, 11791, 11835, 11885, 11902, 11921, 11991, 12436, 12437, 12825, 12826, 12830, 13058, 13062, 13301, 13528, 13917, 14367, 14397, 14661, 14728, 14804, 14937, 15749, 15794, 15808, 15865, 15897, 15998, 16059, 16158, 16175, 16272, 16421, 16615, 16653, 17822, 17858, 17876, 17966, 17993, 18013, 18229, 18607, 18733, 19003, 19133, 19239, 19389, 19888, 20161, 20180, 20192, 20554, 20712, 20841, 20898, 21302, 21593, 21943, 22273, 22293, 22566, 22590, 22710, 22725, 22953, 23110, 23170, 23776, 24032, 24245, 24663, 24670, 24718, 24837, 24841, 24851, 24978, 25089, 25221, 25225, 25370, 25681, 26053, 26098, 26365, 26662, 26732, 26745, 26778, 26849, 27016, 27163, 27175, 27413, 27477, 27517, 27623, 27667, 27720, 27781, 27923, 28079, 28153, 28890, 29646, 29713, 30361, 30457, 30564, 30736, 30885, 30949, 31007, 31086, 31105, 31200, 31263, 31803, 32167, 32233, 32643, 32786, 32951, 32966, 33065, 33113, 33186, 33676, 33728, 33744, 33913, 33937, 34187, 34632, 34794, 34879, 34898, 34949, 35112, 35515, 35707, 35969, 36287, 36317, 36541, 36801, 36814, 36879, 37023, 37505, 37881, 37889, 38125, 38397, 38409, 38761, 39001, 39583, 39598, 39611, 39722, 39811, 40065, 40626, 40637, 40743, 40816, 40829, 40837, 41053, 41109, 41348, 41577, 41682, 41833, 41906, 42052, 42538, 42861, 43074, 43093, 43199, 43333, 43442, 43604, 43680, 43687, 43765, 43818, 44062, 44253, 44460, 44584, 44622, 44688, 44698, 44793, 44847, 44860, 44909, 44936, 45349, 45385, 46002, 46324, 46682, 46807, 46994, 47028, 47514, 47552, 47770, 47776, 47879, 47995, 48031, 48069, 48107, 48415, 48656, 48798, 48865, 48897, 49064, 49721, 49826, 50048, 50299, 50361, 50410, 50625, 50697, 50743, 50846, 51449, 51728, 52194, 52511, 52711, 52927, 53537, 53632, 53757, 54101, 54208, 54450, 54539, 54617, 54650, 54697, 54754, 54891, 54945, 55081, 55594, 55616, 55630, 55867, 55954, 55975, 55977, 56194, 56705, 56759, 56872, 56889, 56980, 57391, 57409, 57466, 57709, 57821, 57960, 58693, 58741, 58746, 58749, 59055, 59077, 59141, 59317, 59502, 59552, 59616, 59721, 59730, 59736, 60509, 60520, 61113, 61568, 61633, 61781, 61800, 61914, 61922, 61957, 62024, 62085, 62089, 63359, 63517, 63646, 64271, 64605, 64697, 65289, 65606, 65825, 65831, 66086, 66879, 67475, 67570, 67688, 67745, 67981, 68322, 68484, 68655, 68803, 68857, 68858, 69097, 69101, 69296, 69697, 69716, 69789, 69911, 69933, 70522, 70941, 71055, 71556, 72383, 72518, 72594, 72597, 73298, 73336, 73431, 73460, 73669, 73707, 73735, 73918, 74079, 74112, 74423, 74478, 74497, 74533, 74671, 74753, 74757, 74792, 74795, 74909, 75023, 75038, 75515, 75520, 75577, 75705, 75791, 75870, 76041, 76479, 76523, 76532, 76945, 77037, 77370, 77570, 77626, 77632, 77803, 78445, 78569, 78582, 78629, 78783, 79221, 79625, 79682, 79957, 80201, 80481, 80507, 80930, 81362, 81545, 82149, 82346, 82602, 82665, 82974, 83119, 83383, 83536, 84382, 84395, 84647, 84690, 84857, 85082, 85486, 85641, 85685, 85733, 85765, 86050, 86418, 86431, 86466, 86570, 86669, 86723, 87493, 87649, 87653, 87677, 87803, 87865, 88226, 88264, 88321, 88388, 88464, 88618, 88648, 88707, 88773, 88891, 89058, 89368, 89485, 89579, 89667, 90756, 90817, 91242, 91280, 91404, 91451, 91460, 91623, 91637, 91749, 91873, 92422, 92441, 92560, 92606, 92663, 92777, 92853, 93199, 93202, 93301, 93326, 93364, 93440, 93525, 93753, 94277, 94391, 94441, 94476, 94505, 94824, 95145, 95422, 95424, 95705, 95732, 95903, 96256, 96363, 96385, 96436, 96512, 96754, 96913, 96933, 97089, 97217, 97274, 97295, 97426, 97593, 97639, 97666, 98281, 98342, 98349, 98421, 98619, 98714, 99152, 99675, 99729, 100007, 100287, 100309, 101082, 101111, 101208, 101337, 101418, 101498, 101559, 101673, 101970, 102322, 102377, 102393, 103316, 103392, 103546, 103811, 103925, 104286, 104336, 104514, 104527, 104609, 104710, 104869, 105085, 105525, 105614, 105621, 105897, 105965, 106208, 106318, 106335, 106388, 106565, 106627, 106687, 106706, 107283, 107426, 107488, 107581, 107797, 107819, 108516, 109031, 109148, 109359, 109481, 110276, 110337, 110474, 110609, 110656, 110987, 111291, 111365, 111541, 111546, 111621, 111777, 111841, 111902, 112423, 112526, 112529, 113119, 113127, 113230, 113233, 113292, 113325, 113642, 114248, 114305, 114451, 114573, 114657, 114705, 114713, 114717, 115142, 115252, 115359, 115510, 115541, 116331, 116346, 116605, 116692, 116898, 116981, 117121, 117330, 117423, 117600, 117714, 118082, 118205, 118437, 119170, 119262, 119264, 119455, 119586, 119693, 120074, 120135, 120242, 120361, 120426, 120437, 120489, 120510, 120555, 120701, 121135, 121193, 121241, 121250, 121371, 121729, 121817, 122154, 122603, 122709, 122981, 123092, 123144, 123275, 123499, 123509, 123534, 123537, 123609, 123755, 123829, 124333, 124513, 124723, 124741, 125189, 125204, 125383, 125518, 125630, 125755, 126112, 126146, 126298, 126312, 126368, 126426, 126610, 126918, 127130, 127457, 127990, 128072, 128258, 128570, 128642, 129474, 129645, 129711, 129717, 130079, 130270, 130418, 130495, 131088, 131109, 131193, 131202, 131212, 131344, 131593, 131973, 132143, 132164, 132258, 132300, 132306, 132363, 132423, 132649, 132661, 132917, 133010, 133402, 133675, 133821, 133824, 133957, 134028, 134085, 134228, 134284, 134507, 134785, 135149, 135227, 135312, 135411, 135432, 135483, 135582, 135609, 136131, 136174, 136285, 136375, 136483, 136486, 136558, 137067, 137075, 137082, 137140, 137360, 138229, 138370, 138465, 138537, 138586, 139118, 139245, 139337, 139984, 140317, 140398, 140722, 140729, 140868, 140890, 141086, 141459, 141861, 142377, 142393, 142527, 143086, 143133, 143438, 143525, 143825, 144161, 144258, 144265, 144413, 144677, 145182, 145549, 145553, 145591, 145695, 145844, 145915, 146016, 146130, 146202, 146229, 146286, 146754, 147092, 147205, 147233, 147410, 147456, 147515, 147741, 147855, 147995, 148159, 148314, 148328, 148474, 148645, 148903, 149137, 149393, 149482, 149653, 149663, 149746, 149824, 150088, 150160, 150240, 150309, 150345, 151064, 151335, 151486, 151490, 151673, 152025, 152134, 152288, 152495, 152818, 152914, 153000, 153114, 153414, 153461, 153465, 153817, 154259, 154365, 154408, 154950, 155226, 155374, 155796, 156035, 156097, 156186, 156230, 156561, 156645, 157126, 157510, 157518, 157947, 158061, 158111, 158276, 158315, 158383, 158490, 158879, 159216, 159357, 159573, 160143, 160177, 160234, 160274, 160288, 160294, 160481, 160519, 160843, 160935, 161001, 161049, 161095, 161506, 161591, 161765, 161882, 162105, 162114, 162372, 162384, 162498, 162562, 162822, 162879, 162999, 163252, 163429, 163998, 164065, 164119, 164321, 165088, 165202, 165288, 165378, 165506, 165897, 166342, 167208, 167348, 167493, 167531, 167861, 167986, 168127, 168323, 168412, 168413, 168425, 168816, 168932, 169168, 169431, 169525, 170002, 170226, 170539, 170820, 170896, 171001, 171025, 171352, 171489, 171962, 172279, 172942, 173075, 173204, 173294, 173354, 173422, 173525, 173721, 173743, 173798, 173963, 174017, 174033, 174045, 174057, 174074, 174854, 174969, 175021, 175040, 175168, 175405, 175796, 175872, 175944, 175977, 176519, 176693, 177090, 177300, 177312, 177938, 177965, 178170, 178178, 178451, 179160, 179245, 179290, 179944, 180149, 180267, 180338, 180393, 180715, 180885, 180958, 181105, 181342, 181381, 181866, 181879, 181914, 181933, 181938, 182137, 182144, 182345, 182351, 182413, 182543, 183246, 183378, 183673, 183902, 183969, 184029, 184159, 184916, 184939, 184977, 185133, 185182, 185405, 185513, 185597, 185748, 185824, 186243, 186603, 186747, 186749, 187112, 187128, 187177, 187321, 187328, 187374, 187663, 187841, 187870, 188065, 188282, 188350, 188945, 189186, 189632, 190337, 190479, 190482, 190743, 190914, 191070, 191123, 191129, 191336, 191725, 191890, 191970, 191989, 192017, 192194, 192594, 192629, 192722, 192846, 192965, 193011, 193191, 193269, 193292, 193921, 193996, 194181, 194221, 194333, 194497, 194758, 194944, 195066, 195091, 195225, 195301, 195465, 195883, 195905, 196217, 196255, 196514, 197023, 197056, 197167, 197216, 197490, 197662, 197698, 198215, 198224, 198269, 198306, 198489, 198982, 199049, 199723, 199841, 199905, 199922, 200077, 200158, 200871, 201171, 201742, 201770, 201856, 201857, 202089, 202333, 202477, 203819, 203968, 204072, 204357, 204825, 204910, 204928, 205045, 205189, 205293, 205303, 205979, 206014, 206311, 206803, 206804, 206889, 207232, 207522, 207650, 207794, 208026, 208414, 208644, 208976, 209147, 209585, 209810, 209929, 209986, 210194, 210279, 210469, 210581, 210624, 210628, 210738, 210831, 210885, 210925, 210982, 211230, 211240, 211304, 211583, 211770, 211893, 212141, 212201, 212269, 212399, 212826, 212843, 212918, 213620, 213644, 213830, 213971, 214009, 214030, 214120, 214319, 214401, 214786, 215042, 215129, 215261, 215604, 215677, 215809, 216102, 216698, 216746, 216862, 216939, 217659, 217921, 217973, 218078, 218206, 218309, 218670, 218744, 219220, 219327, 219495, 219773, 219933, 220704, 221021, 221477, 221816, 221817, 222005, 222036, 222096, 222217, 222485, 222702, 222816, 223634, 223813, 223825, 223837, 223929, 223931, 223976, 224029, 224509, 224709, 224795, 225083, 225556, 225607, 226054, 226101, 226130, 226221, 226707, 226771, 226912, 226920, 226926, 227477, 227754, 227909, 227916, 228032, 228052, 228162, 228610, 228620, 228739, 228753, 228797, 229029, 229051, 229657, 230290, 230608, 230656, 230675, 230713, 230937, 231045, 231159, 231365, 231569, 232105, 232158, 232405, 232437, 232473, 232727, 232773, 232849, 232893, 232916, 233237, 233658, 233672, 233729, 233875, 233903, 234027, 234042, 234452, 234671, 234747, 234836, 235033, 235117, 235394, 235713, 235797, 235805, 236025, 236509, 236545, 236602, 236615, 236744, 236801, 237012, 237024, 237083, 237378, 237506, 237677, 237727, 237928, 238042, 238213, 238277, 238843, 238857, 238957, 239441, 239576, 239842, 239979, 240671, 240883, 241054, 241058, 241225, 241650, 241749, 241997, 242034, 242700, 242963, 243029, 243481, 243614, 243624, 243681, 243757, 243770, 243785, 243808, 244625, 244767, 244845, 244894, 244985, 245225, 245787, 245844, 245901, 245958, 246205, 246497, 246696, 246773, 247629, 247777, 247934, 248583, 248761, 248879, 248925, 249694, 250512, 250626, 250782, 250835, 250945, 250953, 251311, 251416, 251602, 251654, 251682, 251838, 252130, 252677, 253566, 253652, 253711, 254045, 254147, 254303, 254556, 254789, 254797, 255002, 255560, 255750, 255799, 256506, 256601, 256768, 257213, 257353, 257628, 257718, 257889, 258079, 259435, 259553, 259640, 259944, 260339, 260512, 260734, 260799, 260883, 260911, 261402, 261549, 261568, 261625, 261676, 261853, 262329, 262949, 262994, 263528, 263531, 263639, 263784, 264069, 264435, 264757, 264901, 265122, 265186, 265440, 265488, 265507, 265773, 265919, 266023, 266401, 266601, 266657 (mod 524288).
Arms `B` and `9B-1` meet at equal clock 29, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. All 2938 classes together are
2938/524288 of row parameter, pairwise disjoint, disjoint from
depth <= 18 classes and from mali's largest paid row-4 class
`n = 239 (mod 256)` (excluded largest subclasses: 10735, 43759, 44271, 55535, 119023, 235759, 287983, 300271, 313071, 425711, 428271, 462575, 480495, 503535).
Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth19A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 109 (mod 524288): B = 1010962 (mod 4831838208), clock 29, endpoint 243182 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨1010962, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010962 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 149 (mod 524288): B = 1379602 (mod 4831838208), clock 29, endpoint 36875 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨1379602, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379602 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 565 (mod 524288): B = 5213458 (mod 4831838208), clock 29, endpoint 1254062 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨5213458, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5213458 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 601 (mod 524288): B = 5545234 (mod 4831838208), clock 29, endpoint 1333865 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨5545234, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5545234 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 808 (mod 524288): B = 7452946 (mod 4831838208), clock 29, endpoint 597584 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨7452946, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7452946 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 857 (mod 524288): B = 7904530 (mod 4831838208), clock 29, endpoint 1901375 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨7904530, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7904530 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 937 (mod 524288): B = 8641810 (mod 4831838208), clock 29, endpoint 2078723 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨8641810, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8641810 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1093 (mod 524288): B = 10079506 (mod 4831838208), clock 29, endpoint 808184 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨10079506, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10079506 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1306 (mod 524288): B = 12042514 (mod 4831838208), clock 29, endpoint 321860 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨12042514, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12042514 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1515 (mod 524288): B = 13968658 (mod 4831838208), clock 29, endpoint 373340 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨13968658, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13968658 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1817 (mod 524288): B = 16751890 (mod 4831838208), clock 29, endpoint 1343180 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨16751890, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16751890 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1933 (mod 524288): B = 17820946 (mod 4831838208), clock 29, endpoint 476300 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨17820946, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17820946 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1950 (mod 524288): B = 17977618 (mod 4831838208), clock 29, endpoint 1441460 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨17977618, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17977618 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2098 (mod 524288): B = 19341586 (mod 4831838208), clock 29, endpoint 4652471 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨19341586, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19341586 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2484 (mod 524288): B = 22898962 (mod 4831838208), clock 29, endpoint 5508170 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨22898962, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22898962 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2493 (mod 524288): B = 22981906 (mod 4831838208), clock 29, endpoint 68249 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨22981906, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22981906 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2986 (mod 524288): B = 27525394 (mod 4831838208), clock 29, endpoint 6621023 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨27525394, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27525394 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3092 (mod 524288): B = 28502290 (mod 4831838208), clock 29, endpoint 2285336 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨28502290, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28502290 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3110 (mod 524288): B = 28668178 (mod 4831838208), clock 29, endpoint 2298638 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨28668178, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28668178 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3536 (mod 524288): B = 32594194 (mod 4831838208), clock 29, endpoint 2613428 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨32594194, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32594194 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3627 (mod 524288): B = 33432850 (mod 4831838208), clock 29, endpoint 893558 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨33432850, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33432850 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3872 (mod 524288): B = 35690770 (mod 4831838208), clock 29, endpoint 2861714 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨35690770, 4831838208⟩, 29, [], 29⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35690770 4831838208 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3887 (mod 524288): B = 35829010 (mod 4831838208), clock 29, endpoint 957602 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨35829010, 4831838208⟩, 29, [], 29⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35829010 4831838208 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3934 (mod 524288): B = 36262162 (mod 4831838208), clock 29, endpoint 8722586 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨36262162, 4831838208⟩, 29, [], 29⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36262162 4831838208 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4057 (mod 524288): B = 37395730 (mod 4831838208), clock 29, endpoint 8995256 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨37395730, 4831838208⟩, 29, [], 29⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37395730 4831838208 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4766 (mod 524288): B = 43929874 (mod 4831838208), clock 29, endpoint 3522332 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨43929874, 4831838208⟩, 29, [], 29⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43929874 4831838208 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4890 (mod 524288): B = 45072658 (mod 4831838208), clock 29, endpoint 3613961 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨45072658, 4831838208⟩, 29, [], 29⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45072658 4831838208 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4937 (mod 524288): B = 45505810 (mod 4831838208), clock 29, endpoint 3648692 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨45505810, 4831838208⟩, 29, [], 29⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45505810 4831838208 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5190 (mod 524288): B = 47837458 (mod 4831838208), clock 29, endpoint 11506934 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨47837458, 4831838208⟩, 29, [], 29⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47837458 4831838208 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5264 (mod 524288): B = 48519442 (mod 4831838208), clock 29, endpoint 1296776 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨48519442, 4831838208⟩, 29, [], 29⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48519442 4831838208 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5302 (mod 524288): B = 48869650 (mod 4831838208), clock 29, endpoint 1306136 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨48869650, 4831838208⟩, 29, [], 29⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48869650 4831838208 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5466 (mod 524288): B = 50381074 (mod 4831838208), clock 29, endpoint 12118781 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨50381074, 4831838208⟩, 29, [], 29⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50381074 4831838208 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5593 (mod 524288): B = 51551506 (mod 4831838208), clock 29, endpoint 12400319 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨51551506, 4831838208⟩, 29, [], 29⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51551506 4831838208 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5965 (mod 524288): B = 54979858 (mod 4831838208), clock 29, endpoint 4408328 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨54979858, 4831838208⟩, 29, [], 29⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54979858 4831838208 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6035 (mod 524288): B = 55624978 (mod 4831838208), clock 29, endpoint 1486685 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨55624978, 4831838208⟩, 29, [], 29⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55624978 4831838208 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6046 (mod 524288): B = 55726354 (mod 4831838208), clock 29, endpoint 13404548 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨55726354, 4831838208⟩, 29, [], 29⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55726354 4831838208 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6119 (mod 524288): B = 56399122 (mod 4831838208), clock 29, endpoint 1507376 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨56399122, 4831838208⟩, 29, [], 29⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56399122 4831838208 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6194 (mod 524288): B = 57090322 (mod 4831838208), clock 29, endpoint 41197916 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨57090322, 4831838208⟩, 29, [], 29⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57090322 4831838208 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6203 (mod 524288): B = 57173266 (mod 4831838208), clock 29, endpoint 4584197 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨57173266, 4831838208⟩, 29, [], 29⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57173266 4831838208 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6217 (mod 524288): B = 57302290 (mod 4831838208), clock 29, endpoint 13783628 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨57302290, 4831838208⟩, 29, [], 29⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57302290 4831838208 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6269 (mod 524288): B = 57781522 (mod 4831838208), clock 29, endpoint 514775 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨57781522, 4831838208⟩, 29, [], 29⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57781522 4831838208 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6335 (mod 524288): B = 58389778 (mod 4831838208), clock 29, endpoint 4681739 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨58389778, 4831838208⟩, 29, [], 29⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58389778 4831838208 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6377 (mod 524288): B = 58776850 (mod 4831838208), clock 29, endpoint 1570925 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨58776850, 4831838208⟩, 29, [], 29⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58776850 4831838208 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6434 (mod 524288): B = 59302162 (mod 4831838208), clock 29, endpoint 1584965 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨59302162, 4831838208⟩, 29, [], 29⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59302162 4831838208 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6441 (mod 524288): B = 59366674 (mod 4831838208), clock 29, endpoint 42840596 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨59366674, 4831838208⟩, 29, [], 29⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59366674 4831838208 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6465 (mod 524288): B = 59587858 (mod 4831838208), clock 29, endpoint 14333402 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨59587858, 4831838208⟩, 29, [], 29⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59587858 4831838208 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6874 (mod 524288): B = 63357202 (mod 4831838208), clock 29, endpoint 15240089 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨63357202, 4831838208⟩, 29, [], 29⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63357202 4831838208 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6893 (mod 524288): B = 63532306 (mod 4831838208), clock 29, endpoint 137539883 + 10460353203 z. -/
def route47 : Chain :=
  ⟨⟨63532306, 4831838208⟩, 29, [], 29⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63532306 4831838208 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6944 (mod 524288): B = 64002322 (mod 4831838208), clock 29, endpoint 15395267 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨64002322, 4831838208⟩, 29, [], 29⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64002322 4831838208 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7186 (mod 524288): B = 66232594 (mod 4831838208), clock 29, endpoint 1770194 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨66232594, 4831838208⟩, 29, [], 29⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66232594 4831838208 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7214 (mod 524288): B = 66490642 (mod 4831838208), clock 29, endpoint 592364 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨66490642, 4831838208⟩, 29, [], 29⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66490642 4831838208 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7820 (mod 524288): B = 72075538 (mod 4831838208), clock 29, endpoint 5779073 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨72075538, 4831838208⟩, 29, [], 29⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72075538 4831838208 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7870 (mod 524288): B = 72536338 (mod 4831838208), clock 29, endpoint 1938674 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨72536338, 4831838208⟩, 29, [], 29⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72536338 4831838208 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7892 (mod 524288): B = 72739090 (mod 4831838208), clock 29, endpoint 17496830 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨72739090, 4831838208⟩, 29, [], 29⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72739090 4831838208 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7976 (mod 524288): B = 73513234 (mod 4831838208), clock 29, endpoint 1964783 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨73513234, 4831838208⟩, 29, [], 29⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73513234 4831838208 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8485 (mod 524288): B = 78204178 (mod 4831838208), clock 29, endpoint 6270473 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨78204178, 4831838208⟩, 29, [], 29⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78204178 4831838208 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 8796 (mod 524288): B = 81070354 (mod 4831838208), clock 29, endpoint 19500851 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨81070354, 4831838208⟩, 29, [], 29⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81070354 4831838208 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 8848 (mod 524288): B = 81549586 (mod 4831838208), clock 29, endpoint 6538709 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨81549586, 4831838208⟩, 29, [], 29⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81549586 4831838208 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 9067 (mod 524288): B = 83567890 (mod 4831838208), clock 29, endpoint 2233514 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨83567890, 4831838208⟩, 29, [], 29⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83567890 4831838208 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 9104 (mod 524288): B = 83908882 (mod 4831838208), clock 29, endpoint 6727880 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨83908882, 4831838208⟩, 29, [], 29⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83908882 4831838208 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 9173 (mod 524288): B = 84544786 (mod 4831838208), clock 29, endpoint 2259623 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨84544786, 4831838208⟩, 29, [], 29⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84544786 4831838208 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 9383 (mod 524288): B = 86480146 (mod 4831838208), clock 29, endpoint 256817 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨86480146, 4831838208⟩, 29, [], 29⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86480146 4831838208 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 9458 (mod 524288): B = 87171346 (mod 4831838208), clock 29, endpoint 20968397 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨87171346, 4831838208⟩, 29, [], 29⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87171346 4831838208 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 9725 (mod 524288): B = 89632018 (mod 4831838208), clock 29, endpoint 266177 + 14348907 z. -/
def route63 : Chain :=
  ⟨⟨89632018, 4831838208⟩, 29, [], 29⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89632018 4831838208 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 9752 (mod 524288): B = 89880850 (mod 4831838208), clock 29, endpoint 7206716 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨89880850, 4831838208⟩, 29, [], 29⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89880850 4831838208 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 9857 (mod 524288): B = 90848530 (mod 4831838208), clock 29, endpoint 65558747 + 3486784401 z. -/
def route65 : Chain :=
  ⟨⟨90848530, 4831838208⟩, 29, [], 29⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90848530 4831838208 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 9913 (mod 524288): B = 91364626 (mod 4831838208), clock 29, endpoint 7325687 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨91364626, 4831838208⟩, 29, [], 29⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91364626 4831838208 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 10018 (mod 524288): B = 92332306 (mod 4831838208), clock 29, endpoint 7403276 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨92332306, 4831838208⟩, 29, [], 29⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92332306 4831838208 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 10061 (mod 524288): B = 92728594 (mod 4831838208), clock 29, endpoint 22305152 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨92728594, 4831838208⟩, 29, [], 29⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92728594 4831838208 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 10221 (mod 524288): B = 94203154 (mod 4831838208), clock 29, endpoint 2517761 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨94203154, 4831838208⟩, 29, [], 29⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94203154 4831838208 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 10297 (mod 524288): B = 94903570 (mod 4831838208), clock 29, endpoint 2536481 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨94903570, 4831838208⟩, 29, [], 29⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94903570 4831838208 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 10810 (mod 524288): B = 99631378 (mod 4831838208), clock 29, endpoint 2662841 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨99631378, 4831838208⟩, 29, [], 29⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99631378 4831838208 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 10874 (mod 524288): B = 100221202 (mod 4831838208), clock 29, endpoint 8035814 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨100221202, 4831838208⟩, 29, [], 29⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100221202 4831838208 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 11193 (mod 524288): B = 103161106 (mod 4831838208), clock 29, endpoint 24814613 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨103161106, 4831838208⟩, 29, [], 29⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103161106 4831838208 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 11201 (mod 524288): B = 103234834 (mod 4831838208), clock 29, endpoint 2759150 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨103234834, 4831838208⟩, 29, [], 29⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103234834 4831838208 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 11343 (mod 524288): B = 104543506 (mod 4831838208), clock 29, endpoint 931376 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨104543506, 4831838208⟩, 29, [], 29⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104543506 4831838208 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 11791 (mod 524288): B = 108672274 (mod 4831838208), clock 29, endpoint 968159 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨108672274, 4831838208⟩, 29, [], 29⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108672274 4831838208 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 11835 (mod 524288): B = 109077778 (mod 4831838208), clock 29, endpoint 8745941 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨109077778, 4831838208⟩, 29, [], 29⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109077778 4831838208 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 11885 (mod 524288): B = 109538578 (mod 4831838208), clock 29, endpoint 2927630 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨109538578, 4831838208⟩, 29, [], 29⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109538578 4831838208 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 11902 (mod 524288): B = 109695250 (mod 4831838208), clock 29, endpoint 8795450 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨109695250, 4831838208⟩, 29, [], 29⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109695250 4831838208 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 11921 (mod 524288): B = 109870354 (mod 4831838208), clock 29, endpoint 8809490 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨109870354, 4831838208⟩, 29, [], 29⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109870354 4831838208 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 11991 (mod 524288): B = 110515474 (mod 4831838208), clock 29, endpoint 2953739 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨110515474, 4831838208⟩, 29, [], 29⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110515474 4831838208 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 12436 (mod 524288): B = 114616594 (mod 4831838208), clock 29, endpoint 27570140 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨114616594, 4831838208⟩, 29, [], 29⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114616594 4831838208 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 12437 (mod 524288): B = 114625810 (mod 4831838208), clock 29, endpoint 340400 + 14348907 z. -/
def route83 : Chain :=
  ⟨⟨114625810, 4831838208⟩, 29, [], 29⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114625810 4831838208 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 12825 (mod 524288): B = 118201618 (mod 4831838208), clock 29, endpoint 9477497 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨118201618, 4831838208⟩, 29, [], 29⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118201618 4831838208 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 12826 (mod 524288): B = 118210834 (mod 4831838208), clock 29, endpoint 28434707 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨118210834, 4831838208⟩, 29, [], 29⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118210834 4831838208 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 12830 (mod 524288): B = 118247698 (mod 4831838208), clock 29, endpoint 255992177 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨118247698, 4831838208⟩, 29, [], 29⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118247698 4831838208 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 13058 (mod 524288): B = 120348946 (mod 4831838208), clock 29, endpoint 28949015 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨120348946, 4831838208⟩, 29, [], 29⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120348946 4831838208 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 13062 (mod 524288): B = 120385810 (mod 4831838208), clock 29, endpoint 9652628 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨120385810, 4831838208⟩, 29, [], 29⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120385810 4831838208 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 13301 (mod 524288): B = 122588434 (mod 4831838208), clock 29, endpoint 88463117 + 3486784401 z. -/
def route89 : Chain :=
  ⟨⟨122588434, 4831838208⟩, 29, [], 29⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122588434 4831838208 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 13528 (mod 524288): B = 124680466 (mod 4831838208), clock 29, endpoint 29990927 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨124680466, 4831838208⟩, 29, [], 29⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124680466 4831838208 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 13917 (mod 524288): B = 128265490 (mod 4831838208), clock 29, endpoint 10284428 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨128265490, 4831838208⟩, 29, [], 29⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128265490 4831838208 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 14367 (mod 524288): B = 132412690 (mod 4831838208), clock 29, endpoint 393221 + 14348907 z. -/
def route92 : Chain :=
  ⟨⟨132412690, 4831838208⟩, 29, [], 29⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132412690 4831838208 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 14397 (mod 524288): B = 132689170 (mod 4831838208), clock 29, endpoint 1182125 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨132689170, 4831838208⟩, 29, [], 29⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132689170 4831838208 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 14661 (mod 524288): B = 135122194 (mod 4831838208), clock 29, endpoint 10834202 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨135122194, 4831838208⟩, 29, [], 29⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135122194 4831838208 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 14728 (mod 524288): B = 135739666 (mod 4831838208), clock 29, endpoint 10883711 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨135739666, 4831838208⟩, 29, [], 29⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135739666 4831838208 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 14804 (mod 524288): B = 136440082 (mod 4831838208), clock 29, endpoint 10939871 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨136440082, 4831838208⟩, 29, [], 29⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136440082 4831838208 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 14937 (mod 524288): B = 137665810 (mod 4831838208), clock 29, endpoint 11038151 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨137665810, 4831838208⟩, 29, [], 29⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137665810 4831838208 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 15749 (mod 524288): B = 145149202 (mod 4831838208), clock 29, endpoint 1293131 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨145149202, 4831838208⟩, 29, [], 29⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145149202 4831838208 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 15794 (mod 524288): B = 145563922 (mod 4831838208), clock 29, endpoint 105042845 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨145563922, 4831838208⟩, 29, [], 29⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145563922 4831838208 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 15808 (mod 524288): B = 145692946 (mod 4831838208), clock 29, endpoint 35045318 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨145692946, 4831838208⟩, 29, [], 29⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145692946 4831838208 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 15865 (mod 524288): B = 146218258 (mod 4831838208), clock 29, endpoint 35171678 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨146218258, 4831838208⟩, 29, [], 29⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146218258 4831838208 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 15897 (mod 524288): B = 146513170 (mod 4831838208), clock 29, endpoint 35242616 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨146513170, 4831838208⟩, 29, [], 29⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146513170 4831838208 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 15998 (mod 524288): B = 147443986 (mod 4831838208), clock 29, endpoint 35466518 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨147443986, 4831838208⟩, 29, [], 29⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147443986 4831838208 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 16059 (mod 524288): B = 148006162 (mod 4831838208), clock 29, endpoint 11867249 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨148006162, 4831838208⟩, 29, [], 29⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148006162 4831838208 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 16158 (mod 524288): B = 148918546 (mod 4831838208), clock 29, endpoint 3980135 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨148918546, 4831838208⟩, 29, [], 29⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148918546 4831838208 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 16175 (mod 524288): B = 149075218 (mod 4831838208), clock 29, endpoint 442703 + 14348907 z. -/
def route106 : Chain :=
  ⟨⟨149075218, 4831838208⟩, 29, [], 29⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149075218 4831838208 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 16272 (mod 524288): B = 149969170 (mod 4831838208), clock 29, endpoint 4008215 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨149969170, 4831838208⟩, 29, [], 29⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149969170 4831838208 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 16421 (mod 524288): B = 151342354 (mod 4831838208), clock 29, endpoint 4044917 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨151342354, 4831838208⟩, 29, [], 29⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151342354 4831838208 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 16615 (mod 524288): B = 153130258 (mod 4831838208), clock 29, endpoint 454745 + 14348907 z. -/
def route109 : Chain :=
  ⟨⟨153130258, 4831838208⟩, 29, [], 29⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153130258 4831838208 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 16653 (mod 524288): B = 153480466 (mod 4831838208), clock 29, endpoint 1367354 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨153480466, 4831838208⟩, 29, [], 29⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153480466 4831838208 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 17822 (mod 524288): B = 164253970 (mod 4831838208), clock 29, endpoint 4390004 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨164253970, 4831838208⟩, 29, [], 29⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164253970 4831838208 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 17858 (mod 524288): B = 164585746 (mod 4831838208), clock 29, endpoint 13196612 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨164585746, 4831838208⟩, 29, [], 29⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164585746 4831838208 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 17876 (mod 524288): B = 164751634 (mod 4831838208), clock 29, endpoint 39629738 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨164751634, 4831838208⟩, 29, [], 29⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164751634 4831838208 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 17966 (mod 524288): B = 165581074 (mod 4831838208), clock 29, endpoint 4425473 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨165581074, 4831838208⟩, 29, [], 29⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165581074 4831838208 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 17993 (mod 524288): B = 165829906 (mod 4831838208), clock 29, endpoint 4432124 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨165829906, 4831838208⟩, 29, [], 29⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165829906 4831838208 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 18013 (mod 524288): B = 166014226 (mod 4831838208), clock 29, endpoint 1479017 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨166014226, 4831838208⟩, 29, [], 29⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166014226 4831838208 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 18229 (mod 524288): B = 168004882 (mod 4831838208), clock 29, endpoint 4490255 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨168004882, 4831838208⟩, 29, [], 29⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168004882 4831838208 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 18607 (mod 524288): B = 171488530 (mod 4831838208), clock 29, endpoint 1527788 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨171488530, 4831838208⟩, 29, [], 29⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171488530 4831838208 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 18733 (mod 524288): B = 172649746 (mod 4831838208), clock 29, endpoint 13843190 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨172649746, 4831838208⟩, 29, [], 29⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172649746 4831838208 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 19003 (mod 524288): B = 175138066 (mod 4831838208), clock 29, endpoint 4680902 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨175138066, 4831838208⟩, 29, [], 29⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175138066 4831838208 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 19133 (mod 524288): B = 176336146 (mod 4831838208), clock 29, endpoint 4712924 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨176336146, 4831838208⟩, 29, [], 29⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176336146 4831838208 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 19239 (mod 524288): B = 177313042 (mod 4831838208), clock 29, endpoint 4739033 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨177313042, 4831838208⟩, 29, [], 29⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177313042 4831838208 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 19389 (mod 524288): B = 178695442 (mod 4831838208), clock 29, endpoint 1591994 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨178695442, 4831838208⟩, 29, [], 29⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178695442 4831838208 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 19888 (mod 524288): B = 183294226 (mod 4831838208), clock 29, endpoint 4898891 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨183294226, 4831838208⟩, 29, [], 29⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183294226 4831838208 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 20161 (mod 524288): B = 185810194 (mod 4831838208), clock 29, endpoint 134085638 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨185810194, 4831838208⟩, 29, [], 29⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185810194 4831838208 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 20180 (mod 524288): B = 185985298 (mod 4831838208), clock 29, endpoint 134211998 + 3486784401 z. -/
def route126 : Chain :=
  ⟨⟨185985298, 4831838208⟩, 29, [], 29⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185985298 4831838208 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 20192 (mod 524288): B = 186095890 (mod 4831838208), clock 29, endpoint 4973771 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨186095890, 4831838208⟩, 29, [], 29⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186095890 4831838208 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 20554 (mod 524288): B = 189432082 (mod 4831838208), clock 29, endpoint 1687646 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨189432082, 4831838208⟩, 29, [], 29⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189432082 4831838208 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 20712 (mod 524288): B = 190888210 (mod 4831838208), clock 29, endpoint 15305564 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨190888210, 4831838208⟩, 29, [], 29⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190888210 4831838208 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 20841 (mod 524288): B = 192077074 (mod 4831838208), clock 29, endpoint 46202663 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨192077074, 4831838208⟩, 29, [], 29⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192077074 4831838208 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 20898 (mod 524288): B = 192602386 (mod 4831838208), clock 29, endpoint 46329023 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨192602386, 4831838208⟩, 29, [], 29⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192602386 4831838208 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 21302 (mod 524288): B = 196325650 (mod 4831838208), clock 29, endpoint 15741542 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨196325650, 4831838208⟩, 29, [], 29⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196325650 4831838208 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 21593 (mod 524288): B = 199007506 (mod 4831838208), clock 29, endpoint 430827518 + 10460353203 z. -/
def route133 : Chain :=
  ⟨⟨199007506, 4831838208⟩, 29, [], 29⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199007506 4831838208 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 21943 (mod 524288): B = 202233106 (mod 4831838208), clock 29, endpoint 5405069 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨202233106, 4831838208⟩, 29, [], 29⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202233106 4831838208 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 22273 (mod 524288): B = 205274386 (mod 4831838208), clock 29, endpoint 148131524 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨205274386, 4831838208⟩, 29, [], 29⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205274386 4831838208 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 22293 (mod 524288): B = 205458706 (mod 4831838208), clock 29, endpoint 5491280 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨205458706, 4831838208⟩, 29, [], 29⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205458706 4831838208 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 22566 (mod 524288): B = 207974674 (mod 4831838208), clock 29, endpoint 16675571 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨207974674, 4831838208⟩, 29, [], 29⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207974674 4831838208 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 22590 (mod 524288): B = 208195858 (mod 4831838208), clock 29, endpoint 1854812 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨208195858, 4831838208⟩, 29, [], 29⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208195858 4831838208 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 22710 (mod 524288): B = 209301778 (mod 4831838208), clock 29, endpoint 16781978 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨209301778, 4831838208⟩, 29, [], 29⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209301778 4831838208 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 22725 (mod 524288): B = 209440018 (mod 4831838208), clock 29, endpoint 453412667 + 10460353203 z. -/
def route140 : Chain :=
  ⟨⟨209440018, 4831838208⟩, 29, [], 29⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209440018 4831838208 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 22953 (mod 524288): B = 211541266 (mod 4831838208), clock 29, endpoint 50884625 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨211541266, 4831838208⟩, 29, [], 29⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211541266 4831838208 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 23110 (mod 524288): B = 212988178 (mod 4831838208), clock 29, endpoint 17077556 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨212988178, 4831838208⟩, 29, [], 29⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212988178 4831838208 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 23170 (mod 524288): B = 213541138 (mod 4831838208), clock 29, endpoint 5707298 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨213541138, 4831838208⟩, 29, [], 29⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213541138 4831838208 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 23776 (mod 524288): B = 219126034 (mod 4831838208), clock 29, endpoint 17569694 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨219126034, 4831838208⟩, 29, [], 29⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219126034 4831838208 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 24032 (mod 524288): B = 221485330 (mod 4831838208), clock 29, endpoint 17758865 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨221485330, 4831838208⟩, 29, [], 29⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221485330 4831838208 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 24245 (mod 524288): B = 223448338 (mod 4831838208), clock 29, endpoint 5972087 + 129140163 z. -/
def route146 : Chain :=
  ⟨⟨223448338, 4831838208⟩, 29, [], 29⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223448338 4831838208 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 24663 (mod 524288): B = 227300626 (mod 4831838208), clock 29, endpoint 6075047 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨227300626, 4831838208⟩, 29, [], 29⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227300626 4831838208 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 24670 (mod 524288): B = 227365138 (mod 4831838208), clock 29, endpoint 18230312 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨227365138, 4831838208⟩, 29, [], 29⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227365138 4831838208 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 24718 (mod 524288): B = 227807506 (mod 4831838208), clock 29, endpoint 18265781 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨227807506, 4831838208⟩, 29, [], 29⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227807506 4831838208 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 24837 (mod 524288): B = 228904210 (mod 4831838208), clock 29, endpoint 55061147 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨228904210, 4831838208⟩, 29, [], 29⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228904210 4831838208 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 24841 (mod 524288): B = 228941074 (mod 4831838208), clock 29, endpoint 18356672 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨228941074, 4831838208⟩, 29, [], 29⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228941074 4831838208 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 24851 (mod 524288): B = 229033234 (mod 4831838208), clock 29, endpoint 18364061 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨229033234, 4831838208⟩, 29, [], 29⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229033234 4831838208 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 24978 (mod 524288): B = 230203666 (mod 4831838208), clock 29, endpoint 6152636 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨230203666, 4831838208⟩, 29, [], 29⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230203666 4831838208 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 25089 (mod 524288): B = 231226642 (mod 4831838208), clock 29, endpoint 18539930 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨231226642, 4831838208⟩, 29, [], 29⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231226642 4831838208 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 25221 (mod 524288): B = 232443154 (mod 4831838208), clock 29, endpoint 18637472 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨232443154, 4831838208⟩, 29, [], 29⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232443154 4831838208 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 25225 (mod 524288): B = 232480018 (mod 4831838208), clock 29, endpoint 6213476 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨232480018, 4831838208⟩, 29, [], 29⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232480018 4831838208 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 25370 (mod 524288): B = 233816338 (mod 4831838208), clock 29, endpoint 56242721 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨233816338, 4831838208⟩, 29, [], 29⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233816338 4831838208 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 25681 (mod 524288): B = 236682514 (mod 4831838208), clock 29, endpoint 6325796 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨236682514, 4831838208⟩, 29, [], 29⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236682514 4831838208 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 26053 (mod 524288): B = 240110866 (mod 4831838208), clock 29, endpoint 6417425 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨240110866, 4831838208⟩, 29, [], 29⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240110866 4831838208 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 26098 (mod 524288): B = 240525586 (mod 4831838208), clock 29, endpoint 173569736 + 3486784401 z. -/
def route160 : Chain :=
  ⟨⟨240525586, 4831838208⟩, 29, [], 29⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240525586 4831838208 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 26365 (mod 524288): B = 242986258 (mod 4831838208), clock 29, endpoint 6494276 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨242986258, 4831838208⟩, 29, [], 29⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242986258 4831838208 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 26662 (mod 524288): B = 245723410 (mod 4831838208), clock 29, endpoint 2189144 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨245723410, 4831838208⟩, 29, [], 29⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245723410 4831838208 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 26732 (mod 524288): B = 246368530 (mod 4831838208), clock 29, endpoint 19754018 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨246368530, 4831838208⟩, 29, [], 29⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246368530 4831838208 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 26745 (mod 524288): B = 246488338 (mod 4831838208), clock 29, endpoint 177872618 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨246488338, 4831838208⟩, 29, [], 29⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246488338 4831838208 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 26778 (mod 524288): B = 246792466 (mod 4831838208), clock 29, endpoint 59364029 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨246792466, 4831838208⟩, 29, [], 29⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246792466 4831838208 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 26849 (mod 524288): B = 247446802 (mod 4831838208), clock 29, endpoint 19840475 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨247446802, 4831838208⟩, 29, [], 29⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247446802 4831838208 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 27016 (mod 524288): B = 248985874 (mod 4831838208), clock 29, endpoint 59891636 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨248985874, 4831838208⟩, 29, [], 29⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248985874 4831838208 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 27163 (mod 524288): B = 250340626 (mod 4831838208), clock 29, endpoint 20072504 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨250340626, 4831838208⟩, 29, [], 29⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250340626 4831838208 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 27175 (mod 524288): B = 250451218 (mod 4831838208), clock 29, endpoint 2231264 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨250451218, 4831838208⟩, 29, [], 29⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250451218 4831838208 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 27413 (mod 524288): B = 252644626 (mod 4831838208), clock 29, endpoint 6752414 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨252644626, 4831838208⟩, 29, [], 29⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252644626 4831838208 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 27477 (mod 524288): B = 253234450 (mod 4831838208), clock 29, endpoint 182740799 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨253234450, 4831838208⟩, 29, [], 29⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253234450 4831838208 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 27517 (mod 524288): B = 253603090 (mod 4831838208), clock 29, endpoint 2259344 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨253603090, 4831838208⟩, 29, [], 29⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253603090 4831838208 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 27623 (mod 524288): B = 254579986 (mod 4831838208), clock 29, endpoint 2268047 + 43046721 z. -/
def route173 : Chain :=
  ⟨⟨254579986, 4831838208⟩, 29, [], 29⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254579986 4831838208 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 27667 (mod 524288): B = 254985490 (mod 4831838208), clock 29, endpoint 20444933 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨254985490, 4831838208⟩, 29, [], 29⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254985490 4831838208 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 27720 (mod 524288): B = 255473938 (mod 4831838208), clock 29, endpoint 61452290 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨255473938, 4831838208⟩, 29, [], 29⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255473938 4831838208 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 27781 (mod 524288): B = 256036114 (mod 4831838208), clock 29, endpoint 20529173 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨256036114, 4831838208⟩, 29, [], 29⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256036114 4831838208 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 27923 (mod 524288): B = 257344786 (mod 4831838208), clock 29, endpoint 61902308 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨257344786, 4831838208⟩, 29, [], 29⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257344786 4831838208 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 28079 (mod 524288): B = 258782482 (mod 4831838208), clock 29, endpoint 2305487 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨258782482, 4831838208⟩, 29, [], 29⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258782482 4831838208 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 28153 (mod 524288): B = 259464466 (mod 4831838208), clock 29, endpoint 187236542 + 3486784401 z. -/
def route179 : Chain :=
  ⟨⟨259464466, 4831838208⟩, 29, [], 29⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259464466 4831838208 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 28890 (mod 524288): B = 266256658 (mod 4831838208), clock 29, endpoint 64045991 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨266256658, 4831838208⟩, 29, [], 29⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266256658 4831838208 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 29646 (mod 524288): B = 273223954 (mod 4831838208), clock 29, endpoint 21907307 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨273223954, 4831838208⟩, 29, [], 29⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273223954 4831838208 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 29713 (mod 524288): B = 273841426 (mod 4831838208), clock 29, endpoint 21956816 + 387420489 z. -/
def route182 : Chain :=
  ⟨⟨273841426, 4831838208⟩, 29, [], 29⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273841426 4831838208 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 30361 (mod 524288): B = 279813394 (mod 4831838208), clock 29, endpoint 67306958 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨279813394, 4831838208⟩, 29, [], 29⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279813394 4831838208 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 30457 (mod 524288): B = 280698130 (mod 4831838208), clock 29, endpoint 67519775 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨280698130, 4831838208⟩, 29, [], 29⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280698130 4831838208 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 30564 (mod 524288): B = 281684242 (mod 4831838208), clock 29, endpoint 67756976 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨281684242, 4831838208⟩, 29, [], 29⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281684242 4831838208 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 30736 (mod 524288): B = 283269394 (mod 4831838208), clock 29, endpoint 68138273 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨283269394, 4831838208⟩, 29, [], 29⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283269394 4831838208 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 30885 (mod 524288): B = 284642578 (mod 4831838208), clock 29, endpoint 7607621 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨284642578, 4831838208⟩, 29, [], 29⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284642578 4831838208 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 30949 (mod 524288): B = 285232402 (mod 4831838208), clock 29, endpoint 22870154 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨285232402, 4831838208⟩, 29, [], 29⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285232402 4831838208 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 31007 (mod 524288): B = 285766930 (mod 4831838208), clock 29, endpoint 7637672 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨285766930, 4831838208⟩, 29, [], 29⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285766930 4831838208 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 31086 (mod 524288): B = 286494994 (mod 4831838208), clock 29, endpoint 7657130 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨286494994, 4831838208⟩, 29, [], 29⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286494994 4831838208 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 31105 (mod 524288): B = 286670098 (mod 4831838208), clock 29, endpoint 7661810 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨286670098, 4831838208⟩, 29, [], 29⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286670098 4831838208 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 31200 (mod 524288): B = 287545618 (mod 4831838208), clock 29, endpoint 7685210 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨287545618, 4831838208⟩, 29, [], 29⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287545618 4831838208 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 31263 (mod 524288): B = 288126226 (mod 4831838208), clock 29, endpoint 2566910 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨288126226, 4831838208⟩, 29, [], 29⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288126226 4831838208 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 31803 (mod 524288): B = 293102866 (mod 4831838208), clock 29, endpoint 23501213 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨293102866, 4831838208⟩, 29, [], 29⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293102866 4831838208 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 32167 (mod 524288): B = 296457490 (mod 4831838208), clock 29, endpoint 2641133 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨296457490, 4831838208⟩, 29, [], 29⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296457490 4831838208 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 32233 (mod 524288): B = 297065746 (mod 4831838208), clock 29, endpoint 23818961 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨297065746, 4831838208⟩, 29, [], 29⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297065746 4831838208 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 32643 (mod 524288): B = 300844306 (mod 4831838208), clock 29, endpoint 24121928 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨300844306, 4831838208⟩, 29, [], 29⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300844306 4831838208 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 32786 (mod 524288): B = 302162194 (mod 4831838208), clock 29, endpoint 24227597 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨302162194, 4831838208⟩, 29, [], 29⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302162194 4831838208 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 32951 (mod 524288): B = 303682834 (mod 4831838208), clock 29, endpoint 8116508 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨303682834, 4831838208⟩, 29, [], 29⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303682834 4831838208 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 32966 (mod 524288): B = 303821074 (mod 4831838208), clock 29, endpoint 24360608 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨303821074, 4831838208⟩, 29, [], 29⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303821074 4831838208 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 33065 (mod 524288): B = 304733458 (mod 4831838208), clock 29, endpoint 8144588 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨304733458, 4831838208⟩, 29, [], 29⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304733458 4831838208 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 33113 (mod 524288): B = 305175826 (mod 4831838208), clock 29, endpoint 220223087 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨305175826, 4831838208⟩, 29, [], 29⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305175826 4831838208 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 33186 (mod 524288): B = 305848594 (mod 4831838208), clock 29, endpoint 220708577 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨305848594, 4831838208⟩, 29, [], 29⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305848594 4831838208 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 33676 (mod 524288): B = 310364434 (mod 4831838208), clock 29, endpoint 74655776 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨310364434, 4831838208⟩, 29, [], 29⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310364434 4831838208 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 33728 (mod 524288): B = 310843666 (mod 4831838208), clock 29, endpoint 24923684 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨310843666, 4831838208⟩, 29, [], 29⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310843666 4831838208 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 33744 (mod 524288): B = 310991122 (mod 4831838208), clock 29, endpoint 24935507 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨310991122, 4831838208⟩, 29, [], 29⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310991122 4831838208 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 33913 (mod 524288): B = 312548626 (mod 4831838208), clock 29, endpoint 75181166 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨312548626, 4831838208⟩, 29, [], 29⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312548626 4831838208 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 33937 (mod 524288): B = 312769810 (mod 4831838208), clock 29, endpoint 25078124 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨312769810, 4831838208⟩, 29, [], 29⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312769810 4831838208 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 34187 (mod 524288): B = 315073810 (mod 4831838208), clock 29, endpoint 2806985 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨315073810, 4831838208⟩, 29, [], 29⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315073810 4831838208 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 34632 (mod 524288): B = 319174930 (mod 4831838208), clock 29, endpoint 25591691 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨319174930, 4831838208⟩, 29, [], 29⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319174930 4831838208 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 34794 (mod 524288): B = 320667922 (mod 4831838208), clock 29, endpoint 8570468 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨320667922, 4831838208⟩, 29, [], 29⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320667922 4831838208 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 34879 (mod 524288): B = 321451282 (mod 4831838208), clock 29, endpoint 2863802 + 43046721 z. -/
def route212 : Chain :=
  ⟨⟨321451282, 4831838208⟩, 29, [], 29⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321451282 4831838208 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 34898 (mod 524288): B = 321626386 (mod 4831838208), clock 29, endpoint 25788251 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨321626386, 4831838208⟩, 29, [], 29⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321626386 4831838208 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 34949 (mod 524288): B = 322096402 (mod 4831838208), clock 29, endpoint 8608646 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨322096402, 4831838208⟩, 29, [], 29⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322096402 4831838208 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 35112 (mod 524288): B = 323598610 (mod 4831838208), clock 29, endpoint 77839157 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨323598610, 4831838208⟩, 29, [], 29⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323598610 4831838208 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 35515 (mod 524288): B = 327312658 (mod 4831838208), clock 29, endpoint 26244182 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨327312658, 4831838208⟩, 29, [], 29⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327312658 4831838208 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 35707 (mod 524288): B = 329082130 (mod 4831838208), clock 29, endpoint 26386058 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨329082130, 4831838208⟩, 29, [], 29⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329082130 4831838208 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 35969 (mod 524288): B = 331496722 (mod 4831838208), clock 29, endpoint 79738985 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨331496722, 4831838208⟩, 29, [], 29⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331496722 4831838208 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 36287 (mod 524288): B = 334427410 (mod 4831838208), clock 29, endpoint 26814647 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨334427410, 4831838208⟩, 29, [], 29⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334427410 4831838208 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 36317 (mod 524288): B = 334703890 (mod 4831838208), clock 29, endpoint 8945606 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨334703890, 4831838208⟩, 29, [], 29⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334703890 4831838208 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 36541 (mod 524288): B = 336768274 (mod 4831838208), clock 29, endpoint 27002342 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨336768274, 4831838208⟩, 29, [], 29⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336768274 4831838208 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 36801 (mod 524288): B = 339164434 (mod 4831838208), clock 29, endpoint 27194465 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨339164434, 4831838208⟩, 29, [], 29⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339164434 4831838208 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 36814 (mod 524288): B = 339284242 (mod 4831838208), clock 29, endpoint 9068024 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨339284242, 4831838208⟩, 29, [], 29⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339284242 4831838208 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 36879 (mod 524288): B = 339883282 (mod 4831838208), clock 29, endpoint 9084035 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨339883282, 4831838208⟩, 29, [], 29⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339883282 4831838208 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 37023 (mod 524288): B = 341210386 (mod 4831838208), clock 29, endpoint 9119504 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨341210386, 4831838208⟩, 29, [], 29⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341210386 4831838208 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 37505 (mod 524288): B = 345652498 (mod 4831838208), clock 29, endpoint 27714683 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨345652498, 4831838208⟩, 29, [], 29⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345652498 4831838208 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 37881 (mod 524288): B = 349117714 (mod 4831838208), clock 29, endpoint 83977580 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨349117714, 4831838208⟩, 29, [], 29⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349117714 4831838208 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 37889 (mod 524288): B = 349191442 (mod 4831838208), clock 29, endpoint 9332813 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨349191442, 4831838208⟩, 29, [], 29⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349191442 4831838208 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 38125 (mod 524288): B = 351366418 (mod 4831838208), clock 29, endpoint 9390944 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨351366418, 4831838208⟩, 29, [], 29⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351366418 4831838208 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 38397 (mod 524288): B = 353873170 (mod 4831838208), clock 29, endpoint 3152648 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨353873170, 4831838208⟩, 29, [], 29⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353873170 4831838208 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 38409 (mod 524288): B = 353983762 (mod 4831838208), clock 29, endpoint 28382690 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨353983762, 4831838208⟩, 29, [], 29⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353983762 4831838208 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 38761 (mod 524288): B = 357227794 (mod 4831838208), clock 29, endpoint 28642799 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨357227794, 4831838208⟩, 29, [], 29⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357227794 4831838208 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 39001 (mod 524288): B = 359439634 (mod 4831838208), clock 29, endpoint 86460437 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨359439634, 4831838208⟩, 29, [], 29⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359439634 4831838208 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 39583 (mod 524288): B = 364803346 (mod 4831838208), clock 29, endpoint 87750641 + 1162261467 z. -/
def route234 : Chain :=
  ⟨⟨364803346, 4831838208⟩, 29, [], 29⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364803346 4831838208 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 39598 (mod 524288): B = 364941586 (mod 4831838208), clock 29, endpoint 29261297 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨364941586, 4831838208⟩, 29, [], 29⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364941586 4831838208 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 39611 (mod 524288): B = 365061394 (mod 4831838208), clock 29, endpoint 3252323 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨365061394, 4831838208⟩, 29, [], 29⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365061394 4831838208 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 39722 (mod 524288): B = 366084370 (mod 4831838208), clock 29, endpoint 29352926 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨366084370, 4831838208⟩, 29, [], 29⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366084370 4831838208 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 39811 (mod 524288): B = 366904594 (mod 4831838208), clock 29, endpoint 9806231 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨366904594, 4831838208⟩, 29, [], 29⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366904594 4831838208 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 40065 (mod 524288): B = 369245458 (mod 4831838208), clock 29, endpoint 266457458 + 3486784401 z. -/
def route239 : Chain :=
  ⟨⟨369245458, 4831838208⟩, 29, [], 29⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369245458 4831838208 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 40626 (mod 524288): B = 374415634 (mod 4831838208), clock 29, endpoint 30020933 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨374415634, 4831838208⟩, 29, [], 29⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374415634 4831838208 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 40637 (mod 524288): B = 374517010 (mod 4831838208), clock 29, endpoint 3336563 + 43046721 z. -/
def route241 : Chain :=
  ⟨⟨374517010, 4831838208⟩, 29, [], 29⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374517010 4831838208 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 40743 (mod 524288): B = 375493906 (mod 4831838208), clock 29, endpoint 3345266 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨375493906, 4831838208⟩, 29, [], 29⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375493906 4831838208 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 40816 (mod 524288): B = 376166674 (mod 4831838208), clock 29, endpoint 3351260 + 43046721 z. -/
def route243 : Chain :=
  ⟨⟨376166674, 4831838208⟩, 29, [], 29⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376166674 4831838208 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 40829 (mod 524288): B = 376286482 (mod 4831838208), clock 29, endpoint 90512822 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨376286482, 4831838208⟩, 29, [], 29⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376286482 4831838208 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 40837 (mod 524288): B = 376360210 (mod 4831838208), clock 29, endpoint 10058951 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨376360210, 4831838208⟩, 29, [], 29⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376360210 4831838208 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 41053 (mod 524288): B = 378350866 (mod 4831838208), clock 29, endpoint 30336464 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨378350866, 4831838208⟩, 29, [], 29⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378350866 4831838208 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 41109 (mod 524288): B = 378866962 (mod 4831838208), clock 29, endpoint 3375317 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨378866962, 4831838208⟩, 29, [], 29⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378866962 4831838208 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 41348 (mod 524288): B = 381069586 (mod 4831838208), clock 29, endpoint 91663355 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨381069586, 4831838208⟩, 29, [], 29⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381069586 4831838208 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 41577 (mod 524288): B = 383180050 (mod 4831838208), clock 29, endpoint 30723671 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨383180050, 4831838208⟩, 29, [], 29⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 383180050 4831838208 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 41682 (mod 524288): B = 384147730 (mod 4831838208), clock 29, endpoint 30801260 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨384147730, 4831838208⟩, 29, [], 29⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384147730 4831838208 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 41833 (mod 524288): B = 385539346 (mod 4831838208), clock 29, endpoint 92738522 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨385539346, 4831838208⟩, 29, [], 29⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385539346 4831838208 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 41906 (mod 524288): B = 386212114 (mod 4831838208), clock 29, endpoint 92900351 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨386212114, 4831838208⟩, 29, [], 29⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386212114 4831838208 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 42052 (mod 524288): B = 387557650 (mod 4831838208), clock 29, endpoint 93224009 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨387557650, 4831838208⟩, 29, [], 29⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387557650 4831838208 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 42538 (mod 524288): B = 392036626 (mod 4831838208), clock 29, endpoint 31433798 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨392036626, 4831838208⟩, 29, [], 29⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392036626 4831838208 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 42861 (mod 524288): B = 395013394 (mod 4831838208), clock 29, endpoint 31672478 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨395013394, 4831838208⟩, 29, [], 29⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395013394 4831838208 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 43074 (mod 524288): B = 396976402 (mod 4831838208), clock 29, endpoint 10609958 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨396976402, 4831838208⟩, 29, [], 29⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396976402 4831838208 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 43093 (mod 524288): B = 397151506 (mod 4831838208), clock 29, endpoint 10614638 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨397151506, 4831838208⟩, 29, [], 29⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397151506 4831838208 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 43199 (mod 524288): B = 398128402 (mod 4831838208), clock 29, endpoint 95766725 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨398128402, 4831838208⟩, 29, [], 29⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398128402 4831838208 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 43333 (mod 524288): B = 399363346 (mod 4831838208), clock 29, endpoint 96063779 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨399363346, 4831838208⟩, 29, [], 29⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399363346 4831838208 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 43442 (mod 524288): B = 400367890 (mod 4831838208), clock 29, endpoint 32101805 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨400367890, 4831838208⟩, 29, [], 29⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400367890 4831838208 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 43604 (mod 524288): B = 401860882 (mod 4831838208), clock 29, endpoint 32221514 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨401860882, 4831838208⟩, 29, [], 29⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401860882 4831838208 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 43680 (mod 524288): B = 402561298 (mod 4831838208), clock 29, endpoint 32277674 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨402561298, 4831838208⟩, 29, [], 29⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402561298 4831838208 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 43687 (mod 524288): B = 402625810 (mod 4831838208), clock 29, endpoint 10760951 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨402625810, 4831838208⟩, 29, [], 29⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402625810 4831838208 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 43765 (mod 524288): B = 403344658 (mod 4831838208), clock 29, endpoint 32340485 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨403344658, 4831838208⟩, 29, [], 29⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403344658 4831838208 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 43818 (mod 524288): B = 403833106 (mod 4831838208), clock 29, endpoint 97138946 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨403833106, 4831838208⟩, 29, [], 29⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403833106 4831838208 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 44062 (mod 524288): B = 406081810 (mod 4831838208), clock 29, endpoint 10853318 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨406081810, 4831838208⟩, 29, [], 29⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406081810 4831838208 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 44253 (mod 524288): B = 407842066 (mod 4831838208), clock 29, endpoint 3633455 + 43046721 z. -/
def route267 : Chain :=
  ⟨⟨407842066, 4831838208⟩, 29, [], 29⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407842066 4831838208 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 44460 (mod 524288): B = 409749778 (mod 4831838208), clock 29, endpoint 32854052 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨409749778, 4831838208⟩, 29, [], 29⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409749778 4831838208 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 44584 (mod 524288): B = 410892562 (mod 4831838208), clock 29, endpoint 32945681 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨410892562, 4831838208⟩, 29, [], 29⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410892562 4831838208 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 44622 (mod 524288): B = 411242770 (mod 4831838208), clock 29, endpoint 32973761 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨411242770, 4831838208⟩, 29, [], 29⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411242770 4831838208 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 44688 (mod 524288): B = 411851026 (mod 4831838208), clock 29, endpoint 33022532 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨411851026, 4831838208⟩, 29, [], 29⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411851026 4831838208 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 44698 (mod 524288): B = 411943186 (mod 4831838208), clock 29, endpoint 33029921 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨411943186, 4831838208⟩, 29, [], 29⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411943186 4831838208 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 44793 (mod 524288): B = 412818706 (mod 4831838208), clock 29, endpoint 33100121 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨412818706, 4831838208⟩, 29, [], 29⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 412818706 4831838208 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 44847 (mod 524288): B = 413316370 (mod 4831838208), clock 29, endpoint 3682226 + 43046721 z. -/
def route274 : Chain :=
  ⟨⟨413316370, 4831838208⟩, 29, [], 29⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413316370 4831838208 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 44860 (mod 524288): B = 413436178 (mod 4831838208), clock 29, endpoint 33149630 + 387420489 z. -/
def route275 : Chain :=
  ⟨⟨413436178, 4831838208⟩, 29, [], 29⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413436178 4831838208 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 44909 (mod 524288): B = 413887762 (mod 4831838208), clock 29, endpoint 11061947 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨413887762, 4831838208⟩, 29, [], 29⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413887762 4831838208 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 44936 (mod 524288): B = 414136594 (mod 4831838208), clock 29, endpoint 33205790 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨414136594, 4831838208⟩, 29, [], 29⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414136594 4831838208 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 45349 (mod 524288): B = 417942802 (mod 4831838208), clock 29, endpoint 100532927 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨417942802, 4831838208⟩, 29, [], 29⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417942802 4831838208 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 45385 (mod 524288): B = 418274578 (mod 4831838208), clock 29, endpoint 100612730 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨418274578, 4831838208⟩, 29, [], 29⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418274578 4831838208 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 46002 (mod 524288): B = 423960850 (mod 4831838208), clock 29, endpoint 305941556 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨423960850, 4831838208⟩, 29, [], 29⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423960850 4831838208 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 46324 (mod 524288): B = 426928402 (mod 4831838208), clock 29, endpoint 102694340 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨426928402, 4831838208⟩, 29, [], 29⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426928402 4831838208 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 46682 (mod 524288): B = 430227730 (mod 4831838208), clock 29, endpoint 103487969 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨430227730, 4831838208⟩, 29, [], 29⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430227730 4831838208 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 46807 (mod 524288): B = 431379730 (mod 4831838208), clock 29, endpoint 34588358 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨431379730, 4831838208⟩, 29, [], 29⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431379730 4831838208 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 46994 (mod 524288): B = 433103122 (mod 4831838208), clock 29, endpoint 11575514 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨433103122, 4831838208⟩, 29, [], 29⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433103122 4831838208 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 47028 (mod 524288): B = 433416466 (mod 4831838208), clock 29, endpoint 104254994 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨433416466, 4831838208⟩, 29, [], 29⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433416466 4831838208 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 47514 (mod 524288): B = 437895442 (mod 4831838208), clock 29, endpoint 35110793 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨437895442, 4831838208⟩, 29, [], 29⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437895442 4831838208 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 47552 (mod 524288): B = 438245650 (mod 4831838208), clock 29, endpoint 35138873 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨438245650, 4831838208⟩, 29, [], 29⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438245650 4831838208 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 47770 (mod 524288): B = 440254738 (mod 4831838208), clock 29, endpoint 105899888 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨440254738, 4831838208⟩, 29, [], 29⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440254738 4831838208 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 47776 (mod 524288): B = 440310034 (mod 4831838208), clock 29, endpoint 105913190 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨440310034, 4831838208⟩, 29, [], 29⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440310034 4831838208 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 47879 (mod 524288): B = 441259282 (mod 4831838208), clock 29, endpoint 11793503 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨441259282, 4831838208⟩, 29, [], 29⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441259282 4831838208 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 47995 (mod 524288): B = 442328338 (mod 4831838208), clock 29, endpoint 106398677 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨442328338, 4831838208⟩, 29, [], 29⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442328338 4831838208 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 48031 (mod 524288): B = 442660114 (mod 4831838208), clock 29, endpoint 11830943 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨442660114, 4831838208⟩, 29, [], 29⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442660114 4831838208 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 48069 (mod 524288): B = 443010322 (mod 4831838208), clock 29, endpoint 11840303 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨443010322, 4831838208⟩, 29, [], 29⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443010322 4831838208 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 48107 (mod 524288): B = 443360530 (mod 4831838208), clock 29, endpoint 11849663 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨443360530, 4831838208⟩, 29, [], 29⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443360530 4831838208 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 48415 (mod 524288): B = 446199058 (mod 4831838208), clock 29, endpoint 35776586 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨446199058, 4831838208⟩, 29, [], 29⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446199058 4831838208 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 48656 (mod 524288): B = 448420114 (mod 4831838208), clock 29, endpoint 35954669 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨448420114, 4831838208⟩, 29, [], 29⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448420114 4831838208 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 48798 (mod 524288): B = 449728786 (mod 4831838208), clock 29, endpoint 36059600 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨449728786, 4831838208⟩, 29, [], 29⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449728786 4831838208 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 48865 (mod 524288): B = 450346258 (mod 4831838208), clock 29, endpoint 36109109 + 387420489 z. -/
def route298 : Chain :=
  ⟨⟨450346258, 4831838208⟩, 29, [], 29⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450346258 4831838208 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 48897 (mod 524288): B = 450641170 (mod 4831838208), clock 29, endpoint 12044252 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨450641170, 4831838208⟩, 29, [], 29⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450641170 4831838208 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 49064 (mod 524288): B = 452180242 (mod 4831838208), clock 29, endpoint 108768476 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨452180242, 4831838208⟩, 29, [], 29⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452180242 4831838208 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 49721 (mod 524288): B = 458235154 (mod 4831838208), clock 29, endpoint 36741647 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨458235154, 4831838208⟩, 29, [], 29⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458235154 4831838208 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 49826 (mod 524288): B = 459202834 (mod 4831838208), clock 29, endpoint 36819236 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨459202834, 4831838208⟩, 29, [], 29⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459202834 4831838208 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 50048 (mod 524288): B = 461248786 (mod 4831838208), clock 29, endpoint 12327761 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨461248786, 4831838208⟩, 29, [], 29⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461248786 4831838208 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 50299 (mod 524288): B = 463562002 (mod 4831838208), clock 29, endpoint 37168757 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨463562002, 4831838208⟩, 29, [], 29⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463562002 4831838208 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 50361 (mod 524288): B = 464133394 (mod 4831838208), clock 29, endpoint 111643715 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨464133394, 4831838208⟩, 29, [], 29⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464133394 4831838208 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 50410 (mod 524288): B = 464584978 (mod 4831838208), clock 29, endpoint 4138976 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨464584978, 4831838208⟩, 29, [], 29⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464584978 4831838208 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 50625 (mod 524288): B = 466566418 (mod 4831838208), clock 29, endpoint 37409654 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨466566418, 4831838208⟩, 29, [], 29⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466566418 4831838208 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 50697 (mod 524288): B = 467229970 (mod 4831838208), clock 29, endpoint 112388573 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨467229970, 4831838208⟩, 29, [], 29⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467229970 4831838208 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 50743 (mod 524288): B = 467653906 (mod 4831838208), clock 29, endpoint 12498950 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨467653906, 4831838208⟩, 29, [], 29⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467653906 4831838208 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 50846 (mod 524288): B = 468603154 (mod 4831838208), clock 29, endpoint 12524321 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨468603154, 4831838208⟩, 29, [], 29⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468603154 4831838208 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 51449 (mod 524288): B = 474160402 (mod 4831838208), clock 29, endpoint 1026500708 + 10460353203 z. -/
def route311 : Chain :=
  ⟨⟨474160402, 4831838208⟩, 29, [], 29⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474160402 4831838208 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 51728 (mod 524288): B = 476731666 (mod 4831838208), clock 29, endpoint 114674132 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨476731666, 4831838208⟩, 29, [], 29⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476731666 4831838208 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 52194 (mod 524288): B = 481026322 (mod 4831838208), clock 29, endpoint 38569061 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨481026322, 4831838208⟩, 29, [], 29⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481026322 4831838208 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 52511 (mod 524288): B = 483947794 (mod 4831838208), clock 29, endpoint 4311479 + 43046721 z. -/
def route314 : Chain :=
  ⟨⟨483947794, 4831838208⟩, 29, [], 29⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483947794 4831838208 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 52711 (mod 524288): B = 485790994 (mod 4831838208), clock 29, endpoint 12983699 + 129140163 z. -/
def route315 : Chain :=
  ⟨⟨485790994, 4831838208⟩, 29, [], 29⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485790994 4831838208 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 52927 (mod 524288): B = 487781650 (mod 4831838208), clock 29, endpoint 39110708 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨487781650, 4831838208⟩, 29, [], 29⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487781650 4831838208 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 53537 (mod 524288): B = 493403410 (mod 4831838208), clock 29, endpoint 39561464 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨493403410, 4831838208⟩, 29, [], 29⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493403410 4831838208 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 53632 (mod 524288): B = 494278930 (mod 4831838208), clock 29, endpoint 39631664 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨494278930, 4831838208⟩, 29, [], 29⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494278930 4831838208 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 53757 (mod 524288): B = 495430930 (mod 4831838208), clock 29, endpoint 4413782 + 43046721 z. -/
def route319 : Chain :=
  ⟨⟨495430930, 4831838208⟩, 29, [], 29⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495430930 4831838208 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 54101 (mod 524288): B = 498601234 (mod 4831838208), clock 29, endpoint 13326077 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨498601234, 4831838208⟩, 29, [], 29⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498601234 4831838208 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 54208 (mod 524288): B = 499587346 (mod 4831838208), clock 29, endpoint 120171890 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨499587346, 4831838208⟩, 29, [], 29⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499587346 4831838208 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 54450 (mod 524288): B = 501817618 (mod 4831838208), clock 29, endpoint 40236122 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨501817618, 4831838208⟩, 29, [], 29⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501817618 4831838208 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 54539 (mod 524288): B = 502637842 (mod 4831838208), clock 29, endpoint 4477988 + 43046721 z. -/
def route323 : Chain :=
  ⟨⟨502637842, 4831838208⟩, 29, [], 29⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502637842 4831838208 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 54617 (mod 524288): B = 503356690 (mod 4831838208), clock 29, endpoint 121078577 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨503356690, 4831838208⟩, 29, [], 29⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503356690 4831838208 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 54650 (mod 524288): B = 503660818 (mod 4831838208), clock 29, endpoint 40383911 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨503660818, 4831838208⟩, 29, [], 29⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503660818 4831838208 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 54697 (mod 524288): B = 504093970 (mod 4831838208), clock 29, endpoint 40418642 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨504093970, 4831838208⟩, 29, [], 29⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504093970 4831838208 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 54754 (mod 524288): B = 504619282 (mod 4831838208), clock 29, endpoint 40460762 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨504619282, 4831838208⟩, 29, [], 29⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504619282 4831838208 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 54891 (mod 524288): B = 505881874 (mod 4831838208), clock 29, endpoint 13520666 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨505881874, 4831838208⟩, 29, [], 29⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505881874 4831838208 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 54945 (mod 524288): B = 506379538 (mod 4831838208), clock 29, endpoint 40601900 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨506379538, 4831838208⟩, 29, [], 29⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506379538 4831838208 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 55081 (mod 524288): B = 507632914 (mod 4831838208), clock 29, endpoint 13567466 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨507632914, 4831838208⟩, 29, [], 29⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507632914 4831838208 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 55594 (mod 524288): B = 512360722 (mod 4831838208), clock 29, endpoint 13693826 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨512360722, 4831838208⟩, 29, [], 29⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512360722 4831838208 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 55616 (mod 524288): B = 512563474 (mod 4831838208), clock 29, endpoint 123293198 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨512563474, 4831838208⟩, 29, [], 29⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512563474 4831838208 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 55630 (mod 524288): B = 512692498 (mod 4831838208), clock 29, endpoint 41108078 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨512692498, 4831838208⟩, 29, [], 29⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512692498 4831838208 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 55867 (mod 524288): B = 514876690 (mod 4831838208), clock 29, endpoint 41283209 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨514876690, 4831838208⟩, 29, [], 29⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514876690 4831838208 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 55954 (mod 524288): B = 515678482 (mod 4831838208), clock 29, endpoint 372127466 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨515678482, 4831838208⟩, 29, [], 29⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515678482 4831838208 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 55975 (mod 524288): B = 515872018 (mod 4831838208), clock 29, endpoint 1531964 + 14348907 z. -/
def route336 : Chain :=
  ⟨⟨515872018, 4831838208⟩, 29, [], 29⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515872018 4831838208 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 55977 (mod 524288): B = 515890450 (mod 4831838208), clock 29, endpoint 124093478 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨515890450, 4831838208⟩, 29, [], 29⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515890450 4831838208 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 56194 (mod 524288): B = 517890322 (mod 4831838208), clock 29, endpoint 13841615 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨517890322, 4831838208⟩, 29, [], 29⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517890322 4831838208 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 56705 (mod 524288): B = 522599698 (mod 4831838208), clock 29, endpoint 41902445 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨522599698, 4831838208⟩, 29, [], 29⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522599698 4831838208 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 56759 (mod 524288): B = 523097362 (mod 4831838208), clock 29, endpoint 41942348 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨523097362, 4831838208⟩, 29, [], 29⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523097362 4831838208 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 56872 (mod 524288): B = 524138770 (mod 4831838208), clock 29, endpoint 126077546 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨524138770, 4831838208⟩, 29, [], 29⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524138770 4831838208 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 56889 (mod 524288): B = 524295442 (mod 4831838208), clock 29, endpoint 14012804 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨524295442, 4831838208⟩, 29, [], 29⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524295442 4831838208 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 56980 (mod 524288): B = 525134098 (mod 4831838208), clock 29, endpoint 126316964 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨525134098, 4831838208⟩, 29, [], 29⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525134098 4831838208 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 57391 (mod 524288): B = 528921874 (mod 4831838208), clock 29, endpoint 1570718 + 14348907 z. -/
def route344 : Chain :=
  ⟨⟨528921874, 4831838208⟩, 29, [], 29⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528921874 4831838208 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 57409 (mod 524288): B = 529087762 (mod 4831838208), clock 29, endpoint 42422663 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨529087762, 4831838208⟩, 29, [], 29⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529087762 4831838208 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 57466 (mod 524288): B = 529613074 (mod 4831838208), clock 29, endpoint 42464783 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨529613074, 4831838208⟩, 29, [], 29⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529613074 4831838208 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 57709 (mod 524288): B = 531852562 (mod 4831838208), clock 29, endpoint 127933040 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨531852562, 4831838208⟩, 29, [], 29⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531852562 4831838208 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 57821 (mod 524288): B = 532884754 (mod 4831838208), clock 29, endpoint 4747457 + 43046721 z. -/
def route348 : Chain :=
  ⟨⟨532884754, 4831838208⟩, 29, [], 29⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532884754 4831838208 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 57960 (mod 524288): B = 534165778 (mod 4831838208), clock 29, endpoint 42829823 + 387420489 z. -/
def route349 : Chain :=
  ⟨⟨534165778, 4831838208⟩, 29, [], 29⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534165778 4831838208 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 58693 (mod 524288): B = 540921106 (mod 4831838208), clock 29, endpoint 43371470 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨540921106, 4831838208⟩, 29, [], 29⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540921106 4831838208 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 58741 (mod 524288): B = 541363474 (mod 4831838208), clock 29, endpoint 43406939 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨541363474, 4831838208⟩, 29, [], 29⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541363474 4831838208 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 58746 (mod 524288): B = 541409554 (mod 4831838208), clock 29, endpoint 130231901 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨541409554, 4831838208⟩, 29, [], 29⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541409554 4831838208 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 58749 (mod 524288): B = 541437202 (mod 4831838208), clock 29, endpoint 4823651 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨541437202, 4831838208⟩, 29, [], 29⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541437202 4831838208 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 59055 (mod 524288): B = 544257298 (mod 4831838208), clock 29, endpoint 14546324 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨544257298, 4831838208⟩, 29, [], 29⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544257298 4831838208 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 59077 (mod 524288): B = 544460050 (mod 4831838208), clock 29, endpoint 14551742 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨544460050, 4831838208⟩, 29, [], 29⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544460050 4831838208 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 59141 (mod 524288): B = 545049874 (mod 4831838208), clock 29, endpoint 393322655 + 3486784401 z. -/
def route356 : Chain :=
  ⟨⟨545049874, 4831838208⟩, 29, [], 29⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545049874 4831838208 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 59317 (mod 524288): B = 546671890 (mod 4831838208), clock 29, endpoint 131497715 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨546671890, 4831838208⟩, 29, [], 29⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546671890 4831838208 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 59502 (mod 524288): B = 548376850 (mod 4831838208), clock 29, endpoint 43969277 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨548376850, 4831838208⟩, 29, [], 29⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548376850 4831838208 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 59552 (mod 524288): B = 548837650 (mod 4831838208), clock 29, endpoint 14668742 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨548837650, 4831838208⟩, 29, [], 29⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548837650 4831838208 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 59616 (mod 524288): B = 549427474 (mod 4831838208), clock 29, endpoint 44053517 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨549427474, 4831838208⟩, 29, [], 29⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549427474 4831838208 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 59721 (mod 524288): B = 550395154 (mod 4831838208), clock 29, endpoint 44131106 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨550395154, 4831838208⟩, 29, [], 29⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550395154 4831838208 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 59730 (mod 524288): B = 550478098 (mod 4831838208), clock 29, endpoint 44137757 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨550478098, 4831838208⟩, 29, [], 29⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550478098 4831838208 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 59736 (mod 524288): B = 550533394 (mod 4831838208), clock 29, endpoint 132426569 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨550533394, 4831838208⟩, 29, [], 29⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550533394 4831838208 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 60509 (mod 524288): B = 557657362 (mod 4831838208), clock 29, endpoint 44713397 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨557657362, 4831838208⟩, 29, [], 29⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557657362 4831838208 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 60520 (mod 524288): B = 557758738 (mod 4831838208), clock 29, endpoint 44721524 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨557758738, 4831838208⟩, 29, [], 29⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557758738 4831838208 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 61113 (mod 524288): B = 563223826 (mod 4831838208), clock 29, endpoint 15053240 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨563223826, 4831838208⟩, 29, [], 29⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563223826 4831838208 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 61568 (mod 524288): B = 567417106 (mod 4831838208), clock 29, endpoint 136487816 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨567417106, 4831838208⟩, 29, [], 29⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567417106 4831838208 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 61633 (mod 524288): B = 568016146 (mod 4831838208), clock 29, endpoint 45543971 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨568016146, 4831838208⟩, 29, [], 29⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568016146 4831838208 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 61781 (mod 524288): B = 569380114 (mod 4831838208), clock 29, endpoint 136960004 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨569380114, 4831838208⟩, 29, [], 29⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569380114 4831838208 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 61800 (mod 524288): B = 569555218 (mod 4831838208), clock 29, endpoint 137002124 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨569555218, 4831838208⟩, 29, [], 29⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569555218 4831838208 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 61914 (mod 524288): B = 570605842 (mod 4831838208), clock 29, endpoint 137254844 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨570605842, 4831838208⟩, 29, [], 29⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570605842 4831838208 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 61922 (mod 524288): B = 570679570 (mod 4831838208), clock 29, endpoint 15252509 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨570679570, 4831838208⟩, 29, [], 29⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570679570 4831838208 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 61957 (mod 524288): B = 571002130 (mod 4831838208), clock 29, endpoint 45783389 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨571002130, 4831838208⟩, 29, [], 29⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571002130 4831838208 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 62024 (mod 524288): B = 571619602 (mod 4831838208), clock 29, endpoint 412496084 + 3486784401 z. -/
def route374 : Chain :=
  ⟨⟨571619602, 4831838208⟩, 29, [], 29⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571619602 4831838208 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 62085 (mod 524288): B = 572181778 (mod 4831838208), clock 29, endpoint 137633924 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨572181778, 4831838208⟩, 29, [], 29⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572181778 4831838208 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 62089 (mod 524288): B = 572218642 (mod 4831838208), clock 29, endpoint 45880931 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨572218642, 4831838208⟩, 29, [], 29⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572218642 4831838208 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 63359 (mod 524288): B = 583922962 (mod 4831838208), clock 29, endpoint 5202155 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨583922962, 4831838208⟩, 29, [], 29⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583922962 4831838208 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 63517 (mod 524288): B = 585379090 (mod 4831838208), clock 29, endpoint 46936145 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨585379090, 4831838208⟩, 29, [], 29⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585379090 4831838208 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 63646 (mod 524288): B = 586567954 (mod 4831838208), clock 29, endpoint 141094406 + 1162261467 z. -/
def route379 : Chain :=
  ⟨⟨586567954, 4831838208⟩, 29, [], 29⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586567954 4831838208 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 64271 (mod 524288): B = 592327954 (mod 4831838208), clock 29, endpoint 5277035 + 43046721 z. -/
def route380 : Chain :=
  ⟨⟨592327954, 4831838208⟩, 29, [], 29⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592327954 4831838208 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 64605 (mod 524288): B = 595406098 (mod 4831838208), clock 29, endpoint 5304458 + 43046721 z. -/
def route381 : Chain :=
  ⟨⟨595406098, 4831838208⟩, 29, [], 29⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595406098 4831838208 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 64697 (mod 524288): B = 596253970 (mod 4831838208), clock 29, endpoint 47808101 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨596253970, 4831838208⟩, 29, [], 29⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596253970 4831838208 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 65289 (mod 524288): B = 601709842 (mod 4831838208), clock 29, endpoint 144736670 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨601709842, 4831838208⟩, 29, [], 29⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601709842 4831838208 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 65606 (mod 524288): B = 604631314 (mod 4831838208), clock 29, endpoint 145439408 + 1162261467 z. -/
def route384 : Chain :=
  ⟨⟨604631314, 4831838208⟩, 29, [], 29⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604631314 4831838208 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 65825 (mod 524288): B = 606649618 (mod 4831838208), clock 29, endpoint 145924895 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨606649618, 4831838208⟩, 29, [], 29⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606649618 4831838208 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 65831 (mod 524288): B = 606704914 (mod 4831838208), clock 29, endpoint 16215356 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨606704914, 4831838208⟩, 29, [], 29⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 606704914 4831838208 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 66086 (mod 524288): B = 609054994 (mod 4831838208), clock 29, endpoint 48834497 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨609054994, 4831838208⟩, 29, [], 29⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609054994 4831838208 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 66879 (mod 524288): B = 616363282 (mod 4831838208), clock 29, endpoint 16473494 + 129140163 z. -/
def route388 : Chain :=
  ⟨⟨616363282, 4831838208⟩, 29, [], 29⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616363282 4831838208 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 67475 (mod 524288): B = 621856018 (mod 4831838208), clock 29, endpoint 49860893 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨621856018, 4831838208⟩, 29, [], 29⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621856018 4831838208 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 67570 (mod 524288): B = 622731538 (mod 4831838208), clock 29, endpoint 49931093 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨622731538, 4831838208⟩, 29, [], 29⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622731538 4831838208 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 67688 (mod 524288): B = 623819026 (mod 4831838208), clock 29, endpoint 16672763 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨623819026, 4831838208⟩, 29, [], 29⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 623819026 4831838208 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 67745 (mod 524288): B = 624344338 (mod 4831838208), clock 29, endpoint 16686803 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨624344338, 4831838208⟩, 29, [], 29⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624344338 4831838208 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 67981 (mod 524288): B = 626519314 (mod 4831838208), clock 29, endpoint 16744934 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨626519314, 4831838208⟩, 29, [], 29⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626519314 4831838208 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 68322 (mod 524288): B = 629661970 (mod 4831838208), clock 29, endpoint 50486780 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨629661970, 4831838208⟩, 29, [], 29⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629661970 4831838208 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 68484 (mod 524288): B = 631154962 (mod 4831838208), clock 29, endpoint 50606489 + 387420489 z. -/
def route395 : Chain :=
  ⟨⟨631154962, 4831838208⟩, 29, [], 29⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631154962 4831838208 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 68655 (mod 524288): B = 632730898 (mod 4831838208), clock 29, endpoint 1878995 + 14348907 z. -/
def route396 : Chain :=
  ⟨⟨632730898, 4831838208⟩, 29, [], 29⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632730898 4831838208 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 68803 (mod 524288): B = 634094866 (mod 4831838208), clock 29, endpoint 152526638 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨634094866, 4831838208⟩, 29, [], 29⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634094866 4831838208 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 68857 (mod 524288): B = 634592530 (mod 4831838208), clock 29, endpoint 152646347 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨634592530, 4831838208⟩, 29, [], 29⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634592530 4831838208 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 68858 (mod 524288): B = 634601746 (mod 4831838208), clock 29, endpoint 16960952 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨634601746, 4831838208⟩, 29, [], 29⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634601746 4831838208 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 69097 (mod 524288): B = 636804370 (mod 4831838208), clock 29, endpoint 153178391 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨636804370, 4831838208⟩, 29, [], 29⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636804370 4831838208 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 69101 (mod 524288): B = 636841234 (mod 4831838208), clock 29, endpoint 51062420 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨636841234, 4831838208⟩, 29, [], 29⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636841234 4831838208 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 69296 (mod 524288): B = 638638354 (mod 4831838208), clock 29, endpoint 5689613 + 43046721 z. -/
def route402 : Chain :=
  ⟨⟨638638354, 4831838208⟩, 29, [], 29⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 638638354 4831838208 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 69697 (mod 524288): B = 642333970 (mod 4831838208), clock 29, endpoint 154508492 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨642333970, 4831838208⟩, 29, [], 29⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642333970 4831838208 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 69716 (mod 524288): B = 642509074 (mod 4831838208), clock 29, endpoint 154550612 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨642509074, 4831838208⟩, 29, [], 29⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642509074 4831838208 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 69789 (mod 524288): B = 643181842 (mod 4831838208), clock 29, endpoint 17190272 + 129140163 z. -/
def route405 : Chain :=
  ⟨⟨643181842, 4831838208⟩, 29, [], 29⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643181842 4831838208 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 69911 (mod 524288): B = 644306194 (mod 4831838208), clock 29, endpoint 51660965 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨644306194, 4831838208⟩, 29, [], 29⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644306194 4831838208 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 69933 (mod 524288): B = 644508946 (mod 4831838208), clock 29, endpoint 17225741 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨644508946, 4831838208⟩, 29, [], 29⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 644508946 4831838208 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 70522 (mod 524288): B = 649937170 (mod 4831838208), clock 29, endpoint 17370821 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨649937170, 4831838208⟩, 29, [], 29⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649937170 4831838208 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 70941 (mod 524288): B = 653798674 (mod 4831838208), clock 29, endpoint 5824676 + 43046721 z. -/
def route409 : Chain :=
  ⟨⟨653798674, 4831838208⟩, 29, [], 29⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 653798674 4831838208 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 71055 (mod 524288): B = 654849298 (mod 4831838208), clock 29, endpoint 5834036 + 43046721 z. -/
def route410 : Chain :=
  ⟨⟨654849298, 4831838208⟩, 29, [], 29⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654849298 4831838208 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 71556 (mod 524288): B = 659466514 (mod 4831838208), clock 29, endpoint 158629592 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨659466514, 4831838208⟩, 29, [], 29⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659466514 4831838208 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 72383 (mod 524288): B = 667088146 (mod 4831838208), clock 29, endpoint 53487641 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨667088146, 4831838208⟩, 29, [], 29⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 667088146 4831838208 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 72518 (mod 524288): B = 668332306 (mod 4831838208), clock 29, endpoint 53587397 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨668332306, 4831838208⟩, 29, [], 29⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 668332306 4831838208 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 72594 (mod 524288): B = 669032722 (mod 4831838208), clock 29, endpoint 53643557 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨669032722, 4831838208⟩, 29, [], 29⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669032722 4831838208 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 72597 (mod 524288): B = 669060370 (mod 4831838208), clock 29, endpoint 662294 + 4782969 z. -/
def route415 : Chain :=
  ⟨⟨669060370, 4831838208⟩, 29, [], 29⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669060370 4831838208 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 73298 (mod 524288): B = 675520786 (mod 4831838208), clock 29, endpoint 54163775 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨675520786, 4831838208⟩, 29, [], 29⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675520786 4831838208 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 73336 (mod 524288): B = 675870994 (mod 4831838208), clock 29, endpoint 54191855 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨675870994, 4831838208⟩, 29, [], 29⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 675870994 4831838208 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 73431 (mod 524288): B = 676746514 (mod 4831838208), clock 29, endpoint 54262055 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨676746514, 4831838208⟩, 29, [], 29⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 676746514 4831838208 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 73460 (mod 524288): B = 677013778 (mod 4831838208), clock 29, endpoint 54283484 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨677013778, 4831838208⟩, 29, [], 29⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677013778 4831838208 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 73669 (mod 524288): B = 678939922 (mod 4831838208), clock 29, endpoint 54437924 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨678939922, 4831838208⟩, 29, [], 29⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678939922 4831838208 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 73707 (mod 524288): B = 679290130 (mod 4831838208), clock 29, endpoint 54466004 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨679290130, 4831838208⟩, 29, [], 29⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679290130 4831838208 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 73735 (mod 524288): B = 679548178 (mod 4831838208), clock 29, endpoint 54486695 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨679548178, 4831838208⟩, 29, [], 29⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679548178 4831838208 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 73918 (mod 524288): B = 681234706 (mod 4831838208), clock 29, endpoint 18207308 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨681234706, 4831838208⟩, 29, [], 29⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 681234706 4831838208 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 74079 (mod 524288): B = 682718482 (mod 4831838208), clock 29, endpoint 2027441 + 14348907 z. -/
def route424 : Chain :=
  ⟨⟨682718482, 4831838208⟩, 29, [], 29⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682718482 4831838208 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 74112 (mod 524288): B = 683022610 (mod 4831838208), clock 29, endpoint 164295830 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨683022610, 4831838208⟩, 29, [], 29⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683022610 4831838208 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 74423 (mod 524288): B = 685888786 (mod 4831838208), clock 29, endpoint 18331697 + 129140163 z. -/
def route426 : Chain :=
  ⟨⟨685888786, 4831838208⟩, 29, [], 29⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685888786 4831838208 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 74478 (mod 524288): B = 686395666 (mod 4831838208), clock 29, endpoint 55035731 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨686395666, 4831838208⟩, 29, [], 29⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686395666 4831838208 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 74497 (mod 524288): B = 686570770 (mod 4831838208), clock 29, endpoint 55049771 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨686570770, 4831838208⟩, 29, [], 29⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686570770 4831838208 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 74533 (mod 524288): B = 686902546 (mod 4831838208), clock 29, endpoint 55076375 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨686902546, 4831838208⟩, 29, [], 29⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686902546 4831838208 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 74671 (mod 524288): B = 688174354 (mod 4831838208), clock 29, endpoint 6130928 + 43046721 z. -/
def route430 : Chain :=
  ⟨⟨688174354, 4831838208⟩, 29, [], 29⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688174354 4831838208 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 74753 (mod 524288): B = 688930066 (mod 4831838208), clock 29, endpoint 55238942 + 387420489 z. -/
def route431 : Chain :=
  ⟨⟨688930066, 4831838208⟩, 29, [], 29⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688930066 4831838208 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 74757 (mod 524288): B = 688966930 (mod 4831838208), clock 29, endpoint 18413966 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨688966930, 4831838208⟩, 29, [], 29⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688966930 4831838208 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 74792 (mod 524288): B = 689289490 (mod 4831838208), clock 29, endpoint 55267760 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨689289490, 4831838208⟩, 29, [], 29⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689289490 4831838208 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 74795 (mod 524288): B = 689317138 (mod 4831838208), clock 29, endpoint 18423326 + 129140163 z. -/
def route434 : Chain :=
  ⟨⟨689317138, 4831838208⟩, 29, [], 29⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 689317138 4831838208 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 74909 (mod 524288): B = 690367762 (mod 4831838208), clock 29, endpoint 18451406 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨690367762, 4831838208⟩, 29, [], 29⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690367762 4831838208 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 75023 (mod 524288): B = 691418386 (mod 4831838208), clock 29, endpoint 18479486 + 129140163 z. -/
def route436 : Chain :=
  ⟨⟨691418386, 4831838208⟩, 29, [], 29⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691418386 4831838208 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 75038 (mod 524288): B = 691556626 (mod 4831838208), clock 29, endpoint 55449542 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨691556626, 4831838208⟩, 29, [], 29⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 691556626 4831838208 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 75515 (mod 524288): B = 695952658 (mod 4831838208), clock 29, endpoint 55802018 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨695952658, 4831838208⟩, 29, [], 29⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695952658 4831838208 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 75520 (mod 524288): B = 695998738 (mod 4831838208), clock 29, endpoint 167417138 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨695998738, 4831838208⟩, 29, [], 29⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695998738 4831838208 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 75577 (mod 524288): B = 696524050 (mod 4831838208), clock 29, endpoint 167543498 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨696524050, 4831838208⟩, 29, [], 29⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696524050 4831838208 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 75705 (mod 524288): B = 697703698 (mod 4831838208), clock 29, endpoint 55942418 + 387420489 z. -/
def route441 : Chain :=
  ⟨⟨697703698, 4831838208⟩, 29, [], 29⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697703698 4831838208 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 75791 (mod 524288): B = 698496274 (mod 4831838208), clock 29, endpoint 18668657 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨698496274, 4831838208⟩, 29, [], 29⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 698496274 4831838208 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 75870 (mod 524288): B = 699224338 (mod 4831838208), clock 29, endpoint 18688115 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨699224338, 4831838208⟩, 29, [], 29⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699224338 4831838208 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 76041 (mod 524288): B = 700800274 (mod 4831838208), clock 29, endpoint 18730235 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨700800274, 4831838208⟩, 29, [], 29⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700800274 4831838208 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 76479 (mod 524288): B = 704836882 (mod 4831838208), clock 29, endpoint 6279374 + 43046721 z. -/
def route445 : Chain :=
  ⟨⟨704836882, 4831838208⟩, 29, [], 29⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 704836882 4831838208 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 76523 (mod 524288): B = 705242386 (mod 4831838208), clock 29, endpoint 56546876 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨705242386, 4831838208⟩, 29, [], 29⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705242386 4831838208 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 76532 (mod 524288): B = 705325330 (mod 4831838208), clock 29, endpoint 169660577 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨705325330, 4831838208⟩, 29, [], 29⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705325330 4831838208 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 76945 (mod 524288): B = 709131538 (mod 4831838208), clock 29, endpoint 18952904 + 129140163 z. -/
def route448 : Chain :=
  ⟨⟨709131538, 4831838208⟩, 29, [], 29⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709131538 4831838208 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 77037 (mod 524288): B = 709979410 (mod 4831838208), clock 29, endpoint 18975566 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨709979410, 4831838208⟩, 29, [], 29⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709979410 4831838208 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 77370 (mod 524288): B = 713048338 (mod 4831838208), clock 29, endpoint 57172763 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨713048338, 4831838208⟩, 29, [], 29⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713048338 4831838208 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 77570 (mod 524288): B = 714891538 (mod 4831838208), clock 29, endpoint 57320552 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨714891538, 4831838208⟩, 29, [], 29⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714891538 4831838208 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 77626 (mod 524288): B = 715407634 (mod 4831838208), clock 29, endpoint 172085798 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨715407634, 4831838208⟩, 29, [], 29⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715407634 4831838208 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 77632 (mod 524288): B = 715462930 (mod 4831838208), clock 29, endpoint 172099100 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨715462930, 4831838208⟩, 29, [], 29⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715462930 4831838208 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 77803 (mod 524288): B = 717038866 (mod 4831838208), clock 29, endpoint 172478180 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨717038866, 4831838208⟩, 29, [], 29⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 717038866 4831838208 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 78445 (mod 524288): B = 722955538 (mod 4831838208), clock 29, endpoint 57967130 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨722955538, 4831838208⟩, 29, [], 29⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 722955538 4831838208 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 78569 (mod 524288): B = 724098322 (mod 4831838208), clock 29, endpoint 58058759 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨724098322, 4831838208⟩, 29, [], 29⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724098322 4831838208 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 78582 (mod 524288): B = 724218130 (mod 4831838208), clock 29, endpoint 19356122 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨724218130, 4831838208⟩, 29, [], 29⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724218130 4831838208 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 78629 (mod 524288): B = 724651282 (mod 4831838208), clock 29, endpoint 6455900 + 43046721 z. -/
def route458 : Chain :=
  ⟨⟨724651282, 4831838208⟩, 29, [], 29⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724651282 4831838208 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 78783 (mod 524288): B = 726070546 (mod 4831838208), clock 29, endpoint 174650681 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨726070546, 4831838208⟩, 29, [], 29⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 726070546 4831838208 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 79221 (mod 524288): B = 730107154 (mod 4831838208), clock 29, endpoint 175621655 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨730107154, 4831838208⟩, 29, [], 29⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730107154 4831838208 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 79625 (mod 524288): B = 733830418 (mod 4831838208), clock 29, endpoint 58839086 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨733830418, 4831838208⟩, 29, [], 29⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733830418 4831838208 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 79682 (mod 524288): B = 734355730 (mod 4831838208), clock 29, endpoint 58881206 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨734355730, 4831838208⟩, 29, [], 29⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734355730 4831838208 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 79957 (mod 524288): B = 736890130 (mod 4831838208), clock 29, endpoint 59084417 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨736890130, 4831838208⟩, 29, [], 29⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736890130 4831838208 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 80201 (mod 524288): B = 739138834 (mod 4831838208), clock 29, endpoint 177794156 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨739138834, 4831838208⟩, 29, [], 29⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739138834 4831838208 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 80481 (mod 524288): B = 741719314 (mod 4831838208), clock 29, endpoint 59471624 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨741719314, 4831838208⟩, 29, [], 29⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741719314 4831838208 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 80507 (mod 524288): B = 741958930 (mod 4831838208), clock 29, endpoint 59490836 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨741958930, 4831838208⟩, 29, [], 29⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 741958930 4831838208 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 80930 (mod 524288): B = 745857298 (mod 4831838208), clock 29, endpoint 19934471 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨745857298, 4831838208⟩, 29, [], 29⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 745857298 4831838208 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 81362 (mod 524288): B = 749838610 (mod 4831838208), clock 29, endpoint 1623311138 + 10460353203 z. -/
def route468 : Chain :=
  ⟨⟨749838610, 4831838208⟩, 29, [], 29⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749838610 4831838208 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 81545 (mod 524288): B = 751525138 (mod 4831838208), clock 29, endpoint 60257864 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨751525138, 4831838208⟩, 29, [], 29⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 751525138 4831838208 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 82149 (mod 524288): B = 757091602 (mod 4831838208), clock 29, endpoint 20234729 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨757091602, 4831838208⟩, 29, [], 29⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 757091602 4831838208 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 82346 (mod 524288): B = 758907154 (mod 4831838208), clock 29, endpoint 60849758 + 387420489 z. -/
def route471 : Chain :=
  ⟨⟨758907154, 4831838208⟩, 29, [], 29⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 758907154 4831838208 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 82602 (mod 524288): B = 761266450 (mod 4831838208), clock 29, endpoint 183116783 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨761266450, 4831838208⟩, 29, [], 29⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761266450 4831838208 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 82665 (mod 524288): B = 761847058 (mod 4831838208), clock 29, endpoint 183256445 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨761847058, 4831838208⟩, 29, [], 29⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761847058 4831838208 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 82974 (mod 524288): B = 764694802 (mod 4831838208), clock 29, endpoint 20437940 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨764694802, 4831838208⟩, 29, [], 29⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764694802 4831838208 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 83119 (mod 524288): B = 766031122 (mod 4831838208), clock 29, endpoint 2274851 + 14348907 z. -/
def route475 : Chain :=
  ⟨⟨766031122, 4831838208⟩, 29, [], 29⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 766031122 4831838208 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 83383 (mod 524288): B = 768464146 (mod 4831838208), clock 29, endpoint 61616045 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨768464146, 4831838208⟩, 29, [], 29⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768464146 4831838208 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 83536 (mod 524288): B = 769874194 (mod 4831838208), clock 29, endpoint 20576369 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨769874194, 4831838208⟩, 29, [], 29⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 769874194 4831838208 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 84382 (mod 524288): B = 777670930 (mod 4831838208), clock 29, endpoint 62354252 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨777670930, 4831838208⟩, 29, [], 29⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 777670930 4831838208 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 84395 (mod 524288): B = 777790738 (mod 4831838208), clock 29, endpoint 6929318 + 43046721 z. -/
def route479 : Chain :=
  ⟨⟨777790738, 4831838208⟩, 29, [], 29⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 777790738 4831838208 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 84647 (mod 524288): B = 780113170 (mod 4831838208), clock 29, endpoint 6950009 + 43046721 z. -/
def route480 : Chain :=
  ⟨⟨780113170, 4831838208⟩, 29, [], 29⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780113170 4831838208 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 84690 (mod 524288): B = 780509458 (mod 4831838208), clock 29, endpoint 20860616 + 129140163 z. -/
def route481 : Chain :=
  ⟨⟨780509458, 4831838208⟩, 29, [], 29⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780509458 4831838208 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 84857 (mod 524288): B = 782048530 (mod 4831838208), clock 29, endpoint 188115752 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨782048530, 4831838208⟩, 29, [], 29⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 782048530 4831838208 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 85082 (mod 524288): B = 784122130 (mod 4831838208), clock 29, endpoint 188614541 + 1162261467 z. -/
def route483 : Chain :=
  ⟨⟨784122130, 4831838208⟩, 29, [], 29⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784122130 4831838208 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 85486 (mod 524288): B = 787845394 (mod 4831838208), clock 29, endpoint 63170048 + 387420489 z. -/
def route484 : Chain :=
  ⟨⟨787845394, 4831838208⟩, 29, [], 29⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787845394 4831838208 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 85641 (mod 524288): B = 789273874 (mod 4831838208), clock 29, endpoint 7031621 + 43046721 z. -/
def route485 : Chain :=
  ⟨⟨789273874, 4831838208⟩, 29, [], 29⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789273874 4831838208 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 85685 (mod 524288): B = 789679378 (mod 4831838208), clock 29, endpoint 63317099 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨789679378, 4831838208⟩, 29, [], 29⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789679378 4831838208 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 85733 (mod 524288): B = 790121746 (mod 4831838208), clock 29, endpoint 63352568 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨790121746, 4831838208⟩, 29, [], 29⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790121746 4831838208 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 85765 (mod 524288): B = 790416658 (mod 4831838208), clock 29, endpoint 21125405 + 129140163 z. -/
def route488 : Chain :=
  ⟨⟨790416658, 4831838208⟩, 29, [], 29⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790416658 4831838208 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 86050 (mod 524288): B = 793043218 (mod 4831838208), clock 29, endpoint 21195605 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨793043218, 4831838208⟩, 29, [], 29⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 793043218 4831838208 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 86418 (mod 524288): B = 796434706 (mod 4831838208), clock 29, endpoint 63858746 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨796434706, 4831838208⟩, 29, [], 29⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796434706 4831838208 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 86431 (mod 524288): B = 796554514 (mod 4831838208), clock 29, endpoint 7096484 + 43046721 z. -/
def route491 : Chain :=
  ⟨⟨796554514, 4831838208⟩, 29, [], 29⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796554514 4831838208 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 86466 (mod 524288): B = 796877074 (mod 4831838208), clock 29, endpoint 63894215 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨796877074, 4831838208⟩, 29, [], 29⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796877074 4831838208 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 86570 (mod 524288): B = 797835538 (mod 4831838208), clock 29, endpoint 63971066 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨797835538, 4831838208⟩, 29, [], 29⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797835538 4831838208 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 86669 (mod 524288): B = 798747922 (mod 4831838208), clock 29, endpoint 21348074 + 129140163 z. -/
def route494 : Chain :=
  ⟨⟨798747922, 4831838208⟩, 29, [], 29⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798747922 4831838208 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 86723 (mod 524288): B = 799245586 (mod 4831838208), clock 29, endpoint 64084124 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨799245586, 4831838208⟩, 29, [], 29⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 799245586 4831838208 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 87493 (mod 524288): B = 806341906 (mod 4831838208), clock 29, endpoint 64653113 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨806341906, 4831838208⟩, 29, [], 29⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806341906 4831838208 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 87649 (mod 524288): B = 807779602 (mod 4831838208), clock 29, endpoint 21589463 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨807779602, 4831838208⟩, 29, [], 29⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807779602 4831838208 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 87653 (mod 524288): B = 807816466 (mod 4831838208), clock 29, endpoint 64771346 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨807816466, 4831838208⟩, 29, [], 29⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 807816466 4831838208 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 87677 (mod 524288): B = 808037650 (mod 4831838208), clock 29, endpoint 7198787 + 43046721 z. -/
def route499 : Chain :=
  ⟨⟨808037650, 4831838208⟩, 29, [], 29⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808037650 4831838208 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 87803 (mod 524288): B = 809198866 (mod 4831838208), clock 29, endpoint 194646557 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨809198866, 4831838208⟩, 29, [], 29⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809198866 4831838208 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 87865 (mod 524288): B = 809770258 (mod 4831838208), clock 29, endpoint 584352002 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨809770258, 4831838208⟩, 29, [], 29⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809770258 4831838208 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 88226 (mod 524288): B = 813097234 (mod 4831838208), clock 29, endpoint 65194760 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨813097234, 4831838208⟩, 29, [], 29⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813097234 4831838208 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 88264 (mod 524288): B = 813447442 (mod 4831838208), clock 29, endpoint 65222840 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨813447442, 4831838208⟩, 29, [], 29⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813447442 4831838208 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 88321 (mod 524288): B = 813972754 (mod 4831838208), clock 29, endpoint 65264960 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨813972754, 4831838208⟩, 29, [], 29⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 813972754 4831838208 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 88388 (mod 524288): B = 814590226 (mod 4831838208), clock 29, endpoint 65314469 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨814590226, 4831838208⟩, 29, [], 29⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 814590226 4831838208 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 88464 (mod 524288): B = 815290642 (mod 4831838208), clock 29, endpoint 65370629 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨815290642, 4831838208⟩, 29, [], 29⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 815290642 4831838208 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 88618 (mod 524288): B = 816709906 (mod 4831838208), clock 29, endpoint 21828143 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨816709906, 4831838208⟩, 29, [], 29⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816709906 4831838208 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 88648 (mod 524288): B = 816986386 (mod 4831838208), clock 29, endpoint 21835532 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨816986386, 4831838208⟩, 29, [], 29⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 816986386 4831838208 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 88707 (mod 524288): B = 817530130 (mod 4831838208), clock 29, endpoint 196650578 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨817530130, 4831838208⟩, 29, [], 29⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 817530130 4831838208 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 88773 (mod 524288): B = 818138386 (mod 4831838208), clock 29, endpoint 196796891 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨818138386, 4831838208⟩, 29, [], 29⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818138386 4831838208 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 88891 (mod 524288): B = 819225874 (mod 4831838208), clock 29, endpoint 65686160 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨819225874, 4831838208⟩, 29, [], 29⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 819225874 4831838208 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 89058 (mod 524288): B = 820764946 (mod 4831838208), clock 29, endpoint 197428691 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨820764946, 4831838208⟩, 29, [], 29⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 820764946 4831838208 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 89368 (mod 524288): B = 823621906 (mod 4831838208), clock 29, endpoint 66038636 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨823621906, 4831838208⟩, 29, [], 29⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823621906 4831838208 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 89485 (mod 524288): B = 824700178 (mod 4831838208), clock 29, endpoint 7347233 + 43046721 z. -/
def route514 : Chain :=
  ⟨⟨824700178, 4831838208⟩, 29, [], 29⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 824700178 4831838208 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 89579 (mod 524288): B = 825566482 (mod 4831838208), clock 29, endpoint 22064852 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨825566482, 4831838208⟩, 29, [], 29⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825566482 4831838208 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 89667 (mod 524288): B = 826377490 (mod 4831838208), clock 29, endpoint 198778742 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨826377490, 4831838208⟩, 29, [], 29⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826377490 4831838208 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 90756 (mod 524288): B = 836413714 (mod 4831838208), clock 29, endpoint 201192878 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨836413714, 4831838208⟩, 29, [], 29⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836413714 4831838208 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 90817 (mod 524288): B = 836975890 (mod 4831838208), clock 29, endpoint 22369790 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨836975890, 4831838208⟩, 29, [], 29⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836975890 4831838208 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 91242 (mod 524288): B = 840892690 (mod 4831838208), clock 29, endpoint 67423421 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨840892690, 4831838208⟩, 29, [], 29⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840892690 4831838208 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 91280 (mod 524288): B = 841242898 (mod 4831838208), clock 29, endpoint 67451501 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨841242898, 4831838208⟩, 29, [], 29⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841242898 4831838208 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 91404 (mod 524288): B = 842385682 (mod 4831838208), clock 29, endpoint 67543130 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨842385682, 4831838208⟩, 29, [], 29⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842385682 4831838208 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 91451 (mod 524288): B = 842818834 (mod 4831838208), clock 29, endpoint 67577861 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨842818834, 4831838208⟩, 29, [], 29⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842818834 4831838208 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 91460 (mod 524288): B = 842901778 (mod 4831838208), clock 29, endpoint 202753532 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨842901778, 4831838208⟩, 29, [], 29⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842901778 4831838208 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 91623 (mod 524288): B = 844403986 (mod 4831838208), clock 29, endpoint 22568321 + 129140163 z. -/
def route524 : Chain :=
  ⟨⟨844403986, 4831838208⟩, 29, [], 29⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844403986 4831838208 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 91637 (mod 524288): B = 844533010 (mod 4831838208), clock 29, endpoint 203145914 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨844533010, 4831838208⟩, 29, [], 29⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 844533010 4831838208 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 91749 (mod 524288): B = 845565202 (mod 4831838208), clock 29, endpoint 7533119 + 43046721 z. -/
def route526 : Chain :=
  ⟨⟨845565202, 4831838208⟩, 29, [], 29⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 845565202 4831838208 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 91873 (mod 524288): B = 846707986 (mod 4831838208), clock 29, endpoint 22629899 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨846707986, 4831838208⟩, 29, [], 29⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846707986 4831838208 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 92422 (mod 524288): B = 851767570 (mod 4831838208), clock 29, endpoint 68295377 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨851767570, 4831838208⟩, 29, [], 29⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851767570 4831838208 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 92441 (mod 524288): B = 851942674 (mod 4831838208), clock 29, endpoint 68309417 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨851942674, 4831838208⟩, 29, [], 29⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 851942674 4831838208 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 92560 (mod 524288): B = 853039378 (mod 4831838208), clock 29, endpoint 205192055 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨853039378, 4831838208⟩, 29, [], 29⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853039378 4831838208 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 92606 (mod 524288): B = 853463314 (mod 4831838208), clock 29, endpoint 22810448 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨853463314, 4831838208⟩, 29, [], 29⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853463314 4831838208 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 92663 (mod 524288): B = 853988626 (mod 4831838208), clock 29, endpoint 22824488 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨853988626, 4831838208⟩, 29, [], 29⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 853988626 4831838208 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 92777 (mod 524288): B = 855039250 (mod 4831838208), clock 29, endpoint 22852568 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨855039250, 4831838208⟩, 29, [], 29⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855039250 4831838208 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 92853 (mod 524288): B = 855739666 (mod 4831838208), clock 29, endpoint 22871288 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨855739666, 4831838208⟩, 29, [], 29⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855739666 4831838208 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 93199 (mod 524288): B = 858928402 (mod 4831838208), clock 29, endpoint 68869541 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨858928402, 4831838208⟩, 29, [], 29⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858928402 4831838208 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 93202 (mod 524288): B = 858956050 (mod 4831838208), clock 29, endpoint 68871755 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨858956050, 4831838208⟩, 29, [], 29⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 858956050 4831838208 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 93301 (mod 524288): B = 859868434 (mod 4831838208), clock 29, endpoint 620504192 + 3486784401 z. -/
def route537 : Chain :=
  ⟨⟨859868434, 4831838208⟩, 29, [], 29⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859868434 4831838208 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 93326 (mod 524288): B = 860098834 (mod 4831838208), clock 29, endpoint 68963384 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨860098834, 4831838208⟩, 29, [], 29⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860098834 4831838208 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 93364 (mod 524288): B = 860449042 (mod 4831838208), clock 29, endpoint 68991464 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨860449042, 4831838208⟩, 29, [], 29⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860449042 4831838208 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 93440 (mod 524288): B = 861149458 (mod 4831838208), clock 29, endpoint 69047624 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨861149458, 4831838208⟩, 29, [], 29⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861149458 4831838208 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 93525 (mod 524288): B = 861932818 (mod 4831838208), clock 29, endpoint 69110435 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨861932818, 4831838208⟩, 29, [], 29⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861932818 4831838208 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 93753 (mod 524288): B = 864034066 (mod 4831838208), clock 29, endpoint 69278915 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨864034066, 4831838208⟩, 29, [], 29⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864034066 4831838208 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 94277 (mod 524288): B = 868863250 (mod 4831838208), clock 29, endpoint 69666122 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨868863250, 4831838208⟩, 29, [], 29⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 868863250 4831838208 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 94391 (mod 524288): B = 869913874 (mod 4831838208), clock 29, endpoint 69750362 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨869913874, 4831838208⟩, 29, [], 29⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869913874 4831838208 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 94441 (mod 524288): B = 870374674 (mod 4831838208), clock 29, endpoint 23262437 + 129140163 z. -/
def route545 : Chain :=
  ⟨⟨870374674, 4831838208⟩, 29, [], 29⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870374674 4831838208 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 94476 (mod 524288): B = 870697234 (mod 4831838208), clock 29, endpoint 209439515 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨870697234, 4831838208⟩, 29, [], 29⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870697234 4831838208 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 94505 (mod 524288): B = 870964498 (mod 4831838208), clock 29, endpoint 69834602 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨870964498, 4831838208⟩, 29, [], 29⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870964498 4831838208 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 94824 (mod 524288): B = 873904402 (mod 4831838208), clock 29, endpoint 210210977 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨873904402, 4831838208⟩, 29, [], 29⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873904402 4831838208 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 95145 (mod 524288): B = 876862738 (mod 4831838208), clock 29, endpoint 210922580 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨876862738, 4831838208⟩, 29, [], 29⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 876862738 4831838208 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 95422 (mod 524288): B = 879415570 (mod 4831838208), clock 29, endpoint 7834691 + 43046721 z. -/
def route550 : Chain :=
  ⟨⟨879415570, 4831838208⟩, 29, [], 29⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879415570 4831838208 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 95424 (mod 524288): B = 879434002 (mod 4831838208), clock 29, endpoint 211541078 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨879434002, 4831838208⟩, 29, [], 29⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879434002 4831838208 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 95705 (mod 524288): B = 882023698 (mod 4831838208), clock 29, endpoint 636492026 + 3486784401 z. -/
def route552 : Chain :=
  ⟨⟨882023698, 4831838208⟩, 29, [], 29⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882023698 4831838208 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 95732 (mod 524288): B = 882272530 (mod 4831838208), clock 29, endpoint 212223863 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨882272530, 4831838208⟩, 29, [], 29⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 882272530 4831838208 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 95903 (mod 524288): B = 883848466 (mod 4831838208), clock 29, endpoint 70867649 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨883848466, 4831838208⟩, 29, [], 29⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883848466 4831838208 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 96256 (mod 524288): B = 887101714 (mod 4831838208), clock 29, endpoint 71128496 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨887101714, 4831838208⟩, 29, [], 29⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887101714 4831838208 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 96363 (mod 524288): B = 888087826 (mod 4831838208), clock 29, endpoint 23735855 + 129140163 z. -/
def route556 : Chain :=
  ⟨⟨888087826, 4831838208⟩, 29, [], 29⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888087826 4831838208 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 96385 (mod 524288): B = 888290578 (mod 4831838208), clock 29, endpoint 213671459 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨888290578, 4831838208⟩, 29, [], 29⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888290578 4831838208 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 96436 (mod 524288): B = 888760594 (mod 4831838208), clock 29, endpoint 213784517 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨888760594, 4831838208⟩, 29, [], 29⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888760594 4831838208 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 96512 (mod 524288): B = 889461010 (mod 4831838208), clock 29, endpoint 213952997 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨889461010, 4831838208⟩, 29, [], 29⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889461010 4831838208 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 96754 (mod 524288): B = 891691282 (mod 4831838208), clock 29, endpoint 23832164 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨891691282, 4831838208⟩, 29, [], 29⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891691282 4831838208 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 96913 (mod 524288): B = 893156626 (mod 4831838208), clock 29, endpoint 644525849 + 3486784401 z. -/
def route561 : Chain :=
  ⟨⟨893156626, 4831838208⟩, 29, [], 29⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893156626 4831838208 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 96933 (mod 524288): B = 893340946 (mod 4831838208), clock 29, endpoint 23876255 + 129140163 z. -/
def route562 : Chain :=
  ⟨⟨893340946, 4831838208⟩, 29, [], 29⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893340946 4831838208 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 97089 (mod 524288): B = 894778642 (mod 4831838208), clock 29, endpoint 215232113 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨894778642, 4831838208⟩, 29, [], 29⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894778642 4831838208 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 97217 (mod 524288): B = 895958290 (mod 4831838208), clock 29, endpoint 71838623 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨895958290, 4831838208⟩, 29, [], 29⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895958290 4831838208 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 97274 (mod 524288): B = 896483602 (mod 4831838208), clock 29, endpoint 71880743 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨896483602, 4831838208⟩, 29, [], 29⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896483602 4831838208 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 97295 (mod 524288): B = 896677138 (mod 4831838208), clock 29, endpoint 7988474 + 43046721 z. -/
def route566 : Chain :=
  ⟨⟨896677138, 4831838208⟩, 29, [], 29⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896677138 4831838208 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 97426 (mod 524288): B = 897884434 (mod 4831838208), clock 29, endpoint 71993063 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨897884434, 4831838208⟩, 29, [], 29⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 897884434 4831838208 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 97593 (mod 524288): B = 899423506 (mod 4831838208), clock 29, endpoint 216349400 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨899423506, 4831838208⟩, 29, [], 29⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899423506 4831838208 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 97639 (mod 524288): B = 899847442 (mod 4831838208), clock 29, endpoint 24050153 + 129140163 z. -/
def route569 : Chain :=
  ⟨⟨899847442, 4831838208⟩, 29, [], 29⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 899847442 4831838208 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 97666 (mod 524288): B = 900096274 (mod 4831838208), clock 29, endpoint 24056804 + 129140163 z. -/
def route570 : Chain :=
  ⟨⟨900096274, 4831838208⟩, 29, [], 29⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 900096274 4831838208 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 98281 (mod 524288): B = 905764114 (mod 4831838208), clock 29, endpoint 72624863 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨905764114, 4831838208⟩, 29, [], 29⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905764114 4831838208 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 98342 (mod 524288): B = 906326290 (mod 4831838208), clock 29, endpoint 24223313 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨906326290, 4831838208⟩, 29, [], 29⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906326290 4831838208 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 98349 (mod 524288): B = 906390802 (mod 4831838208), clock 29, endpoint 72675110 + 387420489 z. -/
def route573 : Chain :=
  ⟨⟨906390802, 4831838208⟩, 29, [], 29⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906390802 4831838208 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 98421 (mod 524288): B = 907054354 (mod 4831838208), clock 29, endpoint 218184941 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨907054354, 4831838208⟩, 29, [], 29⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907054354 4831838208 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 98619 (mod 524288): B = 908879122 (mod 4831838208), clock 29, endpoint 24291542 + 129140163 z. -/
def route575 : Chain :=
  ⟨⟨908879122, 4831838208⟩, 29, [], 29⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 908879122 4831838208 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 98714 (mod 524288): B = 909754642 (mod 4831838208), clock 29, endpoint 24314942 + 129140163 z. -/
def route576 : Chain :=
  ⟨⟨909754642, 4831838208⟩, 29, [], 29⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909754642 4831838208 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 99152 (mod 524288): B = 913791250 (mod 4831838208), clock 29, endpoint 8140943 + 43046721 z. -/
def route577 : Chain :=
  ⟨⟨913791250, 4831838208⟩, 29, [], 29⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913791250 4831838208 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 99675 (mod 524288): B = 918611218 (mod 4831838208), clock 29, endpoint 24551651 + 129140163 z. -/
def route578 : Chain :=
  ⟨⟨918611218, 4831838208⟩, 29, [], 29⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918611218 4831838208 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 99729 (mod 524288): B = 919108882 (mod 4831838208), clock 29, endpoint 73694855 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨919108882, 4831838208⟩, 29, [], 29⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919108882 4831838208 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 100007 (mod 524288): B = 921670930 (mod 4831838208), clock 29, endpoint 8211143 + 43046721 z. -/
def route580 : Chain :=
  ⟨⟨921670930, 4831838208⟩, 29, [], 29⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921670930 4831838208 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 100287 (mod 524288): B = 924251410 (mod 4831838208), clock 29, endpoint 74107187 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨924251410, 4831838208⟩, 29, [], 29⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924251410 4831838208 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 100309 (mod 524288): B = 924454162 (mod 4831838208), clock 29, endpoint 667110998 + 3486784401 z. -/
def route582 : Chain :=
  ⟨⟨924454162, 4831838208⟩, 29, [], 29⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924454162 4831838208 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 101082 (mod 524288): B = 931578130 (mod 4831838208), clock 29, endpoint 224083946 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨931578130, 4831838208⟩, 29, [], 29⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931578130 4831838208 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 101111 (mod 524288): B = 931845394 (mod 4831838208), clock 29, endpoint 24905360 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨931845394, 4831838208⟩, 29, [], 29⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931845394 4831838208 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 101208 (mod 524288): B = 932739346 (mod 4831838208), clock 29, endpoint 224363267 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨932739346, 4831838208⟩, 29, [], 29⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932739346 4831838208 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 101337 (mod 524288): B = 933928210 (mod 4831838208), clock 29, endpoint 74883080 + 387420489 z. -/
def route586 : Chain :=
  ⟨⟨933928210, 4831838208⟩, 29, [], 29⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 933928210 4831838208 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 101418 (mod 524288): B = 934674706 (mod 4831838208), clock 29, endpoint 224828804 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨934674706, 4831838208⟩, 29, [], 29⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934674706 4831838208 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 101498 (mod 524288): B = 935411986 (mod 4831838208), clock 29, endpoint 75002051 + 387420489 z. -/
def route588 : Chain :=
  ⟨⟨935411986, 4831838208⟩, 29, [], 29⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 935411986 4831838208 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 101559 (mod 524288): B = 935974162 (mod 4831838208), clock 29, endpoint 25015709 + 129140163 z. -/
def route589 : Chain :=
  ⟨⟨935974162, 4831838208⟩, 29, [], 29⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 935974162 4831838208 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 101673 (mod 524288): B = 937024786 (mod 4831838208), clock 29, endpoint 25043789 + 129140163 z. -/
def route590 : Chain :=
  ⟨⟨937024786, 4831838208⟩, 29, [], 29⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 937024786 4831838208 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 101970 (mod 524288): B = 939761938 (mod 4831838208), clock 29, endpoint 226052498 + 1162261467 z. -/
def route591 : Chain :=
  ⟨⟨939761938, 4831838208⟩, 29, [], 29⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939761938 4831838208 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 102322 (mod 524288): B = 943005970 (mod 4831838208), clock 29, endpoint 226832825 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨943005970, 4831838208⟩, 29, [], 29⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943005970 4831838208 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 102377 (mod 524288): B = 943512850 (mod 4831838208), clock 29, endpoint 8405732 + 43046721 z. -/
def route593 : Chain :=
  ⟨⟨943512850, 4831838208⟩, 29, [], 29⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943512850 4831838208 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 102393 (mod 524288): B = 943660306 (mod 4831838208), clock 29, endpoint 75663407 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨943660306, 4831838208⟩, 29, [], 29⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 943660306 4831838208 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 103316 (mod 524288): B = 952166674 (mod 4831838208), clock 29, endpoint 76345454 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨952166674, 4831838208⟩, 29, [], 29⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952166674 4831838208 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 103392 (mod 524288): B = 952867090 (mod 4831838208), clock 29, endpoint 76401614 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨952867090, 4831838208⟩, 29, [], 29⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952867090 4831838208 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 103546 (mod 524288): B = 954286354 (mod 4831838208), clock 29, endpoint 25505138 + 129140163 z. -/
def route597 : Chain :=
  ⟨⟨954286354, 4831838208⟩, 29, [], 29⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954286354 4831838208 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 103811 (mod 524288): B = 956728594 (mod 4831838208), clock 29, endpoint 690401090 + 3486784401 z. -/
def route598 : Chain :=
  ⟨⟨956728594, 4831838208⟩, 29, [], 29⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956728594 4831838208 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 103925 (mod 524288): B = 957779218 (mod 4831838208), clock 29, endpoint 691159250 + 3486784401 z. -/
def route599 : Chain :=
  ⟨⟨957779218, 4831838208⟩, 29, [], 29⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 957779218 4831838208 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 104286 (mod 524288): B = 961106194 (mod 4831838208), clock 29, endpoint 77062232 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨961106194, 4831838208⟩, 29, [], 29⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961106194 4831838208 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 104336 (mod 524288): B = 961566994 (mod 4831838208), clock 29, endpoint 25699727 + 129140163 z. -/
def route601 : Chain :=
  ⟨⟨961566994, 4831838208⟩, 29, [], 29⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961566994 4831838208 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 104514 (mod 524288): B = 963207442 (mod 4831838208), clock 29, endpoint 77230712 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨963207442, 4831838208⟩, 29, [], 29⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963207442 4831838208 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 104527 (mod 524288): B = 963327250 (mod 4831838208), clock 29, endpoint 8582258 + 43046721 z. -/
def route603 : Chain :=
  ⟨⟨963327250, 4831838208⟩, 29, [], 29⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 963327250 4831838208 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 104609 (mod 524288): B = 964082962 (mod 4831838208), clock 29, endpoint 77300912 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨964082962, 4831838208⟩, 29, [], 29⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964082962 4831838208 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 104710 (mod 524288): B = 965013778 (mod 4831838208), clock 29, endpoint 232126634 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨965013778, 4831838208⟩, 29, [], 29⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 965013778 4831838208 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 104869 (mod 524288): B = 966479122 (mod 4831838208), clock 29, endpoint 8610338 + 43046721 z. -/
def route606 : Chain :=
  ⟨⟨966479122, 4831838208⟩, 29, [], 29⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 966479122 4831838208 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 105085 (mod 524288): B = 968469778 (mod 4831838208), clock 29, endpoint 25884218 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨968469778, 4831838208⟩, 29, [], 29⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968469778 4831838208 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 105525 (mod 524288): B = 972524818 (mod 4831838208), clock 29, endpoint 25992596 + 129140163 z. -/
def route608 : Chain :=
  ⟨⟨972524818, 4831838208⟩, 29, [], 29⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972524818 4831838208 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 105614 (mod 524288): B = 973345042 (mod 4831838208), clock 29, endpoint 234130655 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨973345042, 4831838208⟩, 29, [], 29⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973345042 4831838208 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 105621 (mod 524288): B = 973409554 (mod 4831838208), clock 29, endpoint 2890694 + 14348907 z. -/
def route610 : Chain :=
  ⟨⟨973409554, 4831838208⟩, 29, [], 29⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973409554 4831838208 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 105897 (mod 524288): B = 975953170 (mod 4831838208), clock 29, endpoint 26084225 + 129140163 z. -/
def route611 : Chain :=
  ⟨⟨975953170, 4831838208⟩, 29, [], 29⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 975953170 4831838208 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 105965 (mod 524288): B = 976579858 (mod 4831838208), clock 29, endpoint 234908768 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨976579858, 4831838208⟩, 29, [], 29⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976579858 4831838208 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 106208 (mod 524288): B = 978819346 (mod 4831838208), clock 29, endpoint 78482486 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨978819346, 4831838208⟩, 29, [], 29⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978819346 4831838208 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 106318 (mod 524288): B = 979833106 (mod 4831838208), clock 29, endpoint 235691309 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨979833106, 4831838208⟩, 29, [], 29⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979833106 4831838208 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 106335 (mod 524288): B = 979989778 (mod 4831838208), clock 29, endpoint 8730704 + 43046721 z. -/
def route615 : Chain :=
  ⟨⟨979989778, 4831838208⟩, 29, [], 29⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979989778 4831838208 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 106388 (mod 524288): B = 980478226 (mod 4831838208), clock 29, endpoint 235846487 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨980478226, 4831838208⟩, 29, [], 29⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 980478226 4831838208 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 106565 (mod 524288): B = 982109458 (mod 4831838208), clock 29, endpoint 236238869 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨982109458, 4831838208⟩, 29, [], 29⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982109458 4831838208 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 106627 (mod 524288): B = 982680850 (mod 4831838208), clock 29, endpoint 78792104 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨982680850, 4831838208⟩, 29, [], 29⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982680850 4831838208 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 106687 (mod 524288): B = 983233810 (mod 4831838208), clock 29, endpoint 26278814 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨983233810, 4831838208⟩, 29, [], 29⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983233810 4831838208 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 106706 (mod 524288): B = 983408914 (mod 4831838208), clock 29, endpoint 26283494 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨983408914, 4831838208⟩, 29, [], 29⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983408914 4831838208 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 107283 (mod 524288): B = 988726546 (mod 4831838208), clock 29, endpoint 79276853 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨988726546, 4831838208⟩, 29, [], 29⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988726546 4831838208 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 107426 (mod 524288): B = 990044434 (mod 4831838208), clock 29, endpoint 79382522 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨990044434, 4831838208⟩, 29, [], 29⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990044434 4831838208 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 107488 (mod 524288): B = 990615826 (mod 4831838208), clock 29, endpoint 238285010 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨990615826, 4831838208⟩, 29, [], 29⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990615826 4831838208 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 107581 (mod 524288): B = 991472914 (mod 4831838208), clock 29, endpoint 8833007 + 43046721 z. -/
def route624 : Chain :=
  ⟨⟨991472914, 4831838208⟩, 29, [], 29⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991472914 4831838208 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 107797 (mod 524288): B = 993463570 (mod 4831838208), clock 29, endpoint 26552225 + 129140163 z. -/
def route625 : Chain :=
  ⟨⟨993463570, 4831838208⟩, 29, [], 29⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993463570 4831838208 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 107819 (mod 524288): B = 993666322 (mod 4831838208), clock 29, endpoint 26557643 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨993666322, 4831838208⟩, 29, [], 29⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993666322 4831838208 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 108516 (mod 524288): B = 1000089874 (mod 4831838208), clock 29, endpoint 240563918 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨1000089874, 4831838208⟩, 29, [], 29⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000089874 4831838208 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 109031 (mod 524288): B = 1004836114 (mod 4831838208), clock 29, endpoint 80568533 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨1004836114, 4831838208⟩, 29, [], 29⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1004836114 4831838208 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 109148 (mod 524288): B = 1005914386 (mod 4831838208), clock 29, endpoint 80654987 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨1005914386, 4831838208⟩, 29, [], 29⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005914386 4831838208 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 109359 (mod 524288): B = 1007858962 (mod 4831838208), clock 29, endpoint 2992997 + 14348907 z. -/
def route630 : Chain :=
  ⟨⟨1007858962, 4831838208⟩, 29, [], 29⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007858962 4831838208 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 109481 (mod 524288): B = 1008983314 (mod 4831838208), clock 29, endpoint 80901056 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨1008983314, 4831838208⟩, 29, [], 29⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1008983314 4831838208 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 110276 (mod 524288): B = 1016310034 (mod 4831838208), clock 29, endpoint 244465553 + 1162261467 z. -/
def route632 : Chain :=
  ⟨⟨1016310034, 4831838208⟩, 29, [], 29⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016310034 4831838208 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 110337 (mod 524288): B = 1016872210 (mod 4831838208), clock 29, endpoint 81533594 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨1016872210, 4831838208⟩, 29, [], 29⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016872210 4831838208 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 110474 (mod 524288): B = 1018134802 (mod 4831838208), clock 29, endpoint 27211610 + 129140163 z. -/
def route634 : Chain :=
  ⟨⟨1018134802, 4831838208⟩, 29, [], 29⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1018134802 4831838208 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 110609 (mod 524288): B = 1019378962 (mod 4831838208), clock 29, endpoint 245203760 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨1019378962, 4831838208⟩, 29, [], 29⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019378962 4831838208 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 110656 (mod 524288): B = 1019812114 (mod 4831838208), clock 29, endpoint 245307953 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨1019812114, 4831838208⟩, 29, [], 29⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019812114 4831838208 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 110987 (mod 524288): B = 1022862610 (mod 4831838208), clock 29, endpoint 27337970 + 129140163 z. -/
def route637 : Chain :=
  ⟨⟨1022862610, 4831838208⟩, 29, [], 29⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1022862610 4831838208 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 111291 (mod 524288): B = 1025664274 (mod 4831838208), clock 29, endpoint 27412850 + 129140163 z. -/
def route638 : Chain :=
  ⟨⟨1025664274, 4831838208⟩, 29, [], 29⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025664274 4831838208 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 111365 (mod 524288): B = 1026346258 (mod 4831838208), clock 29, endpoint 82293230 + 387420489 z. -/
def route639 : Chain :=
  ⟨⟨1026346258, 4831838208⟩, 29, [], 29⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026346258 4831838208 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 111541 (mod 524288): B = 1027968274 (mod 4831838208), clock 29, endpoint 247269854 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨1027968274, 4831838208⟩, 29, [], 29⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027968274 4831838208 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 111546 (mod 524288): B = 1028014354 (mod 4831838208), clock 29, endpoint 82426979 + 387420489 z. -/
def route641 : Chain :=
  ⟨⟨1028014354, 4831838208⟩, 29, [], 29⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028014354 4831838208 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 111621 (mod 524288): B = 1028705554 (mod 4831838208), clock 29, endpoint 82482401 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨1028705554, 4831838208⟩, 29, [], 29⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028705554 4831838208 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 111777 (mod 524288): B = 1030143250 (mod 4831838208), clock 29, endpoint 27532559 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨1030143250, 4831838208⟩, 29, [], 29⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030143250 4831838208 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 111841 (mod 524288): B = 1030733074 (mod 4831838208), clock 29, endpoint 743804714 + 3486784401 z. -/
def route644 : Chain :=
  ⟨⟨1030733074, 4831838208⟩, 29, [], 29⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030733074 4831838208 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 111902 (mod 524288): B = 1031295250 (mod 4831838208), clock 29, endpoint 248070134 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨1031295250, 4831838208⟩, 29, [], 29⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031295250 4831838208 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 112423 (mod 524288): B = 1036096786 (mod 4831838208), clock 29, endpoint 27691679 + 129140163 z. -/
def route646 : Chain :=
  ⟨⟨1036096786, 4831838208⟩, 29, [], 29⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036096786 4831838208 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 112526 (mod 524288): B = 1037046034 (mod 4831838208), clock 29, endpoint 83151146 + 387420489 z. -/
def route647 : Chain :=
  ⟨⟨1037046034, 4831838208⟩, 29, [], 29⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037046034 4831838208 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 112529 (mod 524288): B = 1037073682 (mod 4831838208), clock 29, endpoint 27717788 + 129140163 z. -/
def route648 : Chain :=
  ⟨⟨1037073682, 4831838208⟩, 29, [], 29⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037073682 4831838208 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 113119 (mod 524288): B = 1042511122 (mod 4831838208), clock 29, endpoint 9287705 + 43046721 z. -/
def route649 : Chain :=
  ⟨⟨1042511122, 4831838208⟩, 29, [], 29⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042511122 4831838208 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 113127 (mod 524288): B = 1042584850 (mod 4831838208), clock 29, endpoint 9288362 + 43046721 z. -/
def route650 : Chain :=
  ⟨⟨1042584850, 4831838208⟩, 29, [], 29⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1042584850 4831838208 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 113230 (mod 524288): B = 1043534098 (mod 4831838208), clock 29, endpoint 83671364 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨1043534098, 4831838208⟩, 29, [], 29⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043534098 4831838208 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 113233 (mod 524288): B = 1043561746 (mod 4831838208), clock 29, endpoint 9297065 + 43046721 z. -/
def route652 : Chain :=
  ⟨⟨1043561746, 4831838208⟩, 29, [], 29⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043561746 4831838208 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 113292 (mod 524288): B = 1044105490 (mod 4831838208), clock 29, endpoint 251151536 + 1162261467 z. -/
def route653 : Chain :=
  ⟨⟨1044105490, 4831838208⟩, 29, [], 29⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044105490 4831838208 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 113325 (mod 524288): B = 1044409618 (mod 4831838208), clock 29, endpoint 83741564 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨1044409618, 4831838208⟩, 29, [], 29⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044409618 4831838208 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 113642 (mod 524288): B = 1047331090 (mod 4831838208), clock 29, endpoint 27991937 + 129140163 z. -/
def route655 : Chain :=
  ⟨⟨1047331090, 4831838208⟩, 29, [], 29⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047331090 4831838208 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 114248 (mod 524288): B = 1052915986 (mod 4831838208), clock 29, endpoint 84423611 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨1052915986, 4831838208⟩, 29, [], 29⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052915986 4831838208 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 114305 (mod 524288): B = 1053441298 (mod 4831838208), clock 29, endpoint 84465731 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨1053441298, 4831838208⟩, 29, [], 29⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1053441298 4831838208 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 114451 (mod 524288): B = 1054786834 (mod 4831838208), clock 29, endpoint 28191206 + 129140163 z. -/
def route658 : Chain :=
  ⟨⟨1054786834, 4831838208⟩, 29, [], 29⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054786834 4831838208 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 114573 (mod 524288): B = 1055911186 (mod 4831838208), clock 29, endpoint 28221257 + 129140163 z. -/
def route659 : Chain :=
  ⟨⟨1055911186, 4831838208⟩, 29, [], 29⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1055911186 4831838208 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 114657 (mod 524288): B = 1056685330 (mod 4831838208), clock 29, endpoint 84725840 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨1056685330, 4831838208⟩, 29, [], 29⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056685330 4831838208 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 114705 (mod 524288): B = 1057127698 (mod 4831838208), clock 29, endpoint 762851783 + 3486784401 z. -/
def route661 : Chain :=
  ⟨⟨1057127698, 4831838208⟩, 29, [], 29⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057127698 4831838208 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 114713 (mod 524288): B = 1057201426 (mod 4831838208), clock 29, endpoint 254301662 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨1057201426, 4831838208⟩, 29, [], 29⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057201426 4831838208 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 114717 (mod 524288): B = 1057238290 (mod 4831838208), clock 29, endpoint 28256726 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨1057238290, 4831838208⟩, 29, [], 29⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057238290 4831838208 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 115142 (mod 524288): B = 1061155090 (mod 4831838208), clock 29, endpoint 85084229 + 387420489 z. -/
def route664 : Chain :=
  ⟨⟨1061155090, 4831838208⟩, 29, [], 29⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061155090 4831838208 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 115252 (mod 524288): B = 1062168850 (mod 4831838208), clock 29, endpoint 255496538 + 1162261467 z. -/
def route665 : Chain :=
  ⟨⟨1062168850, 4831838208⟩, 29, [], 29⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062168850 4831838208 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 115359 (mod 524288): B = 1063154962 (mod 4831838208), clock 29, endpoint 85244582 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨1063154962, 4831838208⟩, 29, [], 29⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063154962 4831838208 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 115510 (mod 524288): B = 1064546578 (mod 4831838208), clock 29, endpoint 85356161 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨1064546578, 4831838208⟩, 29, [], 29⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064546578 4831838208 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 115541 (mod 524288): B = 1064832274 (mod 4831838208), clock 29, endpoint 85379069 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨1064832274, 4831838208⟩, 29, [], 29⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1064832274 4831838208 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 116331 (mod 524288): B = 1072112914 (mod 4831838208), clock 29, endpoint 85962836 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨1072112914, 4831838208⟩, 29, [], 29⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072112914 4831838208 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 116346 (mod 524288): B = 1072251154 (mod 4831838208), clock 29, endpoint 257921759 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨1072251154, 4831838208⟩, 29, [], 29⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072251154 4831838208 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 116605 (mod 524288): B = 1074638098 (mod 4831838208), clock 29, endpoint 86165309 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨1074638098, 4831838208⟩, 29, [], 29⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074638098 4831838208 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 116692 (mod 524288): B = 1075439890 (mod 4831838208), clock 29, endpoint 258688784 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨1075439890, 4831838208⟩, 29, [], 29⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075439890 4831838208 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 116898 (mod 524288): B = 1077338386 (mod 4831838208), clock 29, endpoint 259145453 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨1077338386, 4831838208⟩, 29, [], 29⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077338386 4831838208 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 116981 (mod 524288): B = 1078103314 (mod 4831838208), clock 29, endpoint 28814384 + 129140163 z. -/
def route674 : Chain :=
  ⟨⟨1078103314, 4831838208⟩, 29, [], 29⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1078103314 4831838208 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 117121 (mod 524288): B = 1079393554 (mod 4831838208), clock 29, endpoint 86546603 + 387420489 z. -/
def route675 : Chain :=
  ⟨⟨1079393554, 4831838208⟩, 29, [], 29⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079393554 4831838208 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 117330 (mod 524288): B = 1081319698 (mod 4831838208), clock 29, endpoint 86701043 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨1081319698, 4831838208⟩, 29, [], 29⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1081319698 4831838208 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 117423 (mod 524288): B = 1082176786 (mod 4831838208), clock 29, endpoint 28923257 + 129140163 z. -/
def route677 : Chain :=
  ⟨⟨1082176786, 4831838208⟩, 29, [], 29⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082176786 4831838208 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 117600 (mod 524288): B = 1083808018 (mod 4831838208), clock 29, endpoint 28966853 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨1083808018, 4831838208⟩, 29, [], 29⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083808018 4831838208 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 117714 (mod 524288): B = 1084858642 (mod 4831838208), clock 29, endpoint 28994933 + 129140163 z. -/
def route679 : Chain :=
  ⟨⟨1084858642, 4831838208⟩, 29, [], 29⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084858642 4831838208 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 118082 (mod 524288): B = 1088250130 (mod 4831838208), clock 29, endpoint 87256730 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨1088250130, 4831838208⟩, 29, [], 29⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088250130 4831838208 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 118205 (mod 524288): B = 1089383698 (mod 4831838208), clock 29, endpoint 29115875 + 129140163 z. -/
def route681 : Chain :=
  ⟨⟨1089383698, 4831838208⟩, 29, [], 29⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089383698 4831838208 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 118437 (mod 524288): B = 1091521810 (mod 4831838208), clock 29, endpoint 9724340 + 43046721 z. -/
def route682 : Chain :=
  ⟨⟨1091521810, 4831838208⟩, 29, [], 29⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091521810 4831838208 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 119170 (mod 524288): B = 1098277138 (mod 4831838208), clock 29, endpoint 9784523 + 43046721 z. -/
def route683 : Chain :=
  ⟨⟨1098277138, 4831838208⟩, 29, [], 29⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098277138 4831838208 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 119262 (mod 524288): B = 1099125010 (mod 4831838208), clock 29, endpoint 88128686 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨1099125010, 4831838208⟩, 29, [], 29⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099125010 4831838208 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 119264 (mod 524288): B = 1099143442 (mod 4831838208), clock 29, endpoint 29376722 + 129140163 z. -/
def route685 : Chain :=
  ⟨⟨1099143442, 4831838208⟩, 29, [], 29⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099143442 4831838208 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 119455 (mod 524288): B = 1100903698 (mod 4831838208), clock 29, endpoint 9807923 + 43046721 z. -/
def route686 : Chain :=
  ⟨⟨1100903698, 4831838208⟩, 29, [], 29⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100903698 4831838208 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 119586 (mod 524288): B = 1102110994 (mod 4831838208), clock 29, endpoint 7157816444 + 31381059609 z. -/
def route687 : Chain :=
  ⟨⟨1102110994, 4831838208⟩, 29, [], 29⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1102110994 4831838208 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 119693 (mod 524288): B = 1103097106 (mod 4831838208), clock 29, endpoint 29482391 + 129140163 z. -/
def route688 : Chain :=
  ⟨⟨1103097106, 4831838208⟩, 29, [], 29⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103097106 4831838208 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 120074 (mod 524288): B = 1106608402 (mod 4831838208), clock 29, endpoint 9858746 + 43046721 z. -/
def route689 : Chain :=
  ⟨⟨1106608402, 4831838208⟩, 29, [], 29⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1106608402 4831838208 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 120135 (mod 524288): B = 1107170578 (mod 4831838208), clock 29, endpoint 29591264 + 129140163 z. -/
def route690 : Chain :=
  ⟨⟨1107170578, 4831838208⟩, 29, [], 29⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107170578 4831838208 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 120242 (mod 524288): B = 1108156690 (mod 4831838208), clock 29, endpoint 88852853 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨1108156690, 4831838208⟩, 29, [], 29⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108156690 4831838208 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 120361 (mod 524288): B = 1109253394 (mod 4831838208), clock 29, endpoint 266822363 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨1109253394, 4831838208⟩, 29, [], 29⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109253394 4831838208 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 120426 (mod 524288): B = 1109852434 (mod 4831838208), clock 29, endpoint 29662940 + 129140163 z. -/
def route693 : Chain :=
  ⟨⟨1109852434, 4831838208⟩, 29, [], 29⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109852434 4831838208 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 120437 (mod 524288): B = 1109953810 (mod 4831838208), clock 29, endpoint 266990843 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨1109953810, 4831838208⟩, 29, [], 29⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1109953810 4831838208 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 120489 (mod 524288): B = 1110433042 (mod 4831838208), clock 29, endpoint 89035373 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨1110433042, 4831838208⟩, 29, [], 29⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110433042 4831838208 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 120510 (mod 524288): B = 1110626578 (mod 4831838208), clock 29, endpoint 29683631 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨1110626578, 4831838208⟩, 29, [], 29⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1110626578 4831838208 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 120555 (mod 524288): B = 1111041298 (mod 4831838208), clock 29, endpoint 89084144 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨1111041298, 4831838208⟩, 29, [], 29⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1111041298 4831838208 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 120701 (mod 524288): B = 1112386834 (mod 4831838208), clock 29, endpoint 9910226 + 43046721 z. -/
def route698 : Chain :=
  ⟨⟨1112386834, 4831838208⟩, 29, [], 29⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1112386834 4831838208 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 121135 (mod 524288): B = 1116386578 (mod 4831838208), clock 29, endpoint 3315287 + 14348907 z. -/
def route699 : Chain :=
  ⟨⟨1116386578, 4831838208⟩, 29, [], 29⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116386578 4831838208 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 121193 (mod 524288): B = 1116921106 (mod 4831838208), clock 29, endpoint 89555591 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨1116921106, 4831838208⟩, 29, [], 29⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1116921106 4831838208 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 121241 (mod 524288): B = 1117363474 (mod 4831838208), clock 29, endpoint 89591060 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨1117363474, 4831838208⟩, 29, [], 29⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117363474 4831838208 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 121250 (mod 524288): B = 1117446418 (mod 4831838208), clock 29, endpoint 89597711 + 387420489 z. -/
def route702 : Chain :=
  ⟨⟨1117446418, 4831838208⟩, 29, [], 29⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1117446418 4831838208 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 121371 (mod 524288): B = 1118561554 (mod 4831838208), clock 29, endpoint 89687123 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨1118561554, 4831838208⟩, 29, [], 29⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1118561554 4831838208 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 121729 (mod 524288): B = 1121860882 (mod 4831838208), clock 29, endpoint 29983889 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨1121860882, 4831838208⟩, 29, [], 29⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121860882 4831838208 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 121817 (mod 524288): B = 1122671890 (mod 4831838208), clock 29, endpoint 270050078 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨1122671890, 4831838208⟩, 29, [], 29⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122671890 4831838208 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 122154 (mod 524288): B = 1125777682 (mod 4831838208), clock 29, endpoint 90265718 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨1125777682, 4831838208⟩, 29, [], 29⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125777682 4831838208 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 122603 (mod 524288): B = 1129915666 (mod 4831838208), clock 29, endpoint 30199169 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨1129915666, 4831838208⟩, 29, [], 29⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129915666 4831838208 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 122709 (mod 524288): B = 1130892562 (mod 4831838208), clock 29, endpoint 30225278 + 129140163 z. -/
def route708 : Chain :=
  ⟨⟨1130892562, 4831838208⟩, 29, [], 29⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1130892562 4831838208 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 122981 (mod 524288): B = 1133399314 (mod 4831838208), clock 29, endpoint 10097426 + 43046721 z. -/
def route709 : Chain :=
  ⟨⟨1133399314, 4831838208⟩, 29, [], 29⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133399314 4831838208 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 123092 (mod 524288): B = 1134422290 (mod 4831838208), clock 29, endpoint 2455888916 + 10460353203 z. -/
def route710 : Chain :=
  ⟨⟨1134422290, 4831838208⟩, 29, [], 29⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134422290 4831838208 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 123144 (mod 524288): B = 1134901522 (mod 4831838208), clock 29, endpoint 90997274 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨1134901522, 4831838208⟩, 29, [], 29⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134901522 4831838208 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 123275 (mod 524288): B = 1136108818 (mod 4831838208), clock 29, endpoint 91094078 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨1136108818, 4831838208⟩, 29, [], 29⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1136108818 4831838208 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 123499 (mod 524288): B = 1138173202 (mod 4831838208), clock 29, endpoint 30419867 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨1138173202, 4831838208⟩, 29, [], 29⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138173202 4831838208 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 123509 (mod 524288): B = 1138265362 (mod 4831838208), clock 29, endpoint 821402903 + 3486784401 z. -/
def route714 : Chain :=
  ⟨⟨1138265362, 4831838208⟩, 29, [], 29⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138265362 4831838208 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 123534 (mod 524288): B = 1138495762 (mod 4831838208), clock 29, endpoint 91285463 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨1138495762, 4831838208⟩, 29, [], 29⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138495762 4831838208 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 123537 (mod 524288): B = 1138523410 (mod 4831838208), clock 29, endpoint 30429227 + 129140163 z. -/
def route716 : Chain :=
  ⟨⟨1138523410, 4831838208⟩, 29, [], 29⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1138523410 4831838208 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 123609 (mod 524288): B = 1139186962 (mod 4831838208), clock 29, endpoint 274022651 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨1139186962, 4831838208⟩, 29, [], 29⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139186962 4831838208 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 123755 (mod 524288): B = 1140532498 (mod 4831838208), clock 29, endpoint 10160975 + 43046721 z. -/
def route718 : Chain :=
  ⟨⟨1140532498, 4831838208⟩, 29, [], 29⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140532498 4831838208 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 123829 (mod 524288): B = 1141214482 (mod 4831838208), clock 29, endpoint 823531070 + 3486784401 z. -/
def route719 : Chain :=
  ⟨⟨1141214482, 4831838208⟩, 29, [], 29⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141214482 4831838208 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 124333 (mod 524288): B = 1145859346 (mod 4831838208), clock 29, endpoint 91875881 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨1145859346, 4831838208⟩, 29, [], 29⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145859346 4831838208 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 124513 (mod 524288): B = 1147518226 (mod 4831838208), clock 29, endpoint 92008892 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨1147518226, 4831838208⟩, 29, [], 29⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1147518226 4831838208 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 124723 (mod 524288): B = 1149453586 (mod 4831838208), clock 29, endpoint 92164070 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨1149453586, 4831838208⟩, 29, [], 29⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149453586 4831838208 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 124741 (mod 524288): B = 1149619474 (mod 4831838208), clock 29, endpoint 92177372 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨1149619474, 4831838208⟩, 29, [], 29⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1149619474 4831838208 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 125189 (mod 524288): B = 1153748242 (mod 4831838208), clock 29, endpoint 92508419 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨1153748242, 4831838208⟩, 29, [], 29⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1153748242 4831838208 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 125204 (mod 524288): B = 1153886482 (mod 4831838208), clock 29, endpoint 277558508 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨1153886482, 4831838208⟩, 29, [], 29⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1153886482 4831838208 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 125383 (mod 524288): B = 1155536146 (mod 4831838208), clock 29, endpoint 30883925 + 129140163 z. -/
def route726 : Chain :=
  ⟨⟨1155536146, 4831838208⟩, 29, [], 29⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155536146 4831838208 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 125518 (mod 524288): B = 1156780306 (mod 4831838208), clock 29, endpoint 278254595 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨1156780306, 4831838208⟩, 29, [], 29⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156780306 4831838208 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 125630 (mod 524288): B = 1157812498 (mod 4831838208), clock 29, endpoint 30944765 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨1157812498, 4831838208⟩, 29, [], 29⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157812498 4831838208 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 125755 (mod 524288): B = 1158964498 (mod 4831838208), clock 29, endpoint 278779988 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨1158964498, 4831838208⟩, 29, [], 29⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158964498 4831838208 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 126112 (mod 524288): B = 1162254610 (mod 4831838208), clock 29, endpoint 93190466 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨1162254610, 4831838208⟩, 29, [], 29⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162254610 4831838208 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 126146 (mod 524288): B = 1162567954 (mod 4831838208), clock 29, endpoint 2516820923 + 10460353203 z. -/
def route731 : Chain :=
  ⟨⟨1162567954, 4831838208⟩, 29, [], 29⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1162567954 4831838208 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 126298 (mod 524288): B = 1163968786 (mod 4831838208), clock 29, endpoint 279983729 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨1163968786, 4831838208⟩, 29, [], 29⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163968786 4831838208 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 126312 (mod 524288): B = 1164097810 (mod 4831838208), clock 29, endpoint 93338255 + 387420489 z. -/
def route733 : Chain :=
  ⟨⟨1164097810, 4831838208⟩, 29, [], 29⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164097810 4831838208 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 126368 (mod 524288): B = 1164613906 (mod 4831838208), clock 29, endpoint 280138907 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨1164613906, 4831838208⟩, 29, [], 29⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164613906 4831838208 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 126426 (mod 524288): B = 1165148434 (mod 4831838208), clock 29, endpoint 93422495 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨1165148434, 4831838208⟩, 29, [], 29⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165148434 4831838208 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 126610 (mod 524288): B = 1166844178 (mod 4831838208), clock 29, endpoint 31186154 + 129140163 z. -/
def route736 : Chain :=
  ⟨⟨1166844178, 4831838208⟩, 29, [], 29⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1166844178 4831838208 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 126918 (mod 524288): B = 1169682706 (mod 4831838208), clock 29, endpoint 93786056 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨1169682706, 4831838208⟩, 29, [], 29⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169682706 4831838208 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 127130 (mod 524288): B = 1171636498 (mod 4831838208), clock 29, endpoint 93942713 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨1171636498, 4831838208⟩, 29, [], 29⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171636498 4831838208 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 127457 (mod 524288): B = 1174650130 (mod 4831838208), clock 29, endpoint 31394783 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨1174650130, 4831838208⟩, 29, [], 29⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174650130 4831838208 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 127990 (mod 524288): B = 1179562258 (mod 4831838208), clock 29, endpoint 10508690 + 43046721 z. -/
def route740 : Chain :=
  ⟨⟨1179562258, 4831838208⟩, 29, [], 29⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179562258 4831838208 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 128072 (mod 524288): B = 1180317970 (mod 4831838208), clock 29, endpoint 94638800 + 387420489 z. -/
def route741 : Chain :=
  ⟨⟨1180317970, 4831838208⟩, 29, [], 29⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180317970 4831838208 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 128258 (mod 524288): B = 1182032146 (mod 4831838208), clock 29, endpoint 284328731 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨1182032146, 4831838208⟩, 29, [], 29⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1182032146 4831838208 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 128570 (mod 524288): B = 1184907538 (mod 4831838208), clock 29, endpoint 31668932 + 129140163 z. -/
def route743 : Chain :=
  ⟨⟨1184907538, 4831838208⟩, 29, [], 29⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184907538 4831838208 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 128642 (mod 524288): B = 1185571090 (mod 4831838208), clock 29, endpoint 95060000 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨1185571090, 4831838208⟩, 29, [], 29⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185571090 4831838208 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 129474 (mod 524288): B = 1193238802 (mod 4831838208), clock 29, endpoint 31891601 + 129140163 z. -/
def route745 : Chain :=
  ⟨⟨1193238802, 4831838208⟩, 29, [], 29⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193238802 4831838208 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 129645 (mod 524288): B = 1194814738 (mod 4831838208), clock 29, endpoint 31933721 + 129140163 z. -/
def route746 : Chain :=
  ⟨⟨1194814738, 4831838208⟩, 29, [], 29⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194814738 4831838208 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 129711 (mod 524288): B = 1195422994 (mod 4831838208), clock 29, endpoint 3549998 + 14348907 z. -/
def route747 : Chain :=
  ⟨⟨1195422994, 4831838208⟩, 29, [], 29⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195422994 4831838208 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 129717 (mod 524288): B = 1195478290 (mod 4831838208), clock 29, endpoint 95854367 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨1195478290, 4831838208⟩, 29, [], 29⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195478290 4831838208 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 130079 (mod 524288): B = 1198814482 (mod 4831838208), clock 29, endpoint 32040623 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨1198814482, 4831838208⟩, 29, [], 29⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1198814482 4831838208 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 130270 (mod 524288): B = 1200574738 (mod 4831838208), clock 29, endpoint 96263003 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨1200574738, 4831838208⟩, 29, [], 29⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200574738 4831838208 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 130418 (mod 524288): B = 1201938706 (mod 4831838208), clock 29, endpoint 289117100 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨1201938706, 4831838208⟩, 29, [], 29⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201938706 4831838208 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 130495 (mod 524288): B = 1202648338 (mod 4831838208), clock 29, endpoint 96429266 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨1202648338, 4831838208⟩, 29, [], 29⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202648338 4831838208 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 131088 (mod 524288): B = 1208113426 (mod 4831838208), clock 29, endpoint 96867461 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨1208113426, 4831838208⟩, 29, [], 29⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208113426 4831838208 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 131109 (mod 524288): B = 1208306962 (mod 4831838208), clock 29, endpoint 10764776 + 43046721 z. -/
def route754 : Chain :=
  ⟨⟨1208306962, 4831838208⟩, 29, [], 29⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208306962 4831838208 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 131193 (mod 524288): B = 1209081106 (mod 4831838208), clock 29, endpoint 96945050 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨1209081106, 4831838208⟩, 29, [], 29⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209081106 4831838208 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 131202 (mod 524288): B = 1209164050 (mod 4831838208), clock 29, endpoint 96951701 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨1209164050, 4831838208⟩, 29, [], 29⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209164050 4831838208 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 131212 (mod 524288): B = 1209256210 (mod 4831838208), clock 29, endpoint 96959090 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨1209256210, 4831838208⟩, 29, [], 29⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1209256210 4831838208 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 131344 (mod 524288): B = 1210472722 (mod 4831838208), clock 29, endpoint 291169892 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨1210472722, 4831838208⟩, 29, [], 29⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210472722 4831838208 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 131593 (mod 524288): B = 1212767506 (mod 4831838208), clock 29, endpoint 875165654 + 3486784401 z. -/
def route759 : Chain :=
  ⟨⟨1212767506, 4831838208⟩, 29, [], 29⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212767506 4831838208 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 131973 (mod 524288): B = 1216269586 (mod 4831838208), clock 29, endpoint 877692854 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨1216269586, 4831838208⟩, 29, [], 29⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216269586 4831838208 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 132143 (mod 524288): B = 1217836306 (mod 4831838208), clock 29, endpoint 10849673 + 43046721 z. -/
def route761 : Chain :=
  ⟨⟨1217836306, 4831838208⟩, 29, [], 29⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217836306 4831838208 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 132164 (mod 524288): B = 1218029842 (mod 4831838208), clock 29, endpoint 878963096 + 3486784401 z. -/
def route762 : Chain :=
  ⟨⟨1218029842, 4831838208⟩, 29, [], 29⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218029842 4831838208 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 132258 (mod 524288): B = 1218896146 (mod 4831838208), clock 29, endpoint 97732028 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨1218896146, 4831838208⟩, 29, [], 29⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218896146 4831838208 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 132300 (mod 524288): B = 1219283218 (mod 4831838208), clock 29, endpoint 32587688 + 129140163 z. -/
def route764 : Chain :=
  ⟨⟨1219283218, 4831838208⟩, 29, [], 29⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219283218 4831838208 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 132306 (mod 524288): B = 1219338514 (mod 4831838208), clock 29, endpoint 97767497 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨1219338514, 4831838208⟩, 29, [], 29⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219338514 4831838208 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 132363 (mod 524288): B = 1219863826 (mod 4831838208), clock 29, endpoint 10867736 + 43046721 z. -/
def route766 : Chain :=
  ⟨⟨1219863826, 4831838208⟩, 29, [], 29⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219863826 4831838208 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 132423 (mod 524288): B = 1220416786 (mod 4831838208), clock 29, endpoint 3624221 + 14348907 z. -/
def route767 : Chain :=
  ⟨⟨1220416786, 4831838208⟩, 29, [], 29⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1220416786 4831838208 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 132649 (mod 524288): B = 1222499602 (mod 4831838208), clock 29, endpoint 882188597 + 3486784401 z. -/
def route768 : Chain :=
  ⟨⟨1222499602, 4831838208⟩, 29, [], 29⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1222499602 4831838208 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 132661 (mod 524288): B = 1222610194 (mod 4831838208), clock 29, endpoint 32676608 + 129140163 z. -/
def route769 : Chain :=
  ⟨⟨1222610194, 4831838208⟩, 29, [], 29⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1222610194 4831838208 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 132917 (mod 524288): B = 1224969490 (mod 4831838208), clock 29, endpoint 10913222 + 43046721 z. -/
def route770 : Chain :=
  ⟨⟨1224969490, 4831838208⟩, 29, [], 29⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224969490 4831838208 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 133010 (mod 524288): B = 1225826578 (mod 4831838208), clock 29, endpoint 98287715 + 387420489 z. -/
def route771 : Chain :=
  ⟨⟨1225826578, 4831838208⟩, 29, [], 29⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225826578 4831838208 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 133402 (mod 524288): B = 1229439250 (mod 4831838208), clock 29, endpoint 32859128 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨1229439250, 4831838208⟩, 29, [], 29⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229439250 4831838208 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 133675 (mod 524288): B = 1231955218 (mod 4831838208), clock 29, endpoint 98779115 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨1231955218, 4831838208⟩, 29, [], 29⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1231955218 4831838208 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 133821 (mod 524288): B = 1233300754 (mod 4831838208), clock 29, endpoint 10987445 + 43046721 z. -/
def route774 : Chain :=
  ⟨⟨1233300754, 4831838208⟩, 29, [], 29⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233300754 4831838208 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 133824 (mod 524288): B = 1233328402 (mod 4831838208), clock 29, endpoint 296667650 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨1233328402, 4831838208⟩, 29, [], 29⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233328402 4831838208 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 133957 (mod 524288): B = 1234554130 (mod 4831838208), clock 29, endpoint 296962490 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨1234554130, 4831838208⟩, 29, [], 29⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1234554130 4831838208 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 134028 (mod 524288): B = 1235208466 (mod 4831838208), clock 29, endpoint 99039962 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨1235208466, 4831838208⟩, 29, [], 29⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1235208466 4831838208 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 134085 (mod 524288): B = 1235733778 (mod 4831838208), clock 29, endpoint 99082082 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨1235733778, 4831838208⟩, 29, [], 29⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1235733778 4831838208 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 134228 (mod 524288): B = 1237051666 (mod 4831838208), clock 29, endpoint 99187751 + 387420489 z. -/
def route779 : Chain :=
  ⟨⟨1237051666, 4831838208⟩, 29, [], 29⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1237051666 4831838208 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 134284 (mod 524288): B = 1237567762 (mod 4831838208), clock 29, endpoint 297687395 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨1237567762, 4831838208⟩, 29, [], 29⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1237567762 4831838208 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 134507 (mod 524288): B = 1239622930 (mod 4831838208), clock 29, endpoint 33131306 + 129140163 z. -/
def route781 : Chain :=
  ⟨⟨1239622930, 4831838208⟩, 29, [], 29⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1239622930 4831838208 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 134785 (mod 524288): B = 1242184978 (mod 4831838208), clock 29, endpoint 298798031 + 1162261467 z. -/
def route782 : Chain :=
  ⟨⟨1242184978, 4831838208⟩, 29, [], 29⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1242184978 4831838208 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 135149 (mod 524288): B = 1245539602 (mod 4831838208), clock 29, endpoint 99868322 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨1245539602, 4831838208⟩, 29, [], 29⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1245539602 4831838208 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 135227 (mod 524288): B = 1246258450 (mod 4831838208), clock 29, endpoint 99925958 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨1246258450, 4831838208⟩, 29, [], 29⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246258450 4831838208 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 135312 (mod 524288): B = 1247041810 (mod 4831838208), clock 29, endpoint 99988769 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨1247041810, 4831838208⟩, 29, [], 29⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247041810 4831838208 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 135411 (mod 524288): B = 1247954194 (mod 4831838208), clock 29, endpoint 33353975 + 129140163 z. -/
def route786 : Chain :=
  ⟨⟨1247954194, 4831838208⟩, 29, [], 29⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247954194 4831838208 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 135432 (mod 524288): B = 1248147730 (mod 4831838208), clock 29, endpoint 300232325 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨1248147730, 4831838208⟩, 29, [], 29⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248147730 4831838208 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 135483 (mod 524288): B = 1248617746 (mod 4831838208), clock 29, endpoint 100115129 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨1248617746, 4831838208⟩, 29, [], 29⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248617746 4831838208 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 135582 (mod 524288): B = 1249530130 (mod 4831838208), clock 29, endpoint 33396095 + 129140163 z. -/
def route789 : Chain :=
  ⟨⟨1249530130, 4831838208⟩, 29, [], 29⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249530130 4831838208 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 135609 (mod 524288): B = 1249778962 (mod 4831838208), clock 29, endpoint 33402746 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨1249778962, 4831838208⟩, 29, [], 29⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249778962 4831838208 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 136131 (mod 524288): B = 1254589714 (mod 4831838208), clock 29, endpoint 100593965 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨1254589714, 4831838208⟩, 29, [], 29⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254589714 4831838208 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 136174 (mod 524288): B = 1254986002 (mod 4831838208), clock 29, endpoint 301877219 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨1254986002, 4831838208⟩, 29, [], 29⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254986002 4831838208 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 136285 (mod 524288): B = 1256008978 (mod 4831838208), clock 29, endpoint 33569255 + 129140163 z. -/
def route793 : Chain :=
  ⟨⟨1256008978, 4831838208⟩, 29, [], 29⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256008978 4831838208 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 136375 (mod 524288): B = 1256838418 (mod 4831838208), clock 29, endpoint 100774268 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨1256838418, 4831838208⟩, 29, [], 29⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256838418 4831838208 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 136483 (mod 524288): B = 1257833746 (mod 4831838208), clock 29, endpoint 100854074 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨1257833746, 4831838208⟩, 29, [], 29⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257833746 4831838208 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 136486 (mod 524288): B = 1257861394 (mod 4831838208), clock 29, endpoint 33618764 + 129140163 z. -/
def route796 : Chain :=
  ⟨⟨1257861394, 4831838208⟩, 29, [], 29⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257861394 4831838208 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 136558 (mod 524288): B = 1258524946 (mod 4831838208), clock 29, endpoint 100909496 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨1258524946, 4831838208⟩, 29, [], 29⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258524946 4831838208 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 137067 (mod 524288): B = 1263215890 (mod 4831838208), clock 29, endpoint 303856859 + 1162261467 z. -/
def route798 : Chain :=
  ⟨⟨1263215890, 4831838208⟩, 29, [], 29⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263215890 4831838208 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 137075 (mod 524288): B = 1263289618 (mod 4831838208), clock 29, endpoint 33763844 + 129140163 z. -/
def route799 : Chain :=
  ⟨⟨1263289618, 4831838208⟩, 29, [], 29⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263289618 4831838208 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 137082 (mod 524288): B = 1263354130 (mod 4831838208), clock 29, endpoint 101296703 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨1263354130, 4831838208⟩, 29, [], 29⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263354130 4831838208 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 137140 (mod 524288): B = 1263888658 (mod 4831838208), clock 29, endpoint 912056051 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨1263888658, 4831838208⟩, 29, [], 29⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263888658 4831838208 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 137360 (mod 524288): B = 1265916178 (mod 4831838208), clock 29, endpoint 33834044 + 129140163 z. -/
def route802 : Chain :=
  ⟨⟨1265916178, 4831838208⟩, 29, [], 29⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1265916178 4831838208 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 138229 (mod 524288): B = 1273924882 (mod 4831838208), clock 29, endpoint 306432821 + 1162261467 z. -/
def route803 : Chain :=
  ⟨⟨1273924882, 4831838208⟩, 29, [], 29⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273924882 4831838208 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 138370 (mod 524288): B = 1275224338 (mod 4831838208), clock 29, endpoint 34082822 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨1275224338, 4831838208⟩, 29, [], 29⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1275224338 4831838208 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 138465 (mod 524288): B = 1276099858 (mod 4831838208), clock 29, endpoint 34106222 + 129140163 z. -/
def route805 : Chain :=
  ⟨⟨1276099858, 4831838208⟩, 29, [], 29⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276099858 4831838208 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 138537 (mod 524288): B = 1276763410 (mod 4831838208), clock 29, endpoint 102371870 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨1276763410, 4831838208⟩, 29, [], 29⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276763410 4831838208 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 138586 (mod 524288): B = 1277214994 (mod 4831838208), clock 29, endpoint 921672695 + 3486784401 z. -/
def route807 : Chain :=
  ⟨⟨1277214994, 4831838208⟩, 29, [], 29⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1277214994 4831838208 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 139118 (mod 524288): B = 1282117906 (mod 4831838208), clock 29, endpoint 102801197 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨1282117906, 4831838208⟩, 29, [], 29⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282117906 4831838208 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 139245 (mod 524288): B = 1283288338 (mod 4831838208), clock 29, endpoint 11432783 + 43046721 z. -/
def route809 : Chain :=
  ⟨⟨1283288338, 4831838208⟩, 29, [], 29⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1283288338 4831838208 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 139337 (mod 524288): B = 1284136210 (mod 4831838208), clock 29, endpoint 102963026 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨1284136210, 4831838208⟩, 29, [], 29⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1284136210 4831838208 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 139984 (mod 524288): B = 1290098962 (mod 4831838208), clock 29, endpoint 103441124 + 387420489 z. -/
def route811 : Chain :=
  ⟨⟨1290098962, 4831838208⟩, 29, [], 29⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290098962 4831838208 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 140317 (mod 524288): B = 1293167890 (mod 4831838208), clock 29, endpoint 103687193 + 387420489 z. -/
def route812 : Chain :=
  ⟨⟨1293167890, 4831838208⟩, 29, [], 29⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293167890 4831838208 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 140398 (mod 524288): B = 1293914386 (mod 4831838208), clock 29, endpoint 311241143 + 1162261467 z. -/
def route813 : Chain :=
  ⟨⟨1293914386, 4831838208⟩, 29, [], 29⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293914386 4831838208 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 140722 (mod 524288): B = 1296900370 (mod 4831838208), clock 29, endpoint 311959397 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨1296900370, 4831838208⟩, 29, [], 29⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1296900370 4831838208 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 140729 (mod 524288): B = 1296964882 (mod 4831838208), clock 29, endpoint 34663880 + 129140163 z. -/
def route815 : Chain :=
  ⟨⟨1296964882, 4831838208⟩, 29, [], 29⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1296964882 4831838208 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 140868 (mod 524288): B = 1298245906 (mod 4831838208), clock 29, endpoint 312283055 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨1298245906, 4831838208⟩, 29, [], 29⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298245906 4831838208 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 140890 (mod 524288): B = 1298448658 (mod 4831838208), clock 29, endpoint 312331826 + 1162261467 z. -/
def route817 : Chain :=
  ⟨⟨1298448658, 4831838208⟩, 29, [], 29⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298448658 4831838208 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 141086 (mod 524288): B = 1300254994 (mod 4831838208), clock 29, endpoint 104255444 + 387420489 z. -/
def route818 : Chain :=
  ⟨⟨1300254994, 4831838208⟩, 29, [], 29⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1300254994 4831838208 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 141459 (mod 524288): B = 1303692562 (mod 4831838208), clock 29, endpoint 104531069 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨1303692562, 4831838208⟩, 29, [], 29⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303692562 4831838208 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 141861 (mod 524288): B = 1307397394 (mod 4831838208), clock 29, endpoint 34942709 + 129140163 z. -/
def route820 : Chain :=
  ⟨⟨1307397394, 4831838208⟩, 29, [], 29⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1307397394 4831838208 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 142377 (mod 524288): B = 1312152850 (mod 4831838208), clock 29, endpoint 315628265 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨1312152850, 4831838208⟩, 29, [], 29⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312152850 4831838208 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 142393 (mod 524288): B = 1312300306 (mod 4831838208), clock 29, endpoint 35073749 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨1312300306, 4831838208⟩, 29, [], 29⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312300306 4831838208 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 142527 (mod 524288): B = 1313535250 (mod 4831838208), clock 29, endpoint 11702252 + 43046721 z. -/
def route823 : Chain :=
  ⟨⟨1313535250, 4831838208⟩, 29, [], 29⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313535250 4831838208 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 143086 (mod 524288): B = 1318686994 (mod 4831838208), clock 29, endpoint 105733334 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨1318686994, 4831838208⟩, 29, [], 29⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318686994 4831838208 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 143133 (mod 524288): B = 1319120146 (mod 4831838208), clock 29, endpoint 105768065 + 387420489 z. -/
def route825 : Chain :=
  ⟨⟨1319120146, 4831838208⟩, 29, [], 29⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1319120146 4831838208 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 143438 (mod 524288): B = 1321931026 (mod 4831838208), clock 29, endpoint 105993443 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨1321931026, 4831838208⟩, 29, [], 29⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321931026 4831838208 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 143525 (mod 524288): B = 1322732818 (mod 4831838208), clock 29, endpoint 35352578 + 129140163 z. -/
def route827 : Chain :=
  ⟨⟨1322732818, 4831838208⟩, 29, [], 29⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322732818 4831838208 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 143825 (mod 524288): B = 1325497618 (mod 4831838208), clock 29, endpoint 106279415 + 387420489 z. -/
def route828 : Chain :=
  ⟨⟨1325497618, 4831838208⟩, 29, [], 29⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1325497618 4831838208 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 144161 (mod 524288): B = 1328594194 (mod 4831838208), clock 29, endpoint 106527701 + 387420489 z. -/
def route829 : Chain :=
  ⟨⟨1328594194, 4831838208⟩, 29, [], 29⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1328594194 4831838208 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 144258 (mod 524288): B = 1329488146 (mod 4831838208), clock 29, endpoint 35533127 + 129140163 z. -/
def route830 : Chain :=
  ⟨⟨1329488146, 4831838208⟩, 29, [], 29⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329488146 4831838208 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 144265 (mod 524288): B = 1329552658 (mod 4831838208), clock 29, endpoint 106604552 + 387420489 z. -/
def route831 : Chain :=
  ⟨⟨1329552658, 4831838208⟩, 29, [], 29⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1329552658 4831838208 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 144413 (mod 524288): B = 1330916626 (mod 4831838208), clock 29, endpoint 320141747 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨1330916626, 4831838208⟩, 29, [], 29⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1330916626 4831838208 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 144677 (mod 524288): B = 1333349650 (mod 4831838208), clock 29, endpoint 11878778 + 43046721 z. -/
def route833 : Chain :=
  ⟨⟨1333349650, 4831838208⟩, 29, [], 29⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1333349650 4831838208 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 145182 (mod 524288): B = 1338003730 (mod 4831838208), clock 29, endpoint 11920241 + 43046721 z. -/
def route834 : Chain :=
  ⟨⟨1338003730, 4831838208⟩, 29, [], 29⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1338003730 4831838208 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 145549 (mod 524288): B = 1341386002 (mod 4831838208), clock 29, endpoint 107553359 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨1341386002, 4831838208⟩, 29, [], 29⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341386002 4831838208 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 145553 (mod 524288): B = 1341422866 (mod 4831838208), clock 29, endpoint 35852105 + 129140163 z. -/
def route836 : Chain :=
  ⟨⟨1341422866, 4831838208⟩, 29, [], 29⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341422866 4831838208 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 145591 (mod 524288): B = 1341773074 (mod 4831838208), clock 29, endpoint 35861465 + 129140163 z. -/
def route837 : Chain :=
  ⟨⟨1341773074, 4831838208⟩, 29, [], 29⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1341773074 4831838208 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 145695 (mod 524288): B = 1342731538 (mod 4831838208), clock 29, endpoint 11962361 + 43046721 z. -/
def route838 : Chain :=
  ⟨⟨1342731538, 4831838208⟩, 29, [], 29⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1342731538 4831838208 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 145844 (mod 524288): B = 1344104722 (mod 4831838208), clock 29, endpoint 323314040 + 1162261467 z. -/
def route839 : Chain :=
  ⟨⟨1344104722, 4831838208⟩, 29, [], 29⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344104722 4831838208 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 145915 (mod 524288): B = 1344759058 (mod 4831838208), clock 29, endpoint 11980424 + 43046721 z. -/
def route840 : Chain :=
  ⟨⟨1344759058, 4831838208⟩, 29, [], 29⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344759058 4831838208 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 146016 (mod 524288): B = 1345689874 (mod 4831838208), clock 29, endpoint 107898446 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨1345689874, 4831838208⟩, 29, [], 29⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345689874 4831838208 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 146130 (mod 524288): B = 1346740498 (mod 4831838208), clock 29, endpoint 107982686 + 387420489 z. -/
def route842 : Chain :=
  ⟨⟨1346740498, 4831838208⟩, 29, [], 29⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346740498 4831838208 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 146202 (mod 524288): B = 1347404050 (mod 4831838208), clock 29, endpoint 324107669 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨1347404050, 4831838208⟩, 29, [], 29⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347404050 4831838208 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 146229 (mod 524288): B = 1347652882 (mod 4831838208), clock 29, endpoint 324167528 + 1162261467 z. -/
def route844 : Chain :=
  ⟨⟨1347652882, 4831838208⟩, 29, [], 29⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347652882 4831838208 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 146286 (mod 524288): B = 1348178194 (mod 4831838208), clock 29, endpoint 36032654 + 129140163 z. -/
def route845 : Chain :=
  ⟨⟨1348178194, 4831838208⟩, 29, [], 29⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348178194 4831838208 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 146754 (mod 524288): B = 1352491282 (mod 4831838208), clock 29, endpoint 325331363 + 1162261467 z. -/
def route846 : Chain :=
  ⟨⟨1352491282, 4831838208⟩, 29, [], 29⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1352491282 4831838208 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 147092 (mod 524288): B = 1355606290 (mod 4831838208), clock 29, endpoint 978241961 + 3486784401 z. -/
def route847 : Chain :=
  ⟨⟨1355606290, 4831838208⟩, 29, [], 29⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1355606290 4831838208 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 147205 (mod 524288): B = 1356647698 (mod 4831838208), clock 29, endpoint 108777053 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨1356647698, 4831838208⟩, 29, [], 29⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356647698 4831838208 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 147233 (mod 524288): B = 1356905746 (mod 4831838208), clock 29, endpoint 326393228 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨1356905746, 4831838208⟩, 29, [], 29⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356905746 4831838208 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 147410 (mod 524288): B = 1358536978 (mod 4831838208), clock 29, endpoint 326785610 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨1358536978, 4831838208⟩, 29, [], 29⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358536978 4831838208 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 147456 (mod 524288): B = 1358960914 (mod 4831838208), clock 29, endpoint 36320843 + 129140163 z. -/
def route851 : Chain :=
  ⟨⟨1358960914, 4831838208⟩, 29, [], 29⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358960914 4831838208 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 147515 (mod 524288): B = 1359504658 (mod 4831838208), clock 29, endpoint 327018377 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨1359504658, 4831838208⟩, 29, [], 29⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1359504658 4831838208 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 147741 (mod 524288): B = 1361587474 (mod 4831838208), clock 29, endpoint 36391043 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨1361587474, 4831838208⟩, 29, [], 29⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1361587474 4831838208 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 147855 (mod 524288): B = 1362638098 (mod 4831838208), clock 29, endpoint 36419123 + 129140163 z. -/
def route854 : Chain :=
  ⟨⟨1362638098, 4831838208⟩, 29, [], 29⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362638098 4831838208 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 147995 (mod 524288): B = 1363928338 (mod 4831838208), clock 29, endpoint 109360820 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨1363928338, 4831838208⟩, 29, [], 29⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363928338 4831838208 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 148159 (mod 524288): B = 1365439762 (mod 4831838208), clock 29, endpoint 36494003 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨1365439762, 4831838208⟩, 29, [], 29⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365439762 4831838208 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 148314 (mod 524288): B = 1366868242 (mod 4831838208), clock 29, endpoint 328789631 + 1162261467 z. -/
def route857 : Chain :=
  ⟨⟨1366868242, 4831838208⟩, 29, [], 29⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366868242 4831838208 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 148328 (mod 524288): B = 1366997266 (mod 4831838208), clock 29, endpoint 109606889 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨1366997266, 4831838208⟩, 29, [], 29⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366997266 4831838208 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 148474 (mod 524288): B = 1368342802 (mod 4831838208), clock 29, endpoint 36571592 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨1368342802, 4831838208⟩, 29, [], 29⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368342802 4831838208 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 148645 (mod 524288): B = 1369918738 (mod 4831838208), clock 29, endpoint 36613712 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨1369918738, 4831838208⟩, 29, [], 29⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369918738 4831838208 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 148903 (mod 524288): B = 1372296466 (mod 4831838208), clock 29, endpoint 12225755 + 43046721 z. -/
def route861 : Chain :=
  ⟨⟨1372296466, 4831838208⟩, 29, [], 29⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1372296466 4831838208 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 149137 (mod 524288): B = 1374453010 (mod 4831838208), clock 29, endpoint 110204696 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨1374453010, 4831838208⟩, 29, [], 29⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374453010 4831838208 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 149393 (mod 524288): B = 1376812306 (mod 4831838208), clock 29, endpoint 110393867 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨1376812306, 4831838208⟩, 29, [], 29⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1376812306 4831838208 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 149482 (mod 524288): B = 1377632530 (mod 4831838208), clock 29, endpoint 12273293 + 43046721 z. -/
def route864 : Chain :=
  ⟨⟨1377632530, 4831838208⟩, 29, [], 29⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1377632530 4831838208 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 149653 (mod 524288): B = 1379208466 (mod 4831838208), clock 29, endpoint 12287333 + 43046721 z. -/
def route865 : Chain :=
  ⟨⟨1379208466, 4831838208⟩, 29, [], 29⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379208466 4831838208 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 149663 (mod 524288): B = 1379300626 (mod 4831838208), clock 29, endpoint 36864461 + 129140163 z. -/
def route866 : Chain :=
  ⟨⟨1379300626, 4831838208⟩, 29, [], 29⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379300626 4831838208 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 149746 (mod 524288): B = 1380065554 (mod 4831838208), clock 29, endpoint 110654714 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨1380065554, 4831838208⟩, 29, [], 29⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380065554 4831838208 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 149824 (mod 524288): B = 1380784402 (mod 4831838208), clock 29, endpoint 332137055 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨1380784402, 4831838208⟩, 29, [], 29⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380784402 4831838208 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 150088 (mod 524288): B = 1383217426 (mod 4831838208), clock 29, endpoint 110907434 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨1383217426, 4831838208⟩, 29, [], 29⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1383217426 4831838208 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 150160 (mod 524288): B = 1383880978 (mod 4831838208), clock 29, endpoint 332881913 + 1162261467 z. -/
def route870 : Chain :=
  ⟨⟨1383880978, 4831838208⟩, 29, [], 29⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1383880978 4831838208 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 150240 (mod 524288): B = 1384618258 (mod 4831838208), clock 29, endpoint 111019754 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨1384618258, 4831838208⟩, 29, [], 29⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1384618258 4831838208 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 150309 (mod 524288): B = 1385254162 (mod 4831838208), clock 29, endpoint 37023581 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨1385254162, 4831838208⟩, 29, [], 29⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385254162 4831838208 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 150345 (mod 524288): B = 1385585938 (mod 4831838208), clock 29, endpoint 111097343 + 387420489 z. -/
def route873 : Chain :=
  ⟨⟨1385585938, 4831838208⟩, 29, [], 29⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385585938 4831838208 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 151064 (mod 524288): B = 1392212242 (mod 4831838208), clock 29, endpoint 334885934 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨1392212242, 4831838208⟩, 29, [], 29⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392212242 4831838208 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 151335 (mod 524288): B = 1394709778 (mod 4831838208), clock 29, endpoint 37276301 + 129140163 z. -/
def route875 : Chain :=
  ⟨⟨1394709778, 4831838208⟩, 29, [], 29⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394709778 4831838208 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 151486 (mod 524288): B = 1396101394 (mod 4831838208), clock 29, endpoint 111940481 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨1396101394, 4831838208⟩, 29, [], 29⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1396101394 4831838208 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 151490 (mod 524288): B = 1396138258 (mod 4831838208), clock 29, endpoint 37314479 + 129140163 z. -/
def route877 : Chain :=
  ⟨⟨1396138258, 4831838208⟩, 29, [], 29⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1396138258 4831838208 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 151673 (mod 524288): B = 1397824786 (mod 4831838208), clock 29, endpoint 336235988 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨1397824786, 4831838208⟩, 29, [], 29⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1397824786 4831838208 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 152025 (mod 524288): B = 1401068818 (mod 4831838208), clock 29, endpoint 337016315 + 1162261467 z. -/
def route879 : Chain :=
  ⟨⟨1401068818, 4831838208⟩, 29, [], 29⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401068818 4831838208 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 152134 (mod 524288): B = 1402073362 (mod 4831838208), clock 29, endpoint 112419317 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨1402073362, 4831838208⟩, 29, [], 29⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1402073362 4831838208 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 152288 (mod 524288): B = 1403492626 (mod 4831838208), clock 29, endpoint 37511039 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨1403492626, 4831838208⟩, 29, [], 29⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1403492626 4831838208 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 152495 (mod 524288): B = 1405400338 (mod 4831838208), clock 29, endpoint 12520676 + 43046721 z. -/
def route882 : Chain :=
  ⟨⟨1405400338, 4831838208⟩, 29, [], 29⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405400338 4831838208 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 152818 (mod 524288): B = 1408377106 (mod 4831838208), clock 29, endpoint 338774267 + 1162261467 z. -/
def route883 : Chain :=
  ⟨⟨1408377106, 4831838208⟩, 29, [], 29⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1408377106 4831838208 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 152914 (mod 524288): B = 1409261842 (mod 4831838208), clock 29, endpoint 112995695 + 387420489 z. -/
def route884 : Chain :=
  ⟨⟨1409261842, 4831838208⟩, 29, [], 29⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1409261842 4831838208 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 153000 (mod 524288): B = 1410054418 (mod 4831838208), clock 29, endpoint 113059244 + 387420489 z. -/
def route885 : Chain :=
  ⟨⟨1410054418, 4831838208⟩, 29, [], 29⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410054418 4831838208 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 153114 (mod 524288): B = 1411105042 (mod 4831838208), clock 29, endpoint 113143484 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨1411105042, 4831838208⟩, 29, [], 29⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1411105042 4831838208 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 153414 (mod 524288): B = 1413869842 (mod 4831838208), clock 29, endpoint 340095503 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨1413869842, 4831838208⟩, 29, [], 29⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1413869842 4831838208 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 153461 (mod 524288): B = 1414302994 (mod 4831838208), clock 29, endpoint 340199696 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨1414302994, 4831838208⟩, 29, [], 29⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414302994 4831838208 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 153465 (mod 524288): B = 1414339858 (mod 4831838208), clock 29, endpoint 340208561 + 1162261467 z. -/
def route889 : Chain :=
  ⟨⟨1414339858, 4831838208⟩, 29, [], 29⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1414339858 4831838208 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 153817 (mod 524288): B = 1417583890 (mod 4831838208), clock 29, endpoint 340988888 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨1417583890, 4831838208⟩, 29, [], 29⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417583890 4831838208 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 154259 (mod 524288): B = 1421657362 (mod 4831838208), clock 29, endpoint 37996526 + 129140163 z. -/
def route891 : Chain :=
  ⟨⟨1421657362, 4831838208⟩, 29, [], 29⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1421657362 4831838208 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 154365 (mod 524288): B = 1422634258 (mod 4831838208), clock 29, endpoint 3079833455 + 10460353203 z. -/
def route892 : Chain :=
  ⟨⟨1422634258, 4831838208⟩, 29, [], 29⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1422634258 4831838208 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 154408 (mod 524288): B = 1423030546 (mod 4831838208), clock 29, endpoint 114099680 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨1423030546, 4831838208⟩, 29, [], 29⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423030546 4831838208 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 154950 (mod 524288): B = 1428025618 (mod 4831838208), clock 29, endpoint 114500189 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨1428025618, 4831838208⟩, 29, [], 29⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428025618 4831838208 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 155226 (mod 524288): B = 1430569234 (mod 4831838208), clock 29, endpoint 114704138 + 387420489 z. -/
def route895 : Chain :=
  ⟨⟨1430569234, 4831838208⟩, 29, [], 29⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1430569234 4831838208 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 155374 (mod 524288): B = 1431933202 (mod 4831838208), clock 29, endpoint 344440505 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨1431933202, 4831838208⟩, 29, [], 29⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1431933202 4831838208 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 155796 (mod 524288): B = 1435822354 (mod 4831838208), clock 29, endpoint 345376010 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨1435822354, 4831838208⟩, 29, [], 29⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435822354 4831838208 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 156035 (mod 524288): B = 1438024978 (mod 4831838208), clock 29, endpoint 115301945 + 387420489 z. -/
def route898 : Chain :=
  ⟨⟨1438024978, 4831838208⟩, 29, [], 29⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438024978 4831838208 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 156097 (mod 524288): B = 1438596370 (mod 4831838208), clock 29, endpoint 346043279 + 1162261467 z. -/
def route899 : Chain :=
  ⟨⟨1438596370, 4831838208⟩, 29, [], 29⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438596370 4831838208 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 156186 (mod 524288): B = 1439416594 (mod 4831838208), clock 29, endpoint 346240577 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨1439416594, 4831838208⟩, 29, [], 29⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1439416594 4831838208 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 156230 (mod 524288): B = 1439822098 (mod 4831838208), clock 29, endpoint 346338119 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨1439822098, 4831838208⟩, 29, [], 29⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1439822098 4831838208 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 156561 (mod 524288): B = 1442872594 (mod 4831838208), clock 29, endpoint 38563544 + 129140163 z. -/
def route902 : Chain :=
  ⟨⟨1442872594, 4831838208⟩, 29, [], 29⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1442872594 4831838208 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 156645 (mod 524288): B = 1443646738 (mod 4831838208), clock 29, endpoint 38584235 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨1443646738, 4831838208⟩, 29, [], 29⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443646738 4831838208 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 157126 (mod 524288): B = 1448079634 (mod 4831838208), clock 29, endpoint 116108135 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨1448079634, 4831838208⟩, 29, [], 29⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448079634 4831838208 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 157510 (mod 524288): B = 1451618578 (mod 4831838208), clock 29, endpoint 1047527012 + 3486784401 z. -/
def route905 : Chain :=
  ⟨⟨1451618578, 4831838208⟩, 29, [], 29⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451618578 4831838208 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 157518 (mod 524288): B = 1451692306 (mod 4831838208), clock 29, endpoint 349193405 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨1451692306, 4831838208⟩, 29, [], 29⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1451692306 4831838208 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 157947 (mod 524288): B = 1455645970 (mod 4831838208), clock 29, endpoint 116714810 + 387420489 z. -/
def route907 : Chain :=
  ⟨⟨1455645970, 4831838208⟩, 29, [], 29⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455645970 4831838208 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 158061 (mod 524288): B = 1456696594 (mod 4831838208), clock 29, endpoint 116799050 + 387420489 z. -/
def route908 : Chain :=
  ⟨⟨1456696594, 4831838208⟩, 29, [], 29⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1456696594 4831838208 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 158111 (mod 524288): B = 1457157394 (mod 4831838208), clock 29, endpoint 38945333 + 129140163 z. -/
def route909 : Chain :=
  ⟨⟨1457157394, 4831838208⟩, 29, [], 29⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457157394 4831838208 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 158276 (mod 524288): B = 1458678034 (mod 4831838208), clock 29, endpoint 350873768 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨1458678034, 4831838208⟩, 29, [], 29⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458678034 4831838208 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 158315 (mod 524288): B = 1459037458 (mod 4831838208), clock 29, endpoint 116986742 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨1459037458, 4831838208⟩, 29, [], 29⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459037458 4831838208 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 158383 (mod 524288): B = 1459664146 (mod 4831838208), clock 29, endpoint 13004111 + 43046721 z. -/
def route912 : Chain :=
  ⟨⟨1459664146, 4831838208⟩, 29, [], 29⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459664146 4831838208 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 158490 (mod 524288): B = 1460650258 (mod 4831838208), clock 29, endpoint 1054044515 + 3486784401 z. -/
def route913 : Chain :=
  ⟨⟨1460650258, 4831838208⟩, 29, [], 29⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460650258 4831838208 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 158879 (mod 524288): B = 1464235282 (mod 4831838208), clock 29, endpoint 117403508 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨1464235282, 4831838208⟩, 29, [], 29⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464235282 4831838208 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 159216 (mod 524288): B = 1467341074 (mod 4831838208), clock 29, endpoint 39217511 + 129140163 z. -/
def route915 : Chain :=
  ⟨⟨1467341074, 4831838208⟩, 29, [], 29⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467341074 4831838208 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 159357 (mod 524288): B = 1468640530 (mod 4831838208), clock 29, endpoint 39252242 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨1468640530, 4831838208⟩, 29, [], 29⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468640530 4831838208 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 159573 (mod 524288): B = 1470631186 (mod 4831838208), clock 29, endpoint 117916337 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨1470631186, 4831838208⟩, 29, [], 29⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1470631186 4831838208 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 160143 (mod 524288): B = 1475884306 (mod 4831838208), clock 29, endpoint 118337537 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨1475884306, 4831838208⟩, 29, [], 29⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475884306 4831838208 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 160177 (mod 524288): B = 1476197650 (mod 4831838208), clock 29, endpoint 39454220 + 129140163 z. -/
def route919 : Chain :=
  ⟨⟨1476197650, 4831838208⟩, 29, [], 29⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476197650 4831838208 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 160234 (mod 524288): B = 1476722962 (mod 4831838208), clock 29, endpoint 39468260 + 129140163 z. -/
def route920 : Chain :=
  ⟨⟨1476722962, 4831838208⟩, 29, [], 29⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1476722962 4831838208 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 160274 (mod 524288): B = 1477091602 (mod 4831838208), clock 29, endpoint 355303010 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨1477091602, 4831838208⟩, 29, [], 29⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477091602 4831838208 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 160288 (mod 524288): B = 1477220626 (mod 4831838208), clock 29, endpoint 118444682 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨1477220626, 4831838208⟩, 29, [], 29⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477220626 4831838208 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 160294 (mod 524288): B = 1477275922 (mod 4831838208), clock 29, endpoint 118449116 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨1477275922, 4831838208⟩, 29, [], 29⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477275922 4831838208 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 160481 (mod 524288): B = 1478999314 (mod 4831838208), clock 29, endpoint 39529100 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨1478999314, 4831838208⟩, 29, [], 29⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1478999314 4831838208 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 160519 (mod 524288): B = 1479349522 (mod 4831838208), clock 29, endpoint 39538460 + 129140163 z. -/
def route925 : Chain :=
  ⟨⟨1479349522, 4831838208⟩, 29, [], 29⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1479349522 4831838208 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 160843 (mod 524288): B = 1482335506 (mod 4831838208), clock 29, endpoint 13206089 + 43046721 z. -/
def route926 : Chain :=
  ⟨⟨1482335506, 4831838208⟩, 29, [], 29⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1482335506 4831838208 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 160935 (mod 524288): B = 1483183378 (mod 4831838208), clock 29, endpoint 4404548 + 14348907 z. -/
def route927 : Chain :=
  ⟨⟨1483183378, 4831838208⟩, 29, [], 29⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483183378 4831838208 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 161001 (mod 524288): B = 1483791634 (mod 4831838208), clock 29, endpoint 118971551 + 387420489 z. -/
def route928 : Chain :=
  ⟨⟨1483791634, 4831838208⟩, 29, [], 29⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483791634 4831838208 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 161049 (mod 524288): B = 1484234002 (mod 4831838208), clock 29, endpoint 119007020 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨1484234002, 4831838208⟩, 29, [], 29⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484234002 4831838208 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 161095 (mod 524288): B = 1484657938 (mod 4831838208), clock 29, endpoint 13226780 + 43046721 z. -/
def route930 : Chain :=
  ⟨⟨1484657938, 4831838208⟩, 29, [], 29⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484657938 4831838208 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 161506 (mod 524288): B = 1488445714 (mod 4831838208), clock 29, endpoint 1074102464 + 3486784401 z. -/
def route931 : Chain :=
  ⟨⟨1488445714, 4831838208⟩, 29, [], 29⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1488445714 4831838208 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 161591 (mod 524288): B = 1489229074 (mod 4831838208), clock 29, endpoint 119407529 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨1489229074, 4831838208⟩, 29, [], 29⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1489229074 4831838208 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 161765 (mod 524288): B = 1490832658 (mod 4831838208), clock 29, endpoint 39845369 + 129140163 z. -/
def route933 : Chain :=
  ⟨⟨1490832658, 4831838208⟩, 29, [], 29⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490832658 4831838208 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 161882 (mod 524288): B = 1491910930 (mod 4831838208), clock 29, endpoint 3229809167 + 10460353203 z. -/
def route934 : Chain :=
  ⟨⟨1491910930, 4831838208⟩, 29, [], 29⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1491910930 4831838208 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 162105 (mod 524288): B = 1493966098 (mod 4831838208), clock 29, endpoint 119787347 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨1493966098, 4831838208⟩, 29, [], 29⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493966098 4831838208 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 162114 (mod 524288): B = 1494049042 (mod 4831838208), clock 29, endpoint 119793998 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨1494049042, 4831838208⟩, 29, [], 29⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494049042 4831838208 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 162372 (mod 524288): B = 1496426770 (mod 4831838208), clock 29, endpoint 1079861807 + 3486784401 z. -/
def route937 : Chain :=
  ⟨⟨1496426770, 4831838208⟩, 29, [], 29⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496426770 4831838208 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 162384 (mod 524288): B = 1496537362 (mod 4831838208), clock 29, endpoint 39997838 + 129140163 z. -/
def route938 : Chain :=
  ⟨⟨1496537362, 4831838208⟩, 29, [], 29⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496537362 4831838208 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 162498 (mod 524288): B = 1497587986 (mod 4831838208), clock 29, endpoint 40025918 + 129140163 z. -/
def route939 : Chain :=
  ⟨⟨1497587986, 4831838208⟩, 29, [], 29⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1497587986 4831838208 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 162562 (mod 524288): B = 1498177810 (mod 4831838208), clock 29, endpoint 1081125407 + 3486784401 z. -/
def route940 : Chain :=
  ⟨⟨1498177810, 4831838208⟩, 29, [], 29⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1498177810 4831838208 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 162822 (mod 524288): B = 1500573970 (mod 4831838208), clock 29, endpoint 13368575 + 43046721 z. -/
def route941 : Chain :=
  ⟨⟨1500573970, 4831838208⟩, 29, [], 29⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500573970 4831838208 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 162879 (mod 524288): B = 1501099282 (mod 4831838208), clock 29, endpoint 13373255 + 43046721 z. -/
def route942 : Chain :=
  ⟨⟨1501099282, 4831838208⟩, 29, [], 29⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1501099282 4831838208 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 162999 (mod 524288): B = 1502205202 (mod 4831838208), clock 29, endpoint 120447965 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨1502205202, 4831838208⟩, 29, [], 29⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502205202 4831838208 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 163252 (mod 524288): B = 1504536850 (mod 4831838208), clock 29, endpoint 361904753 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨1504536850, 4831838208⟩, 29, [], 29⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504536850 4831838208 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 163429 (mod 524288): B = 1506168082 (mod 4831838208), clock 29, endpoint 40255238 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨1506168082, 4831838208⟩, 29, [], 29⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1506168082 4831838208 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 163998 (mod 524288): B = 1511411986 (mod 4831838208), clock 29, endpoint 121186172 + 387420489 z. -/
def route946 : Chain :=
  ⟨⟨1511411986, 4831838208⟩, 29, [], 29⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1511411986 4831838208 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 164065 (mod 524288): B = 1512029458 (mod 4831838208), clock 29, endpoint 121235681 + 387420489 z. -/
def route947 : Chain :=
  ⟨⟨1512029458, 4831838208⟩, 29, [], 29⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512029458 4831838208 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 164119 (mod 524288): B = 1512527122 (mod 4831838208), clock 29, endpoint 121275584 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨1512527122, 4831838208⟩, 29, [], 29⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512527122 4831838208 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 164321 (mod 524288): B = 1514388754 (mod 4831838208), clock 29, endpoint 121424852 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨1514388754, 4831838208⟩, 29, [], 29⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514388754 4831838208 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 165088 (mod 524288): B = 1521457426 (mod 4831838208), clock 29, endpoint 365974868 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨1521457426, 4831838208⟩, 29, [], 29⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521457426 4831838208 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 165202 (mod 524288): B = 1522508050 (mod 4831838208), clock 29, endpoint 366227588 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨1522508050, 4831838208⟩, 29, [], 29⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522508050 4831838208 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 165288 (mod 524288): B = 1523300626 (mod 4831838208), clock 29, endpoint 366418235 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨1523300626, 4831838208⟩, 29, [], 29⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523300626 4831838208 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 165378 (mod 524288): B = 1524130066 (mod 4831838208), clock 29, endpoint 122205917 + 387420489 z. -/
def route953 : Chain :=
  ⟨⟨1524130066, 4831838208⟩, 29, [], 29⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524130066 4831838208 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 165506 (mod 524288): B = 1525309714 (mod 4831838208), clock 29, endpoint 366901508 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨1525309714, 4831838208⟩, 29, [], 29⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525309714 4831838208 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 165897 (mod 524288): B = 1528913170 (mod 4831838208), clock 29, endpoint 3309914603 + 10460353203 z. -/
def route955 : Chain :=
  ⟨⟨1528913170, 4831838208⟩, 29, [], 29⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528913170 4831838208 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 166342 (mod 524288): B = 1533014290 (mod 4831838208), clock 29, endpoint 40972754 + 129140163 z. -/
def route956 : Chain :=
  ⟨⟨1533014290, 4831838208⟩, 29, [], 29⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1533014290 4831838208 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 167208 (mod 524288): B = 1540995346 (mod 4831838208), clock 29, endpoint 41186063 + 129140163 z. -/
def route957 : Chain :=
  ⟨⟨1540995346, 4831838208⟩, 29, [], 29⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540995346 4831838208 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 167348 (mod 524288): B = 1542285586 (mod 4831838208), clock 29, endpoint 1112954762 + 3486784401 z. -/
def route958 : Chain :=
  ⟨⟨1542285586, 4831838208⟩, 29, [], 29⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542285586 4831838208 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 167493 (mod 524288): B = 1543621906 (mod 4831838208), clock 29, endpoint 41256263 + 129140163 z. -/
def route959 : Chain :=
  ⟨⟨1543621906, 4831838208⟩, 29, [], 29⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543621906 4831838208 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 167531 (mod 524288): B = 1543972114 (mod 4831838208), clock 29, endpoint 41265623 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨1543972114, 4831838208⟩, 29, [], 29⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543972114 4831838208 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 167861 (mod 524288): B = 1547013394 (mod 4831838208), clock 29, endpoint 124040720 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨1547013394, 4831838208⟩, 29, [], 29⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1547013394 4831838208 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 167986 (mod 524288): B = 1548165394 (mod 4831838208), clock 29, endpoint 372399263 + 1162261467 z. -/
def route962 : Chain :=
  ⟨⟨1548165394, 4831838208⟩, 29, [], 29⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1548165394 4831838208 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 168127 (mod 524288): B = 1549464850 (mod 4831838208), clock 29, endpoint 124237280 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨1549464850, 4831838208⟩, 29, [], 29⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1549464850 4831838208 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 168323 (mod 524288): B = 1551271186 (mod 4831838208), clock 29, endpoint 373146338 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨1551271186, 4831838208⟩, 29, [], 29⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1551271186 4831838208 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 168412 (mod 524288): B = 1552091410 (mod 4831838208), clock 29, endpoint 373343636 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨1552091410, 4831838208⟩, 29, [], 29⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552091410 4831838208 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 168413 (mod 524288): B = 1552100626 (mod 4831838208), clock 29, endpoint 41482874 + 129140163 z. -/
def route966 : Chain :=
  ⟨⟨1552100626, 4831838208⟩, 29, [], 29⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552100626 4831838208 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 168425 (mod 524288): B = 1552211218 (mod 4831838208), clock 29, endpoint 13828610 + 43046721 z. -/
def route967 : Chain :=
  ⟨⟨1552211218, 4831838208⟩, 29, [], 29⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552211218 4831838208 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 168816 (mod 524288): B = 1555814674 (mod 4831838208), clock 29, endpoint 13860713 + 43046721 z. -/
def route968 : Chain :=
  ⟨⟨1555814674, 4831838208⟩, 29, [], 29⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1555814674 4831838208 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 168932 (mod 524288): B = 1556883730 (mod 4831838208), clock 29, endpoint 374496392 + 1162261467 z. -/
def route969 : Chain :=
  ⟨⟨1556883730, 4831838208⟩, 29, [], 29⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556883730 4831838208 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 169168 (mod 524288): B = 1559058706 (mod 4831838208), clock 29, endpoint 41668841 + 129140163 z. -/
def route970 : Chain :=
  ⟨⟨1559058706, 4831838208⟩, 29, [], 29⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559058706 4831838208 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 169431 (mod 524288): B = 1561482514 (mod 4831838208), clock 29, endpoint 125200865 + 387420489 z. -/
def route971 : Chain :=
  ⟨⟨1561482514, 4831838208⟩, 29, [], 29⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1561482514 4831838208 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 169525 (mod 524288): B = 1562348818 (mod 4831838208), clock 29, endpoint 125270327 + 387420489 z. -/
def route972 : Chain :=
  ⟨⟨1562348818, 4831838208⟩, 29, [], 29⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562348818 4831838208 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 170002 (mod 524288): B = 1566744850 (mod 4831838208), clock 29, endpoint 125622803 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨1566744850, 4831838208⟩, 29, [], 29⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1566744850 4831838208 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 170226 (mod 524288): B = 1568809234 (mod 4831838208), clock 29, endpoint 377364980 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨1568809234, 4831838208⟩, 29, [], 29⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568809234 4831838208 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 170539 (mod 524288): B = 1571693842 (mod 4831838208), clock 29, endpoint 378058853 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨1571693842, 4831838208⟩, 29, [], 29⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1571693842 4831838208 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 170820 (mod 524288): B = 1574283538 (mod 4831838208), clock 29, endpoint 126227261 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨1574283538, 4831838208⟩, 29, [], 29⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574283538 4831838208 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 170896 (mod 524288): B = 1574983954 (mod 4831838208), clock 29, endpoint 126283421 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨1574983954, 4831838208⟩, 29, [], 29⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574983954 4831838208 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 171001 (mod 524288): B = 1575951634 (mod 4831838208), clock 29, endpoint 126361010 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨1575951634, 4831838208⟩, 29, [], 29⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575951634 4831838208 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 171025 (mod 524288): B = 1576172818 (mod 4831838208), clock 29, endpoint 379136234 + 1162261467 z. -/
def route979 : Chain :=
  ⟨⟨1576172818, 4831838208⟩, 29, [], 29⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576172818 4831838208 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 171352 (mod 524288): B = 1579186450 (mod 4831838208), clock 29, endpoint 379861139 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨1579186450, 4831838208⟩, 29, [], 29⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579186450 4831838208 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 171489 (mod 524288): B = 1580449042 (mod 4831838208), clock 29, endpoint 42240539 + 129140163 z. -/
def route981 : Chain :=
  ⟨⟨1580449042, 4831838208⟩, 29, [], 29⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580449042 4831838208 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 171962 (mod 524288): B = 1584808210 (mod 4831838208), clock 29, endpoint 127071137 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨1584808210, 4831838208⟩, 29, [], 29⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1584808210 4831838208 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 172279 (mod 524288): B = 1587729682 (mod 4831838208), clock 29, endpoint 42435128 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨1587729682, 4831838208⟩, 29, [], 29⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1587729682 4831838208 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 172942 (mod 524288): B = 1593839890 (mod 4831838208), clock 29, endpoint 127795304 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨1593839890, 4831838208⟩, 29, [], 29⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593839890 4831838208 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 173075 (mod 524288): B = 1595065618 (mod 4831838208), clock 29, endpoint 127893584 + 387420489 z. -/
def route985 : Chain :=
  ⟨⟨1595065618, 4831838208⟩, 29, [], 29⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1595065618 4831838208 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 173204 (mod 524288): B = 1596254482 (mod 4831838208), clock 29, endpoint 383966723 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨1596254482, 4831838208⟩, 29, [], 29⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1596254482 4831838208 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 173294 (mod 524288): B = 1597083922 (mod 4831838208), clock 29, endpoint 128055413 + 387420489 z. -/
def route987 : Chain :=
  ⟨⟨1597083922, 4831838208⟩, 29, [], 29⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597083922 4831838208 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 173354 (mod 524288): B = 1597636882 (mod 4831838208), clock 29, endpoint 42699917 + 129140163 z. -/
def route988 : Chain :=
  ⟨⟨1597636882, 4831838208⟩, 29, [], 29⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1597636882 4831838208 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 173422 (mod 524288): B = 1598263570 (mod 4831838208), clock 29, endpoint 384449996 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨1598263570, 4831838208⟩, 29, [], 29⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1598263570 4831838208 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 173525 (mod 524288): B = 1599212818 (mod 4831838208), clock 29, endpoint 42742037 + 129140163 z. -/
def route990 : Chain :=
  ⟨⟨1599212818, 4831838208⟩, 29, [], 29⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1599212818 4831838208 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 173721 (mod 524288): B = 1601019154 (mod 4831838208), clock 29, endpoint 385112828 + 1162261467 z. -/
def route991 : Chain :=
  ⟨⟨1601019154, 4831838208⟩, 29, [], 29⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1601019154 4831838208 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 173743 (mod 524288): B = 1601221906 (mod 4831838208), clock 29, endpoint 14265245 + 43046721 z. -/
def route992 : Chain :=
  ⟨⟨1601221906, 4831838208⟩, 29, [], 29⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1601221906 4831838208 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 173798 (mod 524288): B = 1601728786 (mod 4831838208), clock 29, endpoint 128427842 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨1601728786, 4831838208⟩, 29, [], 29⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1601728786 4831838208 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 173963 (mod 524288): B = 1603249426 (mod 4831838208), clock 29, endpoint 14283308 + 43046721 z. -/
def route994 : Chain :=
  ⟨⟨1603249426, 4831838208⟩, 29, [], 29⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603249426 4831838208 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 174017 (mod 524288): B = 1603747090 (mod 4831838208), clock 29, endpoint 128589671 + 387420489 z. -/
def route995 : Chain :=
  ⟨⟨1603747090, 4831838208⟩, 29, [], 29⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603747090 4831838208 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 174033 (mod 524288): B = 1603894546 (mod 4831838208), clock 29, endpoint 128601494 + 387420489 z. -/
def route996 : Chain :=
  ⟨⟨1603894546, 4831838208⟩, 29, [], 29⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603894546 4831838208 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 174045 (mod 524288): B = 1604005138 (mod 4831838208), clock 29, endpoint 1157493260 + 3486784401 z. -/
def route997 : Chain :=
  ⟨⟨1604005138, 4831838208⟩, 29, [], 29⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604005138 4831838208 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 174057 (mod 524288): B = 1604115730 (mod 4831838208), clock 29, endpoint 42873077 + 129140163 z. -/
def route998 : Chain :=
  ⟨⟨1604115730, 4831838208⟩, 29, [], 29⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604115730 4831838208 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 174074 (mod 524288): B = 1604272402 (mod 4831838208), clock 29, endpoint 128631791 + 387420489 z. -/
def route999 : Chain :=
  ⟨⟨1604272402, 4831838208⟩, 29, [], 29⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604272402 4831838208 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 174854 (mod 524288): B = 1611460882 (mod 4831838208), clock 29, endpoint 129208169 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨1611460882, 4831838208⟩, 29, [], 29⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611460882 4831838208 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 174969 (mod 524288): B = 1612520722 (mod 4831838208), clock 29, endpoint 1163638325 + 3486784401 z. -/
def route1001 : Chain :=
  ⟨⟨1612520722, 4831838208⟩, 29, [], 29⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612520722 4831838208 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 175021 (mod 524288): B = 1612999954 (mod 4831838208), clock 29, endpoint 387994718 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨1612999954, 4831838208⟩, 29, [], 29⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612999954 4831838208 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 175040 (mod 524288): B = 1613175058 (mod 4831838208), clock 29, endpoint 388036838 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨1613175058, 4831838208⟩, 29, [], 29⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1613175058 4831838208 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 175168 (mod 524288): B = 1614354706 (mod 4831838208), clock 29, endpoint 129440198 + 387420489 z. -/
def route1004 : Chain :=
  ⟨⟨1614354706, 4831838208⟩, 29, [], 29⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614354706 4831838208 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 175405 (mod 524288): B = 1616538898 (mod 4831838208), clock 29, endpoint 129615329 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨1616538898, 4831838208⟩, 29, [], 29⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616538898 4831838208 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 175796 (mod 524288): B = 1620142354 (mod 4831838208), clock 29, endpoint 129904256 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨1620142354, 4831838208⟩, 29, [], 29⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620142354 4831838208 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 175872 (mod 524288): B = 1620842770 (mod 4831838208), clock 29, endpoint 129960416 + 387420489 z. -/
def route1007 : Chain :=
  ⟨⟨1620842770, 4831838208⟩, 29, [], 29⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1620842770 4831838208 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 175944 (mod 524288): B = 1621506322 (mod 4831838208), clock 29, endpoint 390040859 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨1621506322, 4831838208⟩, 29, [], 29⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621506322 4831838208 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 175977 (mod 524288): B = 1621810450 (mod 4831838208), clock 29, endpoint 130038005 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨1621810450, 4831838208⟩, 29, [], 29⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621810450 4831838208 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 176519 (mod 524288): B = 1626805522 (mod 4831838208), clock 29, endpoint 130438514 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨1626805522, 4831838208⟩, 29, [], 29⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1626805522 4831838208 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 176693 (mod 524288): B = 1628409106 (mod 4831838208), clock 29, endpoint 43522364 + 129140163 z. -/
def route1011 : Chain :=
  ⟨⟨1628409106, 4831838208⟩, 29, [], 29⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1628409106 4831838208 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 177090 (mod 524288): B = 1632067858 (mod 4831838208), clock 29, endpoint 130860452 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨1632067858, 4831838208⟩, 29, [], 29⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1632067858 4831838208 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 177300 (mod 524288): B = 1634003218 (mod 4831838208), clock 29, endpoint 1179140672 + 3486784401 z. -/
def route1013 : Chain :=
  ⟨⟨1634003218, 4831838208⟩, 29, [], 29⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634003218 4831838208 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 177312 (mod 524288): B = 1634113810 (mod 4831838208), clock 29, endpoint 43674833 + 129140163 z. -/
def route1014 : Chain :=
  ⟨⟨1634113810, 4831838208⟩, 29, [], 29⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1634113810 4831838208 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 177938 (mod 524288): B = 1639883026 (mod 4831838208), clock 29, endpoint 394461233 + 1162261467 z. -/
def route1015 : Chain :=
  ⟨⟨1639883026, 4831838208⟩, 29, [], 29⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1639883026 4831838208 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 177965 (mod 524288): B = 1640131858 (mod 4831838208), clock 29, endpoint 131507030 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨1640131858, 4831838208⟩, 29, [], 29⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1640131858 4831838208 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 178170 (mod 524288): B = 1642021138 (mod 4831838208), clock 29, endpoint 394975541 + 1162261467 z. -/
def route1017 : Chain :=
  ⟨⟨1642021138, 4831838208⟩, 29, [], 29⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642021138 4831838208 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 178178 (mod 524288): B = 1642094866 (mod 4831838208), clock 29, endpoint 43888142 + 129140163 z. -/
def route1018 : Chain :=
  ⟨⟨1642094866, 4831838208⟩, 29, [], 29⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642094866 4831838208 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 178451 (mod 524288): B = 1644610834 (mod 4831838208), clock 29, endpoint 1186795415 + 3486784401 z. -/
def route1019 : Chain :=
  ⟨⟨1644610834, 4831838208⟩, 29, [], 29⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1644610834 4831838208 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 179160 (mod 524288): B = 1651144978 (mod 4831838208), clock 29, endpoint 397170209 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨1651144978, 4831838208⟩, 29, [], 29⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651144978 4831838208 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 179245 (mod 524288): B = 1651928338 (mod 4831838208), clock 29, endpoint 397358642 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨1651928338, 4831838208⟩, 29, [], 29⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651928338 4831838208 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 179290 (mod 524288): B = 1652343058 (mod 4831838208), clock 29, endpoint 397458398 + 1162261467 z. -/
def route1022 : Chain :=
  ⟨⟨1652343058, 4831838208⟩, 29, [], 29⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1652343058 4831838208 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 179944 (mod 524288): B = 1658370322 (mod 4831838208), clock 29, endpoint 132969404 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨1658370322, 4831838208⟩, 29, [], 29⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1658370322 4831838208 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 180149 (mod 524288): B = 1660259602 (mod 4831838208), clock 29, endpoint 399362663 + 1162261467 z. -/
def route1024 : Chain :=
  ⟨⟨1660259602, 4831838208⟩, 29, [], 29⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1660259602 4831838208 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 180267 (mod 524288): B = 1661347090 (mod 4831838208), clock 29, endpoint 133208084 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨1661347090, 4831838208⟩, 29, [], 29⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1661347090 4831838208 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 180338 (mod 524288): B = 1662001426 (mod 4831838208), clock 29, endpoint 1199344931 + 3486784401 z. -/
def route1026 : Chain :=
  ⟨⟨1662001426, 4831838208⟩, 29, [], 29⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662001426 4831838208 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 180393 (mod 524288): B = 1662508306 (mod 4831838208), clock 29, endpoint 44433731 + 129140163 z. -/
def route1027 : Chain :=
  ⟨⟨1662508306, 4831838208⟩, 29, [], 29⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662508306 4831838208 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 180715 (mod 524288): B = 1665475858 (mod 4831838208), clock 29, endpoint 1201852181 + 3486784401 z. -/
def route1028 : Chain :=
  ⟨⟨1665475858, 4831838208⟩, 29, [], 29⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665475858 4831838208 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 180885 (mod 524288): B = 1667042578 (mod 4831838208), clock 29, endpoint 14851640 + 43046721 z. -/
def route1029 : Chain :=
  ⟨⟨1667042578, 4831838208⟩, 29, [], 29⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667042578 4831838208 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 180958 (mod 524288): B = 1667715346 (mod 4831838208), clock 29, endpoint 401156084 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨1667715346, 4831838208⟩, 29, [], 29⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667715346 4831838208 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 181105 (mod 524288): B = 1669070098 (mod 4831838208), clock 29, endpoint 14869703 + 43046721 z. -/
def route1031 : Chain :=
  ⟨⟨1669070098, 4831838208⟩, 29, [], 29⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669070098 4831838208 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 181342 (mod 524288): B = 1671254290 (mod 4831838208), clock 29, endpoint 134002451 + 387420489 z. -/
def route1032 : Chain :=
  ⟨⟨1671254290, 4831838208⟩, 29, [], 29⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1671254290 4831838208 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 181381 (mod 524288): B = 1671613714 (mod 4831838208), clock 29, endpoint 134031269 + 387420489 z. -/
def route1033 : Chain :=
  ⟨⟨1671613714, 4831838208⟩, 29, [], 29⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1671613714 4831838208 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 181866 (mod 524288): B = 1676083474 (mod 4831838208), clock 29, endpoint 134389658 + 387420489 z. -/
def route1034 : Chain :=
  ⟨⟨1676083474, 4831838208⟩, 29, [], 29⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676083474 4831838208 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 181879 (mod 524288): B = 1676203282 (mod 4831838208), clock 29, endpoint 14933252 + 43046721 z. -/
def route1035 : Chain :=
  ⟨⟨1676203282, 4831838208⟩, 29, [], 29⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676203282 4831838208 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 181914 (mod 524288): B = 1676525842 (mod 4831838208), clock 29, endpoint 134425127 + 387420489 z. -/
def route1036 : Chain :=
  ⟨⟨1676525842, 4831838208⟩, 29, [], 29⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676525842 4831838208 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 181933 (mod 524288): B = 1676700946 (mod 4831838208), clock 29, endpoint 134439167 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨1676700946, 4831838208⟩, 29, [], 29⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676700946 4831838208 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 181938 (mod 524288): B = 1676747026 (mod 4831838208), clock 29, endpoint 403328585 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨1676747026, 4831838208⟩, 29, [], 29⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676747026 4831838208 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 182137 (mod 524288): B = 1678581010 (mod 4831838208), clock 29, endpoint 403769735 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨1678581010, 4831838208⟩, 29, [], 29⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678581010 4831838208 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 182144 (mod 524288): B = 1678645522 (mod 4831838208), clock 29, endpoint 44865029 + 129140163 z. -/
def route1040 : Chain :=
  ⟨⟨1678645522, 4831838208⟩, 29, [], 29⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678645522 4831838208 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 182345 (mod 524288): B = 1680497938 (mod 4831838208), clock 29, endpoint 44914538 + 129140163 z. -/
def route1041 : Chain :=
  ⟨⟨1680497938, 4831838208⟩, 29, [], 29⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680497938 4831838208 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 182351 (mod 524288): B = 1680553234 (mod 4831838208), clock 29, endpoint 14972006 + 43046721 z. -/
def route1042 : Chain :=
  ⟨⟨1680553234, 4831838208⟩, 29, [], 29⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680553234 4831838208 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 182413 (mod 524288): B = 1681124626 (mod 4831838208), clock 29, endpoint 404381585 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨1681124626, 4831838208⟩, 29, [], 29⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1681124626 4831838208 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 182543 (mod 524288): B = 1682322706 (mod 4831838208), clock 29, endpoint 44963309 + 129140163 z. -/
def route1044 : Chain :=
  ⟨⟨1682322706, 4831838208⟩, 29, [], 29⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1682322706 4831838208 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 183246 (mod 524288): B = 1688801554 (mod 4831838208), clock 29, endpoint 135409403 + 387420489 z. -/
def route1045 : Chain :=
  ⟨⟨1688801554, 4831838208⟩, 29, [], 29⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688801554 4831838208 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 183378 (mod 524288): B = 1690018066 (mod 4831838208), clock 29, endpoint 135506945 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨1690018066, 4831838208⟩, 29, [], 29⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1690018066 4831838208 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 183673 (mod 524288): B = 1692736786 (mod 4831838208), clock 29, endpoint 407174798 + 1162261467 z. -/
def route1047 : Chain :=
  ⟨⟨1692736786, 4831838208⟩, 29, [], 29⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1692736786 4831838208 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 183902 (mod 524288): B = 1694847250 (mod 4831838208), clock 29, endpoint 135894152 + 387420489 z. -/
def route1048 : Chain :=
  ⟨⟨1694847250, 4831838208⟩, 29, [], 29⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694847250 4831838208 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 183969 (mod 524288): B = 1695464722 (mod 4831838208), clock 29, endpoint 135943661 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨1695464722, 4831838208⟩, 29, [], 29⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695464722 4831838208 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 184029 (mod 524288): B = 1696017682 (mod 4831838208), clock 29, endpoint 15109778 + 43046721 z. -/
def route1050 : Chain :=
  ⟨⟨1696017682, 4831838208⟩, 29, [], 29⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1696017682 4831838208 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 184159 (mod 524288): B = 1697215762 (mod 4831838208), clock 29, endpoint 15120452 + 43046721 z. -/
def route1051 : Chain :=
  ⟨⟨1697215762, 4831838208⟩, 29, [], 29⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697215762 4831838208 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 184916 (mod 524288): B = 1704192274 (mod 4831838208), clock 29, endpoint 409930328 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨1704192274, 4831838208⟩, 29, [], 29⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704192274 4831838208 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 184939 (mod 524288): B = 1704404242 (mod 4831838208), clock 29, endpoint 136660439 + 387420489 z. -/
def route1053 : Chain :=
  ⟨⟨1704404242, 4831838208⟩, 29, [], 29⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704404242 4831838208 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 184977 (mod 524288): B = 1704754450 (mod 4831838208), clock 29, endpoint 136688519 + 387420489 z. -/
def route1054 : Chain :=
  ⟨⟨1704754450, 4831838208⟩, 29, [], 29⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704754450 4831838208 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 185133 (mod 524288): B = 1706192146 (mod 4831838208), clock 29, endpoint 45601265 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨1706192146, 4831838208⟩, 29, [], 29⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706192146 4831838208 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 185182 (mod 524288): B = 1706643730 (mod 4831838208), clock 29, endpoint 410520008 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨1706643730, 4831838208⟩, 29, [], 29⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706643730 4831838208 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 185405 (mod 524288): B = 1708698898 (mod 4831838208), clock 29, endpoint 15222755 + 43046721 z. -/
def route1057 : Chain :=
  ⟨⟨1708698898, 4831838208⟩, 29, [], 29⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708698898 4831838208 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 185513 (mod 524288): B = 1709694226 (mod 4831838208), clock 29, endpoint 45694865 + 129140163 z. -/
def route1058 : Chain :=
  ⟨⟨1709694226, 4831838208⟩, 29, [], 29⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1709694226 4831838208 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 185597 (mod 524288): B = 1710468370 (mod 4831838208), clock 29, endpoint 45715556 + 129140163 z. -/
def route1059 : Chain :=
  ⟨⟨1710468370, 4831838208⟩, 29, [], 29⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1710468370 4831838208 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 185748 (mod 524288): B = 1711859986 (mod 4831838208), clock 29, endpoint 137258246 + 387420489 z. -/
def route1060 : Chain :=
  ⟨⟨1711859986, 4831838208⟩, 29, [], 29⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711859986 4831838208 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 185824 (mod 524288): B = 1712560402 (mod 4831838208), clock 29, endpoint 137314406 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨1712560402, 4831838208⟩, 29, [], 29⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1712560402 4831838208 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 186243 (mod 524288): B = 1716421906 (mod 4831838208), clock 29, endpoint 137624024 + 387420489 z. -/
def route1062 : Chain :=
  ⟨⟨1716421906, 4831838208⟩, 29, [], 29⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1716421906 4831838208 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 186603 (mod 524288): B = 1719739666 (mod 4831838208), clock 29, endpoint 137890046 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨1719739666, 4831838208⟩, 29, [], 29⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719739666 4831838208 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 186747 (mod 524288): B = 1721066770 (mod 4831838208), clock 29, endpoint 137996453 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨1721066770, 4831838208⟩, 29, [], 29⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721066770 4831838208 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 186749 (mod 524288): B = 1721085202 (mod 4831838208), clock 29, endpoint 15333104 + 43046721 z. -/
def route1065 : Chain :=
  ⟨⟨1721085202, 4831838208⟩, 29, [], 29⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721085202 4831838208 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 187112 (mod 524288): B = 1724430610 (mod 4831838208), clock 29, endpoint 46088723 + 129140163 z. -/
def route1066 : Chain :=
  ⟨⟨1724430610, 4831838208⟩, 29, [], 29⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724430610 4831838208 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 187128 (mod 524288): B = 1724578066 (mod 4831838208), clock 29, endpoint 138277991 + 387420489 z. -/
def route1067 : Chain :=
  ⟨⟨1724578066, 4831838208⟩, 29, [], 29⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1724578066 4831838208 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 187177 (mod 524288): B = 1725029650 (mod 4831838208), clock 29, endpoint 46104734 + 129140163 z. -/
def route1068 : Chain :=
  ⟨⟨1725029650, 4831838208⟩, 29, [], 29⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725029650 4831838208 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 187321 (mod 524288): B = 1726356754 (mod 4831838208), clock 29, endpoint 46140203 + 129140163 z. -/
def route1069 : Chain :=
  ⟨⟨1726356754, 4831838208⟩, 29, [], 29⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726356754 4831838208 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 187328 (mod 524288): B = 1726421266 (mod 4831838208), clock 29, endpoint 1245832022 + 3486784401 z. -/
def route1070 : Chain :=
  ⟨⟨1726421266, 4831838208⟩, 29, [], 29⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726421266 4831838208 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 187374 (mod 524288): B = 1726845202 (mod 4831838208), clock 29, endpoint 415379315 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨1726845202, 4831838208⟩, 29, [], 29⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726845202 4831838208 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 187663 (mod 524288): B = 1729508626 (mod 4831838208), clock 29, endpoint 46224443 + 129140163 z. -/
def route1072 : Chain :=
  ⟨⟨1729508626, 4831838208⟩, 29, [], 29⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1729508626 4831838208 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 187841 (mod 524288): B = 1731149074 (mod 4831838208), clock 29, endpoint 138804860 + 387420489 z. -/
def route1073 : Chain :=
  ⟨⟨1731149074, 4831838208⟩, 29, [], 29⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731149074 4831838208 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 187870 (mod 524288): B = 1731416338 (mod 4831838208), clock 29, endpoint 138826289 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨1731416338, 4831838208⟩, 29, [], 29⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731416338 4831838208 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 188065 (mod 524288): B = 1733213458 (mod 4831838208), clock 29, endpoint 416911151 + 1162261467 z. -/
def route1075 : Chain :=
  ⟨⟨1733213458, 4831838208⟩, 29, [], 29⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733213458 4831838208 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 188282 (mod 524288): B = 1735213330 (mod 4831838208), clock 29, endpoint 46376912 + 129140163 z. -/
def route1076 : Chain :=
  ⟨⟨1735213330, 4831838208⟩, 29, [], 29⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735213330 4831838208 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 188350 (mod 524288): B = 1735840018 (mod 4831838208), clock 29, endpoint 417542951 + 1162261467 z. -/
def route1077 : Chain :=
  ⟨⟨1735840018, 4831838208⟩, 29, [], 29⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735840018 4831838208 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 188945 (mod 524288): B = 1741323538 (mod 4831838208), clock 29, endpoint 139620656 + 387420489 z. -/
def route1078 : Chain :=
  ⟨⟨1741323538, 4831838208⟩, 29, [], 29⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1741323538 4831838208 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 189186 (mod 524288): B = 1743544594 (mod 4831838208), clock 29, endpoint 46599581 + 129140163 z. -/
def route1079 : Chain :=
  ⟨⟨1743544594, 4831838208⟩, 29, [], 29⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743544594 4831838208 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 189632 (mod 524288): B = 1747654930 (mod 4831838208), clock 29, endpoint 420384935 + 1162261467 z. -/
def route1080 : Chain :=
  ⟨⟨1747654930, 4831838208⟩, 29, [], 29⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747654930 4831838208 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 190337 (mod 524288): B = 1754152210 (mod 4831838208), clock 29, endpoint 46883090 + 129140163 z. -/
def route1081 : Chain :=
  ⟨⟨1754152210, 4831838208⟩, 29, [], 29⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754152210 4831838208 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 190479 (mod 524288): B = 1755460882 (mod 4831838208), clock 29, endpoint 15639356 + 43046721 z. -/
def route1082 : Chain :=
  ⟨⟨1755460882, 4831838208⟩, 29, [], 29⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1755460882 4831838208 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 190482 (mod 524288): B = 1755488530 (mod 4831838208), clock 29, endpoint 422269247 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨1755488530, 4831838208⟩, 29, [], 29⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1755488530 4831838208 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 190743 (mod 524288): B = 1757893906 (mod 4831838208), clock 29, endpoint 140949281 + 387420489 z. -/
def route1084 : Chain :=
  ⟨⟨1757893906, 4831838208⟩, 29, [], 29⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1757893906 4831838208 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 190914 (mod 524288): B = 1759469842 (mod 4831838208), clock 29, endpoint 141075641 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨1759469842, 4831838208⟩, 29, [], 29⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759469842 4831838208 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 191070 (mod 524288): B = 1760907538 (mod 4831838208), clock 29, endpoint 47063639 + 129140163 z. -/
def route1086 : Chain :=
  ⟨⟨1760907538, 4831838208⟩, 29, [], 29⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1760907538 4831838208 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 191123 (mod 524288): B = 1761395986 (mod 4831838208), clock 29, endpoint 141230081 + 387420489 z. -/
def route1087 : Chain :=
  ⟨⟨1761395986, 4831838208⟩, 29, [], 29⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761395986 4831838208 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 191129 (mod 524288): B = 1761451282 (mod 4831838208), clock 29, endpoint 423703541 + 1162261467 z. -/
def route1088 : Chain :=
  ⟨⟨1761451282, 4831838208⟩, 29, [], 29⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761451282 4831838208 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 191336 (mod 524288): B = 1763358994 (mod 4831838208), clock 29, endpoint 47129159 + 129140163 z. -/
def route1089 : Chain :=
  ⟨⟨1763358994, 4831838208⟩, 29, [], 29⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1763358994 4831838208 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 191725 (mod 524288): B = 1766944018 (mod 4831838208), clock 29, endpoint 15741659 + 43046721 z. -/
def route1090 : Chain :=
  ⟨⟨1766944018, 4831838208⟩, 29, [], 29⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766944018 4831838208 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 191890 (mod 524288): B = 1768464658 (mod 4831838208), clock 29, endpoint 425390555 + 1162261467 z. -/
def route1091 : Chain :=
  ⟨⟨1768464658, 4831838208⟩, 29, [], 29⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768464658 4831838208 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 191970 (mod 524288): B = 1769201938 (mod 4831838208), clock 29, endpoint 141855968 + 387420489 z. -/
def route1092 : Chain :=
  ⟨⟨1769201938, 4831838208⟩, 29, [], 29⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769201938 4831838208 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 191989 (mod 524288): B = 1769377042 (mod 4831838208), clock 29, endpoint 141870008 + 387420489 z. -/
def route1093 : Chain :=
  ⟨⟨1769377042, 4831838208⟩, 29, [], 29⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769377042 4831838208 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 192017 (mod 524288): B = 1769635090 (mod 4831838208), clock 29, endpoint 425672093 + 1162261467 z. -/
def route1094 : Chain :=
  ⟨⟨1769635090, 4831838208⟩, 29, [], 29⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1769635090 4831838208 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 192194 (mod 524288): B = 1771266322 (mod 4831838208), clock 29, endpoint 426064475 + 1162261467 z. -/
def route1095 : Chain :=
  ⟨⟨1771266322, 4831838208⟩, 29, [], 29⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1771266322 4831838208 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 192594 (mod 524288): B = 1774952722 (mod 4831838208), clock 29, endpoint 426951209 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨1774952722, 4831838208⟩, 29, [], 29⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774952722 4831838208 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 192629 (mod 524288): B = 1775275282 (mod 4831838208), clock 29, endpoint 427028798 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨1775275282, 4831838208⟩, 29, [], 29⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1775275282 4831838208 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 192722 (mod 524288): B = 1776132370 (mod 4831838208), clock 29, endpoint 142411655 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨1776132370, 4831838208⟩, 29, [], 29⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1776132370 4831838208 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 192846 (mod 524288): B = 1777275154 (mod 4831838208), clock 29, endpoint 142503284 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨1777275154, 4831838208⟩, 29, [], 29⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777275154 4831838208 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 192965 (mod 524288): B = 1778371858 (mod 4831838208), clock 29, endpoint 427773656 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨1778371858, 4831838208⟩, 29, [], 29⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778371858 4831838208 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 193011 (mod 524288): B = 1778795794 (mod 4831838208), clock 29, endpoint 47541737 + 129140163 z. -/
def route1101 : Chain :=
  ⟨⟨1778795794, 4831838208⟩, 29, [], 29⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778795794 4831838208 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 193191 (mod 524288): B = 1780454674 (mod 4831838208), clock 29, endpoint 15862025 + 43046721 z. -/
def route1102 : Chain :=
  ⟨⟨1780454674, 4831838208⟩, 29, [], 29⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1780454674 4831838208 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 193269 (mod 524288): B = 1781173522 (mod 4831838208), clock 29, endpoint 428447576 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨1781173522, 4831838208⟩, 29, [], 29⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781173522 4831838208 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 193292 (mod 524288): B = 1781385490 (mod 4831838208), clock 29, endpoint 428498561 + 1162261467 z. -/
def route1104 : Chain :=
  ⟨⟨1781385490, 4831838208⟩, 29, [], 29⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781385490 4831838208 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 193921 (mod 524288): B = 1787182354 (mod 4831838208), clock 29, endpoint 143297651 + 387420489 z. -/
def route1105 : Chain :=
  ⟨⟨1787182354, 4831838208⟩, 29, [], 29⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1787182354 4831838208 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 193996 (mod 524288): B = 1787873554 (mod 4831838208), clock 29, endpoint 430059215 + 1162261467 z. -/
def route1106 : Chain :=
  ⟨⟨1787873554, 4831838208⟩, 29, [], 29⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1787873554 4831838208 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 194181 (mod 524288): B = 1789578514 (mod 4831838208), clock 29, endpoint 47829926 + 129140163 z. -/
def route1107 : Chain :=
  ⟨⟨1789578514, 4831838208⟩, 29, [], 29⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789578514 4831838208 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 194221 (mod 524288): B = 1789947154 (mod 4831838208), clock 29, endpoint 430558004 + 1162261467 z. -/
def route1108 : Chain :=
  ⟨⟨1789947154, 4831838208⟩, 29, [], 29⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1789947154 4831838208 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 194333 (mod 524288): B = 1790979346 (mod 4831838208), clock 29, endpoint 47867366 + 129140163 z. -/
def route1109 : Chain :=
  ⟨⟨1790979346, 4831838208⟩, 29, [], 29⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1790979346 4831838208 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 194497 (mod 524288): B = 1792490770 (mod 4831838208), clock 29, endpoint 431169851 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨1792490770, 4831838208⟩, 29, [], 29⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792490770 4831838208 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 194758 (mod 524288): B = 1794896146 (mod 4831838208), clock 29, endpoint 143916149 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨1794896146, 4831838208⟩, 29, [], 29⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1794896146 4831838208 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 194944 (mod 524288): B = 1796610322 (mod 4831838208), clock 29, endpoint 432160778 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨1796610322, 4831838208⟩, 29, [], 29⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1796610322 4831838208 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 195066 (mod 524288): B = 1797734674 (mod 4831838208), clock 29, endpoint 48047915 + 129140163 z. -/
def route1113 : Chain :=
  ⟨⟨1797734674, 4831838208⟩, 29, [], 29⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797734674 4831838208 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 195091 (mod 524288): B = 1797965074 (mod 4831838208), clock 29, endpoint 144162218 + 387420489 z. -/
def route1114 : Chain :=
  ⟨⟨1797965074, 4831838208⟩, 29, [], 29⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1797965074 4831838208 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 195225 (mod 524288): B = 1799200018 (mod 4831838208), clock 29, endpoint 1298351126 + 3486784401 z. -/
def route1115 : Chain :=
  ⟨⟨1799200018, 4831838208⟩, 29, [], 29⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799200018 4831838208 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 195301 (mod 524288): B = 1799900434 (mod 4831838208), clock 29, endpoint 11689709096 + 31381059609 z. -/
def route1116 : Chain :=
  ⟨⟨1799900434, 4831838208⟩, 29, [], 29⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799900434 4831838208 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 195465 (mod 524288): B = 1801411858 (mod 4831838208), clock 29, endpoint 48146195 + 129140163 z. -/
def route1117 : Chain :=
  ⟨⟨1801411858, 4831838208⟩, 29, [], 29⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801411858 4831838208 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 195883 (mod 524288): B = 1805264146 (mod 4831838208), clock 29, endpoint 48249155 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨1805264146, 4831838208⟩, 29, [], 29⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805264146 4831838208 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 195905 (mod 524288): B = 1805466898 (mod 4831838208), clock 29, endpoint 434291159 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨1805466898, 4831838208⟩, 29, [], 29⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1805466898 4831838208 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 196217 (mod 524288): B = 1808342290 (mod 4831838208), clock 29, endpoint 48331424 + 129140163 z. -/
def route1120 : Chain :=
  ⟨⟨1808342290, 4831838208⟩, 29, [], 29⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808342290 4831838208 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 196255 (mod 524288): B = 1808692498 (mod 4831838208), clock 29, endpoint 48340784 + 129140163 z. -/
def route1121 : Chain :=
  ⟨⟨1808692498, 4831838208⟩, 29, [], 29⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1808692498 4831838208 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 196514 (mod 524288): B = 1811079442 (mod 4831838208), clock 29, endpoint 435641213 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨1811079442, 4831838208⟩, 29, [], 29⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1811079442 4831838208 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 197023 (mod 524288): B = 1815770386 (mod 4831838208), clock 29, endpoint 48529955 + 129140163 z. -/
def route1123 : Chain :=
  ⟨⟨1815770386, 4831838208⟩, 29, [], 29⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815770386 4831838208 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 197056 (mod 524288): B = 1816074514 (mod 4831838208), clock 29, endpoint 436842740 + 1162261467 z. -/
def route1124 : Chain :=
  ⟨⟨1816074514, 4831838208⟩, 29, [], 29⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816074514 4831838208 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 197167 (mod 524288): B = 1817097490 (mod 4831838208), clock 29, endpoint 5396159 + 14348907 z. -/
def route1125 : Chain :=
  ⟨⟨1817097490, 4831838208⟩, 29, [], 29⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817097490 4831838208 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 197216 (mod 524288): B = 1817549074 (mod 4831838208), clock 29, endpoint 48577493 + 129140163 z. -/
def route1126 : Chain :=
  ⟨⟨1817549074, 4831838208⟩, 29, [], 29⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817549074 4831838208 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 197490 (mod 524288): B = 1820074258 (mod 4831838208), clock 29, endpoint 437804846 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨1820074258, 4831838208⟩, 29, [], 29⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1820074258 4831838208 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 197662 (mod 524288): B = 1821659410 (mod 4831838208), clock 29, endpoint 16229117 + 43046721 z. -/
def route1128 : Chain :=
  ⟨⟨1821659410, 4831838208⟩, 29, [], 29⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1821659410 4831838208 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 197698 (mod 524288): B = 1821991186 (mod 4831838208), clock 29, endpoint 146088650 + 387420489 z. -/
def route1129 : Chain :=
  ⟨⟨1821991186, 4831838208⟩, 29, [], 29⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1821991186 4831838208 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 198215 (mod 524288): B = 1826755858 (mod 4831838208), clock 29, endpoint 48823562 + 129140163 z. -/
def route1130 : Chain :=
  ⟨⟨1826755858, 4831838208⟩, 29, [], 29⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826755858 4831838208 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 198224 (mod 524288): B = 1826838802 (mod 4831838208), clock 29, endpoint 16275260 + 43046721 z. -/
def route1131 : Chain :=
  ⟨⟨1826838802, 4831838208⟩, 29, [], 29⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826838802 4831838208 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 198269 (mod 524288): B = 1827253522 (mod 4831838208), clock 29, endpoint 48836864 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨1827253522, 4831838208⟩, 29, [], 29⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1827253522 4831838208 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 198306 (mod 524288): B = 1827594514 (mod 4831838208), clock 29, endpoint 146537930 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨1827594514, 4831838208⟩, 29, [], 29⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1827594514 4831838208 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 198489 (mod 524288): B = 1829281042 (mod 4831838208), clock 29, endpoint 440019467 + 1162261467 z. -/
def route1134 : Chain :=
  ⟨⟨1829281042, 4831838208⟩, 29, [], 29⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829281042 4831838208 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 198982 (mod 524288): B = 1833824530 (mod 4831838208), clock 29, endpoint 147037457 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨1833824530, 4831838208⟩, 29, [], 29⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833824530 4831838208 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 199049 (mod 524288): B = 1834442002 (mod 4831838208), clock 29, endpoint 147086966 + 387420489 z. -/
def route1136 : Chain :=
  ⟨⟨1834442002, 4831838208⟩, 29, [], 29⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834442002 4831838208 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 199723 (mod 524288): B = 1840653586 (mod 4831838208), clock 29, endpoint 147585017 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨1840653586, 4831838208⟩, 29, [], 29⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1840653586 4831838208 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 199841 (mod 524288): B = 1841741074 (mod 4831838208), clock 29, endpoint 49224071 + 129140163 z. -/
def route1138 : Chain :=
  ⟨⟨1841741074, 4831838208⟩, 29, [], 29⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1841741074 4831838208 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 199905 (mod 524288): B = 1842330898 (mod 4831838208), clock 29, endpoint 147719504 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨1842330898, 4831838208⟩, 29, [], 29⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842330898 4831838208 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 199922 (mod 524288): B = 1842487570 (mod 4831838208), clock 29, endpoint 1329588587 + 3486784401 z. -/
def route1140 : Chain :=
  ⟨⟨1842487570, 4831838208⟩, 29, [], 29⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842487570 4831838208 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 200077 (mod 524288): B = 1843916050 (mod 4831838208), clock 29, endpoint 49282202 + 129140163 z. -/
def route1141 : Chain :=
  ⟨⟨1843916050, 4831838208⟩, 29, [], 29⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1843916050 4831838208 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 200158 (mod 524288): B = 1844662546 (mod 4831838208), clock 29, endpoint 443719370 + 1162261467 z. -/
def route1142 : Chain :=
  ⟨⟨1844662546, 4831838208⟩, 29, [], 29⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844662546 4831838208 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 200871 (mod 524288): B = 1851233554 (mod 4831838208), clock 29, endpoint 148433330 + 387420489 z. -/
def route1143 : Chain :=
  ⟨⟨1851233554, 4831838208⟩, 29, [], 29⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1851233554 4831838208 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 201171 (mod 524288): B = 1853998354 (mod 4831838208), clock 29, endpoint 148655009 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨1853998354, 4831838208⟩, 29, [], 29⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853998354 4831838208 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 201742 (mod 524288): B = 1859260690 (mod 4831838208), clock 29, endpoint 149076947 + 387420489 z. -/
def route1145 : Chain :=
  ⟨⟨1859260690, 4831838208⟩, 29, [], 29⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1859260690 4831838208 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 201770 (mod 524288): B = 1859518738 (mod 4831838208), clock 29, endpoint 149097638 + 387420489 z. -/
def route1146 : Chain :=
  ⟨⟨1859518738, 4831838208⟩, 29, [], 29⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1859518738 4831838208 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 201856 (mod 524288): B = 1860311314 (mod 4831838208), clock 29, endpoint 149161187 + 387420489 z. -/
def route1147 : Chain :=
  ⟨⟨1860311314, 4831838208⟩, 29, [], 29⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860311314 4831838208 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 201857 (mod 524288): B = 1860320530 (mod 4831838208), clock 29, endpoint 447485777 + 1162261467 z. -/
def route1148 : Chain :=
  ⟨⟨1860320530, 4831838208⟩, 29, [], 29⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860320530 4831838208 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 202089 (mod 524288): B = 1862458642 (mod 4831838208), clock 29, endpoint 448000085 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨1862458642, 4831838208⟩, 29, [], 29⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862458642 4831838208 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 202333 (mod 524288): B = 1864707346 (mod 4831838208), clock 29, endpoint 49837889 + 129140163 z. -/
def route1150 : Chain :=
  ⟨⟨1864707346, 4831838208⟩, 29, [], 29⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1864707346 4831838208 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 202477 (mod 524288): B = 1866034450 (mod 4831838208), clock 29, endpoint 49873358 + 129140163 z. -/
def route1151 : Chain :=
  ⟨⟨1866034450, 4831838208⟩, 29, [], 29⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1866034450 4831838208 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 203819 (mod 524288): B = 1878402322 (mod 4831838208), clock 29, endpoint 16734638 + 43046721 z. -/
def route1152 : Chain :=
  ⟨⟨1878402322, 4831838208⟩, 29, [], 29⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878402322 4831838208 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 203968 (mod 524288): B = 1879775506 (mod 4831838208), clock 29, endpoint 150721841 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨1879775506, 4831838208⟩, 29, [], 29⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1879775506 4831838208 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 204072 (mod 524288): B = 1880733970 (mod 4831838208), clock 29, endpoint 150798692 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨1880733970, 4831838208⟩, 29, [], 29⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880733970 4831838208 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 204357 (mod 524288): B = 1883360530 (mod 4831838208), clock 29, endpoint 151009292 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨1883360530, 4831838208⟩, 29, [], 29⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883360530 4831838208 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 204825 (mod 524288): B = 1887673618 (mod 4831838208), clock 29, endpoint 1362196055 + 3486784401 z. -/
def route1156 : Chain :=
  ⟨⟨1887673618, 4831838208⟩, 29, [], 29⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887673618 4831838208 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 204910 (mod 524288): B = 1888456978 (mod 4831838208), clock 29, endpoint 151417928 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨1888456978, 4831838208⟩, 29, [], 29⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888456978 4831838208 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 204928 (mod 524288): B = 1888622866 (mod 4831838208), clock 29, endpoint 454293686 + 1162261467 z. -/
def route1158 : Chain :=
  ⟨⟨1888622866, 4831838208⟩, 29, [], 29⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1888622866 4831838208 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 205045 (mod 524288): B = 1889701138 (mod 4831838208), clock 29, endpoint 50505896 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨1889701138, 4831838208⟩, 29, [], 29⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1889701138 4831838208 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 205189 (mod 524288): B = 1891028242 (mod 4831838208), clock 29, endpoint 50541365 + 129140163 z. -/
def route1160 : Chain :=
  ⟨⟨1891028242, 4831838208⟩, 29, [], 29⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891028242 4831838208 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 205293 (mod 524288): B = 1891986706 (mod 4831838208), clock 29, endpoint 16855661 + 43046721 z. -/
def route1161 : Chain :=
  ⟨⟨1891986706, 4831838208⟩, 29, [], 29⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1891986706 4831838208 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 205303 (mod 524288): B = 1892078866 (mod 4831838208), clock 29, endpoint 50569445 + 129140163 z. -/
def route1162 : Chain :=
  ⟨⟨1892078866, 4831838208⟩, 29, [], 29⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892078866 4831838208 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 205979 (mod 524288): B = 1898308882 (mod 4831838208), clock 29, endpoint 50735954 + 129140163 z. -/
def route1163 : Chain :=
  ⟨⟨1898308882, 4831838208⟩, 29, [], 29⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898308882 4831838208 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 206014 (mod 524288): B = 1898631442 (mod 4831838208), clock 29, endpoint 50744576 + 129140163 z. -/
def route1164 : Chain :=
  ⟨⟨1898631442, 4831838208⟩, 29, [], 29⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898631442 4831838208 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 206311 (mod 524288): B = 1901368594 (mod 4831838208), clock 29, endpoint 16939244 + 43046721 z. -/
def route1165 : Chain :=
  ⟨⟨1901368594, 4831838208⟩, 29, [], 29⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1901368594 4831838208 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 206803 (mod 524288): B = 1905902866 (mod 4831838208), clock 29, endpoint 152816753 + 387420489 z. -/
def route1166 : Chain :=
  ⟨⟨1905902866, 4831838208⟩, 29, [], 29⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905902866 4831838208 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 206804 (mod 524288): B = 1905912082 (mod 4831838208), clock 29, endpoint 1375357421 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨1905912082, 4831838208⟩, 29, [], 29⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905912082 4831838208 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 206889 (mod 524288): B = 1906695442 (mod 4831838208), clock 29, endpoint 152880302 + 387420489 z. -/
def route1168 : Chain :=
  ⟨⟨1906695442, 4831838208⟩, 29, [], 29⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1906695442 4831838208 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 207232 (mod 524288): B = 1909856530 (mod 4831838208), clock 29, endpoint 1378203842 + 3486784401 z. -/
def route1169 : Chain :=
  ⟨⟨1909856530, 4831838208⟩, 29, [], 29⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1909856530 4831838208 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 207522 (mod 524288): B = 1912529170 (mod 4831838208), clock 29, endpoint 460044164 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨1912529170, 4831838208⟩, 29, [], 29⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1912529170 4831838208 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 207650 (mod 524288): B = 1913708818 (mod 4831838208), clock 29, endpoint 153442640 + 387420489 z. -/
def route1171 : Chain :=
  ⟨⟨1913708818, 4831838208⟩, 29, [], 29⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1913708818 4831838208 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 207794 (mod 524288): B = 1915035922 (mod 4831838208), clock 29, endpoint 460647143 + 1162261467 z. -/
def route1172 : Chain :=
  ⟨⟨1915035922, 4831838208⟩, 29, [], 29⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1915035922 4831838208 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 208026 (mod 524288): B = 1917174034 (mod 4831838208), clock 29, endpoint 461161451 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨1917174034, 4831838208⟩, 29, [], 29⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917174034 4831838208 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 208414 (mod 524288): B = 1920749842 (mod 4831838208), clock 29, endpoint 51335732 + 129140163 z. -/
def route1174 : Chain :=
  ⟨⟨1920749842, 4831838208⟩, 29, [], 29⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920749842 4831838208 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 208644 (mod 524288): B = 1922869522 (mod 4831838208), clock 29, endpoint 462531455 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨1922869522, 4831838208⟩, 29, [], 29⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1922869522 4831838208 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 208976 (mod 524288): B = 1925929234 (mod 4831838208), clock 29, endpoint 51474161 + 129140163 z. -/
def route1176 : Chain :=
  ⟨⟨1925929234, 4831838208⟩, 29, [], 29⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1925929234 4831838208 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 209147 (mod 524288): B = 1927505170 (mod 4831838208), clock 29, endpoint 51516281 + 129140163 z. -/
def route1177 : Chain :=
  ⟨⟨1927505170, 4831838208⟩, 29, [], 29⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1927505170 4831838208 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 209585 (mod 524288): B = 1931541778 (mod 4831838208), clock 29, endpoint 17208056 + 43046721 z. -/
def route1178 : Chain :=
  ⟨⟨1931541778, 4831838208⟩, 29, [], 29⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1931541778 4831838208 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 209810 (mod 524288): B = 1933615378 (mod 4831838208), clock 29, endpoint 155038763 + 387420489 z. -/
def route1179 : Chain :=
  ⟨⟨1933615378, 4831838208⟩, 29, [], 29⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1933615378 4831838208 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 209929 (mod 524288): B = 1934712082 (mod 4831838208), clock 29, endpoint 465380093 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨1934712082, 4831838208⟩, 29, [], 29⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934712082 4831838208 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 209986 (mod 524288): B = 1935237394 (mod 4831838208), clock 29, endpoint 465506453 + 1162261467 z. -/
def route1181 : Chain :=
  ⟨⟨1935237394, 4831838208⟩, 29, [], 29⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1935237394 4831838208 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 210194 (mod 524288): B = 1937154322 (mod 4831838208), clock 29, endpoint 1397902661 + 3486784401 z. -/
def route1182 : Chain :=
  ⟨⟨1937154322, 4831838208⟩, 29, [], 29⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937154322 4831838208 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 210279 (mod 524288): B = 1937937682 (mod 4831838208), clock 29, endpoint 51795110 + 129140163 z. -/
def route1183 : Chain :=
  ⟨⟨1937937682, 4831838208⟩, 29, [], 29⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937937682 4831838208 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 210469 (mod 524288): B = 1939688722 (mod 4831838208), clock 29, endpoint 51841910 + 129140163 z. -/
def route1184 : Chain :=
  ⟨⟨1939688722, 4831838208⟩, 29, [], 29⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939688722 4831838208 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 210581 (mod 524288): B = 1940720914 (mod 4831838208), clock 29, endpoint 5763278 + 14348907 z. -/
def route1185 : Chain :=
  ⟨⟨1940720914, 4831838208⟩, 29, [], 29⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1940720914 4831838208 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 210624 (mod 524288): B = 1941117202 (mod 4831838208), clock 29, endpoint 4202287148 + 10460353203 z. -/
def route1186 : Chain :=
  ⟨⟨1941117202, 4831838208⟩, 29, [], 29⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1941117202 4831838208 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 210628 (mod 524288): B = 1941154066 (mod 4831838208), clock 29, endpoint 155643221 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨1941154066, 4831838208⟩, 29, [], 29⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1941154066 4831838208 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 210738 (mod 524288): B = 1942167826 (mod 4831838208), clock 29, endpoint 467173514 + 1162261467 z. -/
def route1188 : Chain :=
  ⟨⟨1942167826, 4831838208⟩, 29, [], 29⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942167826 4831838208 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 210831 (mod 524288): B = 1943024914 (mod 4831838208), clock 29, endpoint 17310359 + 43046721 z. -/
def route1189 : Chain :=
  ⟨⟨1943024914, 4831838208⟩, 29, [], 29⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943024914 4831838208 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 210885 (mod 524288): B = 1943522578 (mod 4831838208), clock 29, endpoint 155833130 + 387420489 z. -/
def route1190 : Chain :=
  ⟨⟨1943522578, 4831838208⟩, 29, [], 29⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943522578 4831838208 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 210925 (mod 524288): B = 1943891218 (mod 4831838208), clock 29, endpoint 51954230 + 129140163 z. -/
def route1191 : Chain :=
  ⟨⟨1943891218, 4831838208⟩, 29, [], 29⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943891218 4831838208 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 210982 (mod 524288): B = 1944416530 (mod 4831838208), clock 29, endpoint 51968270 + 129140163 z. -/
def route1192 : Chain :=
  ⟨⟨1944416530, 4831838208⟩, 29, [], 29⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944416530 4831838208 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 211230 (mod 524288): B = 1946702098 (mod 4831838208), clock 29, endpoint 17343119 + 43046721 z. -/
def route1193 : Chain :=
  ⟨⟨1946702098, 4831838208⟩, 29, [], 29⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1946702098 4831838208 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 211240 (mod 524288): B = 1946794258 (mod 4831838208), clock 29, endpoint 52031819 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨1946794258, 4831838208⟩, 29, [], 29⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1946794258 4831838208 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 211304 (mod 524288): B = 1947384082 (mod 4831838208), clock 29, endpoint 1405284734 + 3486784401 z. -/
def route1195 : Chain :=
  ⟨⟨1947384082, 4831838208⟩, 29, [], 29⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947384082 4831838208 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 211583 (mod 524288): B = 1949955346 (mod 4831838208), clock 29, endpoint 5790701 + 14348907 z. -/
def route1196 : Chain :=
  ⟨⟨1949955346, 4831838208⟩, 29, [], 29⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949955346 4831838208 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 211770 (mod 524288): B = 1951678738 (mod 4831838208), clock 29, endpoint 156487097 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨1951678738, 4831838208⟩, 29, [], 29⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951678738 4831838208 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 211893 (mod 524288): B = 1952812306 (mod 4831838208), clock 29, endpoint 156577988 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨1952812306, 4831838208⟩, 29, [], 29⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1952812306 4831838208 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 212141 (mod 524288): B = 1955097874 (mod 4831838208), clock 29, endpoint 156761246 + 387420489 z. -/
def route1199 : Chain :=
  ⟨⟨1955097874, 4831838208⟩, 29, [], 29⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955097874 4831838208 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 212201 (mod 524288): B = 1955650834 (mod 4831838208), clock 29, endpoint 52268528 + 129140163 z. -/
def route1200 : Chain :=
  ⟨⟨1955650834, 4831838208⟩, 29, [], 29⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955650834 4831838208 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 212269 (mod 524288): B = 1956277522 (mod 4831838208), clock 29, endpoint 470567495 + 1162261467 z. -/
def route1201 : Chain :=
  ⟨⟨1956277522, 4831838208⟩, 29, [], 29⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956277522 4831838208 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 212399 (mod 524288): B = 1957475602 (mod 4831838208), clock 29, endpoint 52317299 + 129140163 z. -/
def route1202 : Chain :=
  ⟨⟨1957475602, 4831838208⟩, 29, [], 29⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957475602 4831838208 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 212826 (mod 524288): B = 1961410834 (mod 4831838208), clock 29, endpoint 157267424 + 387420489 z. -/
def route1203 : Chain :=
  ⟨⟨1961410834, 4831838208⟩, 29, [], 29⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961410834 4831838208 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 212843 (mod 524288): B = 1961567506 (mod 4831838208), clock 29, endpoint 157279988 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨1961567506, 4831838208⟩, 29, [], 29⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961567506 4831838208 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 212918 (mod 524288): B = 1962258706 (mod 4831838208), clock 29, endpoint 157335407 + 387420489 z. -/
def route1205 : Chain :=
  ⟨⟨1962258706, 4831838208⟩, 29, [], 29⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962258706 4831838208 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 213620 (mod 524288): B = 1968728338 (mod 4831838208), clock 29, endpoint 473562440 + 1162261467 z. -/
def route1206 : Chain :=
  ⟨⟨1968728338, 4831838208⟩, 29, [], 29⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1968728338 4831838208 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 213644 (mod 524288): B = 1968949522 (mod 4831838208), clock 29, endpoint 157871882 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨1968949522, 4831838208⟩, 29, [], 29⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1968949522 4831838208 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 213830 (mod 524288): B = 1970663698 (mod 4831838208), clock 29, endpoint 474027977 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨1970663698, 4831838208⟩, 29, [], 29⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970663698 4831838208 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 213971 (mod 524288): B = 1971963154 (mod 4831838208), clock 29, endpoint 52704506 + 129140163 z. -/
def route1209 : Chain :=
  ⟨⟨1971963154, 4831838208⟩, 29, [], 29⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1971963154 4831838208 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 214009 (mod 524288): B = 1972313362 (mod 4831838208), clock 29, endpoint 52713866 + 129140163 z. -/
def route1210 : Chain :=
  ⟨⟨1972313362, 4831838208⟩, 29, [], 29⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1972313362 4831838208 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 214030 (mod 524288): B = 1972506898 (mod 4831838208), clock 29, endpoint 474471344 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨1972506898, 4831838208⟩, 29, [], 29⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1972506898 4831838208 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 214120 (mod 524288): B = 1973336338 (mod 4831838208), clock 29, endpoint 158223620 + 387420489 z. -/
def route1212 : Chain :=
  ⟨⟨1973336338, 4831838208⟩, 29, [], 29⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973336338 4831838208 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 214319 (mod 524288): B = 1975170322 (mod 4831838208), clock 29, endpoint 5865581 + 14348907 z. -/
def route1213 : Chain :=
  ⟨⟨1975170322, 4831838208⟩, 29, [], 29⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975170322 4831838208 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 214401 (mod 524288): B = 1975926034 (mod 4831838208), clock 29, endpoint 475293791 + 1162261467 z. -/
def route1214 : Chain :=
  ⟨⟨1975926034, 4831838208⟩, 29, [], 29⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1975926034 4831838208 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 214786 (mod 524288): B = 1979474194 (mod 4831838208), clock 29, endpoint 158715758 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨1979474194, 4831838208⟩, 29, [], 29⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979474194 4831838208 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 215042 (mod 524288): B = 1981833490 (mod 4831838208), clock 29, endpoint 158904929 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨1981833490, 4831838208⟩, 29, [], 29⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1981833490 4831838208 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 215129 (mod 524288): B = 1982635282 (mod 4831838208), clock 29, endpoint 1430722946 + 3486784401 z. -/
def route1217 : Chain :=
  ⟨⟨1982635282, 4831838208⟩, 29, [], 29⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1982635282 4831838208 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 215261 (mod 524288): B = 1983851794 (mod 4831838208), clock 29, endpoint 17674085 + 43046721 z. -/
def route1218 : Chain :=
  ⟨⟨1983851794, 4831838208⟩, 29, [], 29⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1983851794 4831838208 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 215604 (mod 524288): B = 1987012882 (mod 4831838208), clock 29, endpoint 159320216 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨1987012882, 4831838208⟩, 29, [], 29⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1987012882 4831838208 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 215677 (mod 524288): B = 1987685650 (mod 4831838208), clock 29, endpoint 159374162 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨1987685650, 4831838208⟩, 29, [], 29⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1987685650 4831838208 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 215809 (mod 524288): B = 1988902162 (mod 4831838208), clock 29, endpoint 478415099 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨1988902162, 4831838208⟩, 29, [], 29⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1988902162 4831838208 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 216102 (mod 524288): B = 1991602450 (mod 4831838208), clock 29, endpoint 53229404 + 129140163 z. -/
def route1222 : Chain :=
  ⟨⟨1991602450, 4831838208⟩, 29, [], 29⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1991602450 4831838208 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 216698 (mod 524288): B = 1997095186 (mod 4831838208), clock 29, endpoint 160128623 + 387420489 z. -/
def route1223 : Chain :=
  ⟨⟨1997095186, 4831838208⟩, 29, [], 29⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997095186 4831838208 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 216746 (mod 524288): B = 1997537554 (mod 4831838208), clock 29, endpoint 160164092 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨1997537554, 4831838208⟩, 29, [], 29⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997537554 4831838208 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 216862 (mod 524288): B = 1998606610 (mod 4831838208), clock 29, endpoint 53416604 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨1998606610, 4831838208⟩, 29, [], 29⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1998606610 4831838208 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 216939 (mod 524288): B = 1999316242 (mod 4831838208), clock 29, endpoint 17811857 + 43046721 z. -/
def route1226 : Chain :=
  ⟨⟨1999316242, 4831838208⟩, 29, [], 29⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1999316242 4831838208 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 217659 (mod 524288): B = 2005951762 (mod 4831838208), clock 29, endpoint 160838750 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨2005951762, 4831838208⟩, 29, [], 29⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005951762 4831838208 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 217921 (mod 524288): B = 2008366354 (mod 4831838208), clock 29, endpoint 483097061 + 1162261467 z. -/
def route1228 : Chain :=
  ⟨⟨2008366354, 4831838208⟩, 29, [], 29⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008366354 4831838208 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 217973 (mod 524288): B = 2008845586 (mod 4831838208), clock 29, endpoint 161070779 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨2008845586, 4831838208⟩, 29, [], 29⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008845586 4831838208 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 218078 (mod 524288): B = 2009813266 (mod 4831838208), clock 29, endpoint 161148368 + 387420489 z. -/
def route1230 : Chain :=
  ⟨⟨2009813266, 4831838208⟩, 29, [], 29⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2009813266 4831838208 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 218206 (mod 524288): B = 2010992914 (mod 4831838208), clock 29, endpoint 483728861 + 1162261467 z. -/
def route1231 : Chain :=
  ⟨⟨2010992914, 4831838208⟩, 29, [], 29⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010992914 4831838208 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 218309 (mod 524288): B = 2011942162 (mod 4831838208), clock 29, endpoint 53773022 + 129140163 z. -/
def route1232 : Chain :=
  ⟨⟨2011942162, 4831838208⟩, 29, [], 29⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011942162 4831838208 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 218670 (mod 524288): B = 2015269138 (mod 4831838208), clock 29, endpoint 53861942 + 129140163 z. -/
def route1233 : Chain :=
  ⟨⟨2015269138, 4831838208⟩, 29, [], 29⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2015269138 4831838208 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 218744 (mod 524288): B = 2015951122 (mod 4831838208), clock 29, endpoint 161640506 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨2015951122, 4831838208⟩, 29, [], 29⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2015951122 4831838208 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 219220 (mod 524288): B = 2020337938 (mod 4831838208), clock 29, endpoint 1457930198 + 3486784401 z. -/
def route1235 : Chain :=
  ⟨⟨2020337938, 4831838208⟩, 29, [], 29⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020337938 4831838208 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 219327 (mod 524288): B = 2021324050 (mod 4831838208), clock 29, endpoint 54023771 + 129140163 z. -/
def route1236 : Chain :=
  ⟨⟨2021324050, 4831838208⟩, 29, [], 29⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2021324050 4831838208 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 219495 (mod 524288): B = 2022872338 (mod 4831838208), clock 29, endpoint 162195455 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨2022872338, 4831838208⟩, 29, [], 29⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022872338 4831838208 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 219773 (mod 524288): B = 2025434386 (mod 4831838208), clock 29, endpoint 18044543 + 43046721 z. -/
def route1238 : Chain :=
  ⟨⟨2025434386, 4831838208⟩, 29, [], 29⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025434386 4831838208 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 219933 (mod 524288): B = 2026908946 (mod 4831838208), clock 29, endpoint 162519113 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨2026908946, 4831838208⟩, 29, [], 29⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026908946 4831838208 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 220704 (mod 524288): B = 2034014482 (mod 4831838208), clock 29, endpoint 163088840 + 387420489 z. -/
def route1240 : Chain :=
  ⟨⟨2034014482, 4831838208⟩, 29, [], 29⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2034014482 4831838208 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 221021 (mod 524288): B = 2036935954 (mod 4831838208), clock 29, endpoint 54441029 + 129140163 z. -/
def route1241 : Chain :=
  ⟨⟨2036935954, 4831838208⟩, 29, [], 29⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036935954 4831838208 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 221477 (mod 524288): B = 2041138450 (mod 4831838208), clock 29, endpoint 54553349 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨2041138450, 4831838208⟩, 29, [], 29⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2041138450 4831838208 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 221816 (mod 524288): B = 2044262674 (mod 4831838208), clock 29, endpoint 491731643 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨2044262674, 4831838208⟩, 29, [], 29⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044262674 4831838208 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 221817 (mod 524288): B = 2044271890 (mod 4831838208), clock 29, endpoint 163911287 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨2044271890, 4831838208⟩, 29, [], 29⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044271890 4831838208 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 222005 (mod 524288): B = 2046004498 (mod 4831838208), clock 29, endpoint 164050211 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨2046004498, 4831838208⟩, 29, [], 29⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046004498 4831838208 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 222036 (mod 524288): B = 2046290194 (mod 4831838208), clock 29, endpoint 164073116 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨2046290194, 4831838208⟩, 29, [], 29⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046290194 4831838208 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 222096 (mod 524288): B = 2046843154 (mod 4831838208), clock 29, endpoint 54705818 + 129140163 z. -/
def route1247 : Chain :=
  ⟨⟨2046843154, 4831838208⟩, 29, [], 29⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046843154 4831838208 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 222217 (mod 524288): B = 2047958290 (mod 4831838208), clock 29, endpoint 1477861787 + 3486784401 z. -/
def route1248 : Chain :=
  ⟨⟨2047958290, 4831838208⟩, 29, [], 29⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047958290 4831838208 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 222485 (mod 524288): B = 2050428178 (mod 4831838208), clock 29, endpoint 18267212 + 43046721 z. -/
def route1249 : Chain :=
  ⟨⟨2050428178, 4831838208⟩, 29, [], 29⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050428178 4831838208 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 222702 (mod 524288): B = 2052428050 (mod 4831838208), clock 29, endpoint 164565254 + 387420489 z. -/
def route1250 : Chain :=
  ⟨⟨2052428050, 4831838208⟩, 29, [], 29⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2052428050 4831838208 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 222816 (mod 524288): B = 2053478674 (mod 4831838208), clock 29, endpoint 164649494 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨2053478674, 4831838208⟩, 29, [], 29⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053478674 4831838208 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 223634 (mod 524288): B = 2061017362 (mod 4831838208), clock 29, endpoint 165253952 + 387420489 z. -/
def route1252 : Chain :=
  ⟨⟨2061017362, 4831838208⟩, 29, [], 29⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2061017362 4831838208 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 223813 (mod 524288): B = 2062667026 (mod 4831838208), clock 29, endpoint 165386225 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨2062667026, 4831838208⟩, 29, [], 29⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2062667026 4831838208 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 223825 (mod 524288): B = 2062777618 (mod 4831838208), clock 29, endpoint 55131698 + 129140163 z. -/
def route1254 : Chain :=
  ⟨⟨2062777618, 4831838208⟩, 29, [], 29⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2062777618 4831838208 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 223837 (mod 524288): B = 2062888210 (mod 4831838208), clock 29, endpoint 18378218 + 43046721 z. -/
def route1255 : Chain :=
  ⟨⟨2062888210, 4831838208⟩, 29, [], 29⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2062888210 4831838208 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 223929 (mod 524288): B = 2063736082 (mod 4831838208), clock 29, endpoint 165471941 + 387420489 z. -/
def route1256 : Chain :=
  ⟨⟨2063736082, 4831838208⟩, 29, [], 29⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063736082 4831838208 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 223931 (mod 524288): B = 2063754514 (mod 4831838208), clock 29, endpoint 55157807 + 129140163 z. -/
def route1257 : Chain :=
  ⟨⟨2063754514, 4831838208⟩, 29, [], 29⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063754514 4831838208 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 223976 (mod 524288): B = 2064169234 (mod 4831838208), clock 29, endpoint 165506672 + 387420489 z. -/
def route1258 : Chain :=
  ⟨⟨2064169234, 4831838208⟩, 29, [], 29⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064169234 4831838208 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 224029 (mod 524288): B = 2064657682 (mod 4831838208), clock 29, endpoint 496637507 + 1162261467 z. -/
def route1259 : Chain :=
  ⟨⟨2064657682, 4831838208⟩, 29, [], 29⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2064657682 4831838208 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 224509 (mod 524288): B = 2069081362 (mod 4831838208), clock 29, endpoint 55300178 + 129140163 z. -/
def route1260 : Chain :=
  ⟨⟨2069081362, 4831838208⟩, 29, [], 29⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069081362 4831838208 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 224709 (mod 524288): B = 2070924562 (mod 4831838208), clock 29, endpoint 166048319 + 387420489 z. -/
def route1261 : Chain :=
  ⟨⟨2070924562, 4831838208⟩, 29, [], 29⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070924562 4831838208 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 224795 (mod 524288): B = 2071717138 (mod 4831838208), clock 29, endpoint 166111868 + 387420489 z. -/
def route1262 : Chain :=
  ⟨⟨2071717138, 4831838208⟩, 29, [], 29⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071717138 4831838208 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 225083 (mod 524288): B = 2074371346 (mod 4831838208), clock 29, endpoint 18480521 + 43046721 z. -/
def route1263 : Chain :=
  ⟨⟨2074371346, 4831838208⟩, 29, [], 29⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074371346 4831838208 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 225556 (mod 524288): B = 2078730514 (mod 4831838208), clock 29, endpoint 166674206 + 387420489 z. -/
def route1264 : Chain :=
  ⟨⟨2078730514, 4831838208⟩, 29, [], 29⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078730514 4831838208 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 225607 (mod 524288): B = 2079200530 (mod 4831838208), clock 29, endpoint 6174515 + 14348907 z. -/
def route1265 : Chain :=
  ⟨⟨2079200530, 4831838208⟩, 29, [], 29⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2079200530 4831838208 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 226054 (mod 524288): B = 2083320082 (mod 4831838208), clock 29, endpoint 55680734 + 129140163 z. -/
def route1266 : Chain :=
  ⟨⟨2083320082, 4831838208⟩, 29, [], 29⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083320082 4831838208 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 226101 (mod 524288): B = 2083753234 (mod 4831838208), clock 29, endpoint 18564104 + 43046721 z. -/
def route1267 : Chain :=
  ⟨⟨2083753234, 4831838208⟩, 29, [], 29⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2083753234 4831838208 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 226130 (mod 524288): B = 2084020498 (mod 4831838208), clock 29, endpoint 55699454 + 129140163 z. -/
def route1268 : Chain :=
  ⟨⟨2084020498, 4831838208⟩, 29, [], 29⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084020498 4831838208 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 226221 (mod 524288): B = 2084859154 (mod 4831838208), clock 29, endpoint 501496814 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨2084859154, 4831838208⟩, 29, [], 29⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084859154 4831838208 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 226707 (mod 524288): B = 2089338130 (mod 4831838208), clock 29, endpoint 167524733 + 387420489 z. -/
def route1270 : Chain :=
  ⟨⟨2089338130, 4831838208⟩, 29, [], 29⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089338130 4831838208 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 226771 (mod 524288): B = 2089927954 (mod 4831838208), clock 29, endpoint 167572025 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨2089927954, 4831838208⟩, 29, [], 29⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089927954 4831838208 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 226912 (mod 524288): B = 2091227410 (mod 4831838208), clock 29, endpoint 503028650 + 1162261467 z. -/
def route1272 : Chain :=
  ⟨⟨2091227410, 4831838208⟩, 29, [], 29⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091227410 4831838208 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 226920 (mod 524288): B = 2091301138 (mod 4831838208), clock 29, endpoint 55894043 + 129140163 z. -/
def route1273 : Chain :=
  ⟨⟨2091301138, 4831838208⟩, 29, [], 29⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091301138 4831838208 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 226926 (mod 524288): B = 2091356434 (mod 4831838208), clock 29, endpoint 167686562 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨2091356434, 4831838208⟩, 29, [], 29⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2091356434 4831838208 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 227477 (mod 524288): B = 2096434450 (mod 4831838208), clock 29, endpoint 18677081 + 43046721 z. -/
def route1275 : Chain :=
  ⟨⟨2096434450, 4831838208⟩, 29, [], 29⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096434450 4831838208 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 227754 (mod 524288): B = 2098987282 (mod 4831838208), clock 29, endpoint 168298409 + 387420489 z. -/
def route1276 : Chain :=
  ⟨⟨2098987282, 4831838208⟩, 29, [], 29⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2098987282 4831838208 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 227909 (mod 524288): B = 2100415762 (mod 4831838208), clock 29, endpoint 18712550 + 43046721 z. -/
def route1277 : Chain :=
  ⟨⟨2100415762, 4831838208⟩, 29, [], 29⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100415762 4831838208 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 227916 (mod 524288): B = 2100480274 (mod 4831838208), clock 29, endpoint 168418118 + 387420489 z. -/
def route1278 : Chain :=
  ⟨⟨2100480274, 4831838208⟩, 29, [], 29⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100480274 4831838208 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 228032 (mod 524288): B = 2101549330 (mod 4831838208), clock 29, endpoint 505511507 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨2101549330, 4831838208⟩, 29, [], 29⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101549330 4831838208 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 228052 (mod 524288): B = 2101733650 (mod 4831838208), clock 29, endpoint 56172872 + 129140163 z. -/
def route1280 : Chain :=
  ⟨⟨2101733650, 4831838208⟩, 29, [], 29⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101733650 4831838208 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 228162 (mod 524288): B = 2102747410 (mod 4831838208), clock 29, endpoint 168599900 + 387420489 z. -/
def route1281 : Chain :=
  ⟨⟨2102747410, 4831838208⟩, 29, [], 29⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2102747410 4831838208 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 228610 (mod 524288): B = 2106876178 (mod 4831838208), clock 29, endpoint 168930947 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨2106876178, 4831838208⟩, 29, [], 29⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2106876178 4831838208 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 228620 (mod 524288): B = 2106968338 (mod 4831838208), clock 29, endpoint 168938336 + 387420489 z. -/
def route1283 : Chain :=
  ⟨⟨2106968338, 4831838208⟩, 29, [], 29⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2106968338 4831838208 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 228739 (mod 524288): B = 2108065042 (mod 4831838208), clock 29, endpoint 507078812 + 1162261467 z. -/
def route1284 : Chain :=
  ⟨⟨2108065042, 4831838208⟩, 29, [], 29⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108065042 4831838208 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 228753 (mod 524288): B = 2108194066 (mod 4831838208), clock 29, endpoint 169036616 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨2108194066, 4831838208⟩, 29, [], 29⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108194066 4831838208 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 228797 (mod 524288): B = 2108599570 (mod 4831838208), clock 29, endpoint 169069133 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨2108599570, 4831838208⟩, 29, [], 29⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2108599570 4831838208 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 229029 (mod 524288): B = 2110737682 (mod 4831838208), clock 29, endpoint 56413523 + 129140163 z. -/
def route1287 : Chain :=
  ⟨⟨2110737682, 4831838208⟩, 29, [], 29⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110737682 4831838208 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 229051 (mod 524288): B = 2110940434 (mod 4831838208), clock 29, endpoint 56418941 + 129140163 z. -/
def route1288 : Chain :=
  ⟨⟨2110940434, 4831838208⟩, 29, [], 29⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110940434 4831838208 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 229657 (mod 524288): B = 2116525330 (mod 4831838208), clock 29, endpoint 169704623 + 387420489 z. -/
def route1289 : Chain :=
  ⟨⟨2116525330, 4831838208⟩, 29, [], 29⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2116525330 4831838208 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 230290 (mod 524288): B = 2122359058 (mod 4831838208), clock 29, endpoint 510517127 + 1162261467 z. -/
def route1290 : Chain :=
  ⟨⟨2122359058, 4831838208⟩, 29, [], 29⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2122359058 4831838208 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 230608 (mod 524288): B = 2125289746 (mod 4831838208), clock 29, endpoint 170407361 + 387420489 z. -/
def route1291 : Chain :=
  ⟨⟨2125289746, 4831838208⟩, 29, [], 29⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125289746 4831838208 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 230656 (mod 524288): B = 2125732114 (mod 4831838208), clock 29, endpoint 170442830 + 387420489 z. -/
def route1292 : Chain :=
  ⟨⟨2125732114, 4831838208⟩, 29, [], 29⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125732114 4831838208 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 230675 (mod 524288): B = 2125907218 (mod 4831838208), clock 29, endpoint 170456870 + 387420489 z. -/
def route1293 : Chain :=
  ⟨⟨2125907218, 4831838208⟩, 29, [], 29⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125907218 4831838208 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 230713 (mod 524288): B = 2126257426 (mod 4831838208), clock 29, endpoint 170484950 + 387420489 z. -/
def route1294 : Chain :=
  ⟨⟨2126257426, 4831838208⟩, 29, [], 29⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126257426 4831838208 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 230937 (mod 524288): B = 2128321810 (mod 4831838208), clock 29, endpoint 511951421 + 1162261467 z. -/
def route1295 : Chain :=
  ⟨⟨2128321810, 4831838208⟩, 29, [], 29⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128321810 4831838208 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 231045 (mod 524288): B = 2129317138 (mod 4831838208), clock 29, endpoint 170730281 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨2129317138, 4831838208⟩, 29, [], 29⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2129317138 4831838208 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 231159 (mod 524288): B = 2130367762 (mod 4831838208), clock 29, endpoint 170814521 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨2130367762, 4831838208⟩, 29, [], 29⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2130367762 4831838208 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 231365 (mod 524288): B = 2132266258 (mod 4831838208), clock 29, endpoint 512900228 + 1162261467 z. -/
def route1298 : Chain :=
  ⟨⟨2132266258, 4831838208⟩, 29, [], 29⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2132266258 4831838208 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 231569 (mod 524288): B = 2134146322 (mod 4831838208), clock 29, endpoint 171117488 + 387420489 z. -/
def route1299 : Chain :=
  ⟨⟨2134146322, 4831838208⟩, 29, [], 29⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134146322 4831838208 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 232105 (mod 524288): B = 2139086098 (mod 4831838208), clock 29, endpoint 57171188 + 129140163 z. -/
def route1300 : Chain :=
  ⟨⟨2139086098, 4831838208⟩, 29, [], 29⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2139086098 4831838208 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 232158 (mod 524288): B = 2139574546 (mod 4831838208), clock 29, endpoint 514658180 + 1162261467 z. -/
def route1301 : Chain :=
  ⟨⟨2139574546, 4831838208⟩, 29, [], 29⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2139574546 4831838208 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 232405 (mod 524288): B = 2141850898 (mod 4831838208), clock 29, endpoint 171735248 + 387420489 z. -/
def route1302 : Chain :=
  ⟨⟨2141850898, 4831838208⟩, 29, [], 29⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141850898 4831838208 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 232437 (mod 524288): B = 2142145810 (mod 4831838208), clock 29, endpoint 515276678 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨2142145810, 4831838208⟩, 29, [], 29⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142145810 4831838208 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 232473 (mod 524288): B = 2142477586 (mod 4831838208), clock 29, endpoint 171785495 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨2142477586, 4831838208⟩, 29, [], 29⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142477586 4831838208 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 232727 (mod 524288): B = 2144818450 (mod 4831838208), clock 29, endpoint 171973187 + 387420489 z. -/
def route1305 : Chain :=
  ⟨⟨2144818450, 4831838208⟩, 29, [], 29⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144818450 4831838208 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 232773 (mod 524288): B = 2145242386 (mod 4831838208), clock 29, endpoint 516021536 + 1162261467 z. -/
def route1306 : Chain :=
  ⟨⟨2145242386, 4831838208⟩, 29, [], 29⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2145242386 4831838208 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 232849 (mod 524288): B = 2145942802 (mod 4831838208), clock 29, endpoint 516190016 + 1162261467 z. -/
def route1307 : Chain :=
  ⟨⟨2145942802, 4831838208⟩, 29, [], 29⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2145942802 4831838208 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 232893 (mod 524288): B = 2146348306 (mod 4831838208), clock 29, endpoint 19121762 + 43046721 z. -/
def route1308 : Chain :=
  ⟨⟨2146348306, 4831838208⟩, 29, [], 29⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2146348306 4831838208 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 232916 (mod 524288): B = 2146560274 (mod 4831838208), clock 29, endpoint 516338543 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨2146560274, 4831838208⟩, 29, [], 29⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2146560274 4831838208 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 233237 (mod 524288): B = 2149518610 (mod 4831838208), clock 29, endpoint 57450017 + 129140163 z. -/
def route1310 : Chain :=
  ⟨⟨2149518610, 4831838208⟩, 29, [], 29⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2149518610 4831838208 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 233658 (mod 524288): B = 2153398546 (mod 4831838208), clock 29, endpoint 517983437 + 1162261467 z. -/
def route1311 : Chain :=
  ⟨⟨2153398546, 4831838208⟩, 29, [], 29⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153398546 4831838208 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 233672 (mod 524288): B = 2153527570 (mod 4831838208), clock 29, endpoint 172671491 + 387420489 z. -/
def route1312 : Chain :=
  ⟨⟨2153527570, 4831838208⟩, 29, [], 29⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153527570 4831838208 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 233729 (mod 524288): B = 2154052882 (mod 4831838208), clock 29, endpoint 172713611 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨2154052882, 4831838208⟩, 29, [], 29⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154052882 4831838208 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 233875 (mod 524288): B = 2155398418 (mod 4831838208), clock 29, endpoint 57607166 + 129140163 z. -/
def route1314 : Chain :=
  ⟨⟨2155398418, 4831838208⟩, 29, [], 29⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155398418 4831838208 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 233903 (mod 524288): B = 2155656466 (mod 4831838208), clock 29, endpoint 19204688 + 43046721 z. -/
def route1315 : Chain :=
  ⟨⟨2155656466, 4831838208⟩, 29, [], 29⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155656466 4831838208 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 234027 (mod 524288): B = 2156799250 (mod 4831838208), clock 29, endpoint 57644606 + 129140163 z. -/
def route1316 : Chain :=
  ⟨⟨2156799250, 4831838208⟩, 29, [], 29⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156799250 4831838208 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 234042 (mod 524288): B = 2156937490 (mod 4831838208), clock 29, endpoint 172944902 + 387420489 z. -/
def route1317 : Chain :=
  ⟨⟨2156937490, 4831838208⟩, 29, [], 29⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156937490 4831838208 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 234452 (mod 524288): B = 2160716050 (mod 4831838208), clock 29, endpoint 173247869 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨2160716050, 4831838208⟩, 29, [], 29⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160716050 4831838208 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 234671 (mod 524288): B = 2162734354 (mod 4831838208), clock 29, endpoint 6422582 + 14348907 z. -/
def route1319 : Chain :=
  ⟨⟨2162734354, 4831838208⟩, 29, [], 29⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162734354 4831838208 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 234747 (mod 524288): B = 2163434770 (mod 4831838208), clock 29, endpoint 173465858 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨2163434770, 4831838208⟩, 29, [], 29⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163434770 4831838208 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 234836 (mod 524288): B = 2164254994 (mod 4831838208), clock 29, endpoint 57843875 + 129140163 z. -/
def route1321 : Chain :=
  ⟨⟨2164254994, 4831838208⟩, 29, [], 29⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164254994 4831838208 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 235033 (mod 524288): B = 2166070546 (mod 4831838208), clock 29, endpoint 1563094766 + 3486784401 z. -/
def route1322 : Chain :=
  ⟨⟨2166070546, 4831838208⟩, 29, [], 29⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2166070546 4831838208 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 235117 (mod 524288): B = 2166844690 (mod 4831838208), clock 29, endpoint 173739269 + 387420489 z. -/
def route1323 : Chain :=
  ⟨⟨2166844690, 4831838208⟩, 29, [], 29⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2166844690 4831838208 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 235394 (mod 524288): B = 2169397522 (mod 4831838208), clock 29, endpoint 1565495606 + 3486784401 z. -/
def route1324 : Chain :=
  ⟨⟨2169397522, 4831838208⟩, 29, [], 29⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2169397522 4831838208 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 235713 (mod 524288): B = 2172337426 (mod 4831838208), clock 29, endpoint 522539039 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨2172337426, 4831838208⟩, 29, [], 29⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172337426 4831838208 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 235797 (mod 524288): B = 2173111570 (mod 4831838208), clock 29, endpoint 522725258 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨2173111570, 4831838208⟩, 29, [], 29⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2173111570 4831838208 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 235805 (mod 524288): B = 2173185298 (mod 4831838208), clock 29, endpoint 58082555 + 129140163 z. -/
def route1327 : Chain :=
  ⟨⟨2173185298, 4831838208⟩, 29, [], 29⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2173185298 4831838208 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 236025 (mod 524288): B = 2175212818 (mod 4831838208), clock 29, endpoint 58136744 + 129140163 z. -/
def route1328 : Chain :=
  ⟨⟨2175212818, 4831838208⟩, 29, [], 29⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175212818 4831838208 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 236509 (mod 524288): B = 2179673362 (mod 4831838208), clock 29, endpoint 19418654 + 43046721 z. -/
def route1329 : Chain :=
  ⟨⟨2179673362, 4831838208⟩, 29, [], 29⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179673362 4831838208 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 236545 (mod 524288): B = 2180005138 (mod 4831838208), clock 29, endpoint 174794483 + 387420489 z. -/
def route1330 : Chain :=
  ⟨⟨2180005138, 4831838208⟩, 29, [], 29⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180005138 4831838208 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 236602 (mod 524288): B = 2180530450 (mod 4831838208), clock 29, endpoint 174836603 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨2180530450, 4831838208⟩, 29, [], 29⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180530450 4831838208 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 236615 (mod 524288): B = 2180650258 (mod 4831838208), clock 29, endpoint 19427357 + 43046721 z. -/
def route1332 : Chain :=
  ⟨⟨2180650258, 4831838208⟩, 29, [], 29⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180650258 4831838208 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 236744 (mod 524288): B = 2181839122 (mod 4831838208), clock 29, endpoint 524824598 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨2181839122, 4831838208⟩, 29, [], 29⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181839122 4831838208 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 236801 (mod 524288): B = 2182364434 (mod 4831838208), clock 29, endpoint 524950958 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨2182364434, 4831838208⟩, 29, [], 29⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2182364434 4831838208 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 237012 (mod 524288): B = 2184309010 (mod 4831838208), clock 29, endpoint 1576256132 + 3486784401 z. -/
def route1335 : Chain :=
  ⟨⟨2184309010, 4831838208⟩, 29, [], 29⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184309010 4831838208 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 237024 (mod 524288): B = 2184419602 (mod 4831838208), clock 29, endpoint 58382813 + 129140163 z. -/
def route1336 : Chain :=
  ⟨⟨2184419602, 4831838208⟩, 29, [], 29⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184419602 4831838208 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 237083 (mod 524288): B = 2184963346 (mod 4831838208), clock 29, endpoint 525576107 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨2184963346, 4831838208⟩, 29, [], 29⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184963346 4831838208 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 237378 (mod 524288): B = 2187682066 (mod 4831838208), clock 29, endpoint 526230074 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨2187682066, 4831838208⟩, 29, [], 29⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2187682066 4831838208 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 237506 (mod 524288): B = 2188861714 (mod 4831838208), clock 29, endpoint 175504610 + 387420489 z. -/
def route1339 : Chain :=
  ⟨⟨2188861714, 4831838208⟩, 29, [], 29⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188861714 4831838208 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 237677 (mod 524288): B = 2190437650 (mod 4831838208), clock 29, endpoint 175630970 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨2190437650, 4831838208⟩, 29, [], 29⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2190437650 4831838208 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 237727 (mod 524288): B = 2190898450 (mod 4831838208), clock 29, endpoint 58555973 + 129140163 z. -/
def route1341 : Chain :=
  ⟨⟨2190898450, 4831838208⟩, 29, [], 29⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2190898450 4831838208 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 237928 (mod 524288): B = 2192750866 (mod 4831838208), clock 29, endpoint 58605482 + 129140163 z. -/
def route1342 : Chain :=
  ⟨⟨2192750866, 4831838208⟩, 29, [], 29⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2192750866 4831838208 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 238042 (mod 524288): B = 2193801490 (mod 4831838208), clock 29, endpoint 58633562 + 129140163 z. -/
def route1343 : Chain :=
  ⟨⟨2193801490, 4831838208⟩, 29, [], 29⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193801490 4831838208 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 238213 (mod 524288): B = 2195377426 (mod 4831838208), clock 29, endpoint 58675682 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨2195377426, 4831838208⟩, 29, [], 29⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2195377426 4831838208 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 238277 (mod 524288): B = 2195967250 (mod 4831838208), clock 29, endpoint 1584669035 + 3486784401 z. -/
def route1345 : Chain :=
  ⟨⟨2195967250, 4831838208⟩, 29, [], 29⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2195967250 4831838208 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 238843 (mod 524288): B = 2201183506 (mod 4831838208), clock 29, endpoint 529477742 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨2201183506, 4831838208⟩, 29, [], 29⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201183506 4831838208 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 238857 (mod 524288): B = 2201312530 (mod 4831838208), clock 29, endpoint 176502926 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨2201312530, 4831838208⟩, 29, [], 29⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201312530 4831838208 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 238957 (mod 524288): B = 2202234130 (mod 4831838208), clock 29, endpoint 529730462 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨2202234130, 4831838208⟩, 29, [], 29⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202234130 4831838208 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 239441 (mod 524288): B = 2206694674 (mod 4831838208), clock 29, endpoint 19659386 + 43046721 z. -/
def route1349 : Chain :=
  ⟨⟨2206694674, 4831838208⟩, 29, [], 29⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206694674 4831838208 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 239576 (mod 524288): B = 2207938834 (mod 4831838208), clock 29, endpoint 531102683 + 1162261467 z. -/
def route1350 : Chain :=
  ⟨⟨2207938834, 4831838208⟩, 29, [], 29⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207938834 4831838208 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 239842 (mod 524288): B = 2210390290 (mod 4831838208), clock 29, endpoint 531692363 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨2210390290, 4831838208⟩, 29, [], 29⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210390290 4831838208 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 239979 (mod 524288): B = 2211652882 (mod 4831838208), clock 29, endpoint 177332024 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨2211652882, 4831838208⟩, 29, [], 29⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2211652882 4831838208 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 240671 (mod 524288): B = 2218030354 (mod 4831838208), clock 29, endpoint 177843377 + 387420489 z. -/
def route1353 : Chain :=
  ⟨⟨2218030354, 4831838208⟩, 29, [], 29⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218030354 4831838208 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 240883 (mod 524288): B = 2219984146 (mod 4831838208), clock 29, endpoint 178000031 + 387420489 z. -/
def route1354 : Chain :=
  ⟨⟨2219984146, 4831838208⟩, 29, [], 29⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2219984146 4831838208 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 241054 (mod 524288): B = 2221560082 (mod 4831838208), clock 29, endpoint 178126391 + 387420489 z. -/
def route1355 : Chain :=
  ⟨⟨2221560082, 4831838208⟩, 29, [], 29⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2221560082 4831838208 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 241058 (mod 524288): B = 2221596946 (mod 4831838208), clock 29, endpoint 59376449 + 129140163 z. -/
def route1356 : Chain :=
  ⟨⟨2221596946, 4831838208⟩, 29, [], 29⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2221596946 4831838208 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 241225 (mod 524288): B = 2223136018 (mod 4831838208), clock 29, endpoint 178252751 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨2223136018, 4831838208⟩, 29, [], 29⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223136018 4831838208 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 241650 (mod 524288): B = 2227052818 (mod 4831838208), clock 29, endpoint 535700405 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨2227052818, 4831838208⟩, 29, [], 29⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2227052818 4831838208 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 241749 (mod 524288): B = 2227965202 (mod 4831838208), clock 29, endpoint 178639958 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨2227965202, 4831838208⟩, 29, [], 29⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2227965202 4831838208 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 241997 (mod 524288): B = 2230250770 (mod 4831838208), clock 29, endpoint 178823216 + 387420489 z. -/
def route1360 : Chain :=
  ⟨⟨2230250770, 4831838208⟩, 29, [], 29⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230250770 4831838208 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 242034 (mod 524288): B = 2230591762 (mod 4831838208), clock 29, endpoint 536551670 + 1162261467 z. -/
def route1361 : Chain :=
  ⟨⟨2230591762, 4831838208⟩, 29, [], 29⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230591762 4831838208 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 242700 (mod 524288): B = 2236729618 (mod 4831838208), clock 29, endpoint 538028084 + 1162261467 z. -/
def route1362 : Chain :=
  ⟨⟨2236729618, 4831838208⟩, 29, [], 29⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236729618 4831838208 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 242963 (mod 524288): B = 2239153426 (mod 4831838208), clock 29, endpoint 538611113 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨2239153426, 4831838208⟩, 29, [], 29⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239153426 4831838208 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 243029 (mod 524288): B = 2239761682 (mod 4831838208), clock 29, endpoint 538757426 + 1162261467 z. -/
def route1364 : Chain :=
  ⟨⟨2239761682, 4831838208⟩, 29, [], 29⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239761682 4831838208 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 243481 (mod 524288): B = 2243927314 (mod 4831838208), clock 29, endpoint 179919812 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨2243927314, 4831838208⟩, 29, [], 29⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2243927314 4831838208 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 243614 (mod 524288): B = 2245153042 (mod 4831838208), clock 29, endpoint 180018092 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨2245153042, 4831838208⟩, 29, [], 29⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245153042 4831838208 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 243624 (mod 524288): B = 2245245202 (mod 4831838208), clock 29, endpoint 180025481 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨2245245202, 4831838208⟩, 29, [], 29⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245245202 4831838208 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 243681 (mod 524288): B = 2245770514 (mod 4831838208), clock 29, endpoint 180067601 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨2245770514, 4831838208⟩, 29, [], 29⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245770514 4831838208 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 243757 (mod 524288): B = 2246470930 (mod 4831838208), clock 29, endpoint 180123761 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨2246470930, 4831838208⟩, 29, [], 29⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246470930 4831838208 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 243770 (mod 524288): B = 2246590738 (mod 4831838208), clock 29, endpoint 60044456 + 129140163 z. -/
def route1370 : Chain :=
  ⟨⟨2246590738, 4831838208⟩, 29, [], 29⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246590738 4831838208 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 243785 (mod 524288): B = 2246728978 (mod 4831838208), clock 29, endpoint 180144452 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨2246728978, 4831838208⟩, 29, [], 29⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246728978 4831838208 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 243808 (mod 524288): B = 2246940946 (mod 4831838208), clock 29, endpoint 60053816 + 129140163 z. -/
def route1372 : Chain :=
  ⟨⟨2246940946, 4831838208⟩, 29, [], 29⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246940946 4831838208 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 244625 (mod 524288): B = 2254470418 (mod 4831838208), clock 29, endpoint 60255056 + 129140163 z. -/
def route1373 : Chain :=
  ⟨⟨2254470418, 4831838208⟩, 29, [], 29⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254470418 4831838208 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 244767 (mod 524288): B = 2255779090 (mod 4831838208), clock 29, endpoint 20096678 + 43046721 z. -/
def route1374 : Chain :=
  ⟨⟨2255779090, 4831838208⟩, 29, [], 29⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255779090 4831838208 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 244845 (mod 524288): B = 2256497938 (mod 4831838208), clock 29, endpoint 60309245 + 129140163 z. -/
def route1375 : Chain :=
  ⟨⟨2256497938, 4831838208⟩, 29, [], 29⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256497938 4831838208 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 244894 (mod 524288): B = 2256949522 (mod 4831838208), clock 29, endpoint 542891828 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨2256949522, 4831838208⟩, 29, [], 29⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256949522 4831838208 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 244985 (mod 524288): B = 2257788178 (mod 4831838208), clock 29, endpoint 1629280676 + 3486784401 z. -/
def route1377 : Chain :=
  ⟨⟨2257788178, 4831838208⟩, 29, [], 29⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257788178 4831838208 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 245225 (mod 524288): B = 2260000018 (mod 4831838208), clock 29, endpoint 60402845 + 129140163 z. -/
def route1378 : Chain :=
  ⟨⟨2260000018, 4831838208⟩, 29, [], 29⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260000018 4831838208 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 245787 (mod 524288): B = 2265179410 (mod 4831838208), clock 29, endpoint 60541274 + 129140163 z. -/
def route1379 : Chain :=
  ⟨⟨2265179410, 4831838208⟩, 29, [], 29⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265179410 4831838208 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 245844 (mod 524288): B = 2265704722 (mod 4831838208), clock 29, endpoint 60555314 + 129140163 z. -/
def route1380 : Chain :=
  ⟨⟨2265704722, 4831838208⟩, 29, [], 29⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265704722 4831838208 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 245901 (mod 524288): B = 2266230034 (mod 4831838208), clock 29, endpoint 60569354 + 129140163 z. -/
def route1381 : Chain :=
  ⟨⟨2266230034, 4831838208⟩, 29, [], 29⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266230034 4831838208 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 245958 (mod 524288): B = 2266755346 (mod 4831838208), clock 29, endpoint 60583394 + 129140163 z. -/
def route1382 : Chain :=
  ⟨⟨2266755346, 4831838208⟩, 29, [], 29⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266755346 4831838208 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 246205 (mod 524288): B = 2269031698 (mod 4831838208), clock 29, endpoint 545798108 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨2269031698, 4831838208⟩, 29, [], 29⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269031698 4831838208 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 246497 (mod 524288): B = 2271722770 (mod 4831838208), clock 29, endpoint 182148473 + 387420489 z. -/
def route1384 : Chain :=
  ⟨⟨2271722770, 4831838208⟩, 29, [], 29⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2271722770 4831838208 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 246696 (mod 524288): B = 2273556754 (mod 4831838208), clock 29, endpoint 546886568 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨2273556754, 4831838208⟩, 29, [], 29⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273556754 4831838208 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 246773 (mod 524288): B = 2274266386 (mod 4831838208), clock 29, endpoint 182352422 + 387420489 z. -/
def route1386 : Chain :=
  ⟨⟨2274266386, 4831838208⟩, 29, [], 29⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274266386 4831838208 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 247629 (mod 524288): B = 2282155282 (mod 4831838208), clock 29, endpoint 182984960 + 387420489 z. -/
def route1387 : Chain :=
  ⟨⟨2282155282, 4831838208⟩, 29, [], 29⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2282155282 4831838208 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 247777 (mod 524288): B = 2283519250 (mod 4831838208), clock 29, endpoint 549282971 + 1162261467 z. -/
def route1388 : Chain :=
  ⟨⟨2283519250, 4831838208⟩, 29, [], 29⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283519250 4831838208 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 247934 (mod 524288): B = 2284966162 (mod 4831838208), clock 29, endpoint 183210338 + 387420489 z. -/
def route1389 : Chain :=
  ⟨⟨2284966162, 4831838208⟩, 29, [], 29⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2284966162 4831838208 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 248583 (mod 524288): B = 2290947346 (mod 4831838208), clock 29, endpoint 61229972 + 129140163 z. -/
def route1390 : Chain :=
  ⟨⟨2290947346, 4831838208⟩, 29, [], 29⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290947346 4831838208 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 248761 (mod 524288): B = 2292587794 (mod 4831838208), clock 29, endpoint 183821447 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨2292587794, 4831838208⟩, 29, [], 29⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292587794 4831838208 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 248879 (mod 524288): B = 2293675282 (mod 4831838208), clock 29, endpoint 20434295 + 43046721 z. -/
def route1392 : Chain :=
  ⟨⟨2293675282, 4831838208⟩, 29, [], 29⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293675282 4831838208 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 248925 (mod 524288): B = 2294099218 (mod 4831838208), clock 29, endpoint 61314212 + 129140163 z. -/
def route1393 : Chain :=
  ⟨⟨2294099218, 4831838208⟩, 29, [], 29⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294099218 4831838208 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 249694 (mod 524288): B = 2301186322 (mod 4831838208), clock 29, endpoint 184510883 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨2301186322, 4831838208⟩, 29, [], 29⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301186322 4831838208 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 250512 (mod 524288): B = 2308725010 (mod 4831838208), clock 29, endpoint 185115341 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨2308725010, 4831838208⟩, 29, [], 29⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308725010 4831838208 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 250626 (mod 524288): B = 2309775634 (mod 4831838208), clock 29, endpoint 185199581 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨2309775634, 4831838208⟩, 29, [], 29⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309775634 4831838208 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 250782 (mod 524288): B = 2311213330 (mod 4831838208), clock 29, endpoint 61771619 + 129140163 z. -/
def route1397 : Chain :=
  ⟨⟨2311213330, 4831838208⟩, 29, [], 29⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311213330 4831838208 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 250835 (mod 524288): B = 2311701778 (mod 4831838208), clock 29, endpoint 185354021 + 387420489 z. -/
def route1398 : Chain :=
  ⟨⟨2311701778, 4831838208⟩, 29, [], 29⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311701778 4831838208 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 250945 (mod 524288): B = 2312715538 (mod 4831838208), clock 29, endpoint 556305914 + 1162261467 z. -/
def route1399 : Chain :=
  ⟨⟨2312715538, 4831838208⟩, 29, [], 29⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312715538 4831838208 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 250953 (mod 524288): B = 2312789266 (mod 4831838208), clock 29, endpoint 61813739 + 129140163 z. -/
def route1400 : Chain :=
  ⟨⟨2312789266, 4831838208⟩, 29, [], 29⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312789266 4831838208 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 251311 (mod 524288): B = 2316088594 (mod 4831838208), clock 29, endpoint 61901921 + 129140163 z. -/
def route1401 : Chain :=
  ⟨⟨2316088594, 4831838208⟩, 29, [], 29⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316088594 4831838208 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 251416 (mod 524288): B = 2317056274 (mod 4831838208), clock 29, endpoint 185783348 + 387420489 z. -/
def route1402 : Chain :=
  ⟨⟨2317056274, 4831838208⟩, 29, [], 29⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317056274 4831838208 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 251602 (mod 524288): B = 2318770450 (mod 4831838208), clock 29, endpoint 557762375 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨2318770450, 4831838208⟩, 29, [], 29⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2318770450 4831838208 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 251654 (mod 524288): B = 2319249682 (mod 4831838208), clock 29, endpoint 185959217 + 387420489 z. -/
def route1404 : Chain :=
  ⟨⟨2319249682, 4831838208⟩, 29, [], 29⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319249682 4831838208 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 251682 (mod 524288): B = 2319507730 (mod 4831838208), clock 29, endpoint 185979908 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨2319507730, 4831838208⟩, 29, [], 29⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319507730 4831838208 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 251838 (mod 524288): B = 2320945426 (mod 4831838208), clock 29, endpoint 62031728 + 129140163 z. -/
def route1406 : Chain :=
  ⟨⟨2320945426, 4831838208⟩, 29, [], 29⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320945426 4831838208 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 252130 (mod 524288): B = 2323636498 (mod 4831838208), clock 29, endpoint 1676798597 + 3486784401 z. -/
def route1407 : Chain :=
  ⟨⟨2323636498, 4831838208⟩, 29, [], 29⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323636498 4831838208 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 252677 (mod 524288): B = 2328677650 (mod 4831838208), clock 29, endpoint 560145476 + 1162261467 z. -/
def route1408 : Chain :=
  ⟨⟨2328677650, 4831838208⟩, 29, [], 29⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328677650 4831838208 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 253566 (mod 524288): B = 2336870674 (mod 4831838208), clock 29, endpoint 187372082 + 387420489 z. -/
def route1409 : Chain :=
  ⟨⟨2336870674, 4831838208⟩, 29, [], 29⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2336870674 4831838208 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 253652 (mod 524288): B = 2337663250 (mod 4831838208), clock 29, endpoint 187435631 + 387420489 z. -/
def route1410 : Chain :=
  ⟨⟨2337663250, 4831838208⟩, 29, [], 29⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337663250 4831838208 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 253711 (mod 524288): B = 2338206994 (mod 4831838208), clock 29, endpoint 62493077 + 129140163 z. -/
def route1411 : Chain :=
  ⟨⟨2338206994, 4831838208⟩, 29, [], 29⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338206994 4831838208 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 254045 (mod 524288): B = 2341285138 (mod 4831838208), clock 29, endpoint 62575346 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨2341285138, 4831838208⟩, 29, [], 29⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2341285138 4831838208 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 254147 (mod 524288): B = 2342225170 (mod 4831838208), clock 29, endpoint 187801409 + 387420489 z. -/
def route1413 : Chain :=
  ⟨⟨2342225170, 4831838208⟩, 29, [], 29⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2342225170 4831838208 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 254303 (mod 524288): B = 2343662866 (mod 4831838208), clock 29, endpoint 20879633 + 43046721 z. -/
def route1414 : Chain :=
  ⟨⟨2343662866, 4831838208⟩, 29, [], 29⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343662866 4831838208 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 254556 (mod 524288): B = 2345994514 (mod 4831838208), clock 29, endpoint 188103638 + 387420489 z. -/
def route1415 : Chain :=
  ⟨⟨2345994514, 4831838208⟩, 29, [], 29⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2345994514 4831838208 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 254789 (mod 524288): B = 2348141842 (mod 4831838208), clock 29, endpoint 564827438 + 1162261467 z. -/
def route1416 : Chain :=
  ⟨⟨2348141842, 4831838208⟩, 29, [], 29⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348141842 4831838208 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 254797 (mod 524288): B = 2348215570 (mod 4831838208), clock 29, endpoint 62760575 + 129140163 z. -/
def route1417 : Chain :=
  ⟨⟨2348215570, 4831838208⟩, 29, [], 29⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348215570 4831838208 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 255002 (mod 524288): B = 2350104850 (mod 4831838208), clock 29, endpoint 565299623 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨2350104850, 4831838208⟩, 29, [], 29⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2350104850 4831838208 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 255560 (mod 524288): B = 2355247378 (mod 4831838208), clock 29, endpoint 566536619 + 1162261467 z. -/
def route1419 : Chain :=
  ⟨⟨2355247378, 4831838208⟩, 29, [], 29⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2355247378 4831838208 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 255750 (mod 524288): B = 2356998418 (mod 4831838208), clock 29, endpoint 566957819 + 1162261467 z. -/
def route1420 : Chain :=
  ⟨⟨2356998418, 4831838208⟩, 29, [], 29⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356998418 4831838208 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 255799 (mod 524288): B = 2357450002 (mod 4831838208), clock 29, endpoint 189022148 + 387420489 z. -/
def route1421 : Chain :=
  ⟨⟨2357450002, 4831838208⟩, 29, [], 29⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357450002 4831838208 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 256506 (mod 524288): B = 2363965714 (mod 4831838208), clock 29, endpoint 189544583 + 387420489 z. -/
def route1422 : Chain :=
  ⟨⟨2363965714, 4831838208⟩, 29, [], 29⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363965714 4831838208 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 256601 (mod 524288): B = 2364841234 (mod 4831838208), clock 29, endpoint 189614783 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨2364841234, 4831838208⟩, 29, [], 29⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364841234 4831838208 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 256768 (mod 524288): B = 2366380306 (mod 4831838208), clock 29, endpoint 569214560 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨2366380306, 4831838208⟩, 29, [], 29⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2366380306 4831838208 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 257213 (mod 524288): B = 2370481426 (mod 4831838208), clock 29, endpoint 63355673 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨2370481426, 4831838208⟩, 29, [], 29⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370481426 4831838208 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 257353 (mod 524288): B = 2371771666 (mod 4831838208), clock 29, endpoint 190170470 + 387420489 z. -/
def route1426 : Chain :=
  ⟨⟨2371771666, 4831838208⟩, 29, [], 29⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2371771666 4831838208 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 257628 (mod 524288): B = 2374306066 (mod 4831838208), clock 29, endpoint 571121039 + 1162261467 z. -/
def route1427 : Chain :=
  ⟨⟨2374306066, 4831838208⟩, 29, [], 29⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2374306066 4831838208 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 257718 (mod 524288): B = 2375135506 (mod 4831838208), clock 29, endpoint 63480062 + 129140163 z. -/
def route1428 : Chain :=
  ⟨⟨2375135506, 4831838208⟩, 29, [], 29⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375135506 4831838208 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 257889 (mod 524288): B = 2376711442 (mod 4831838208), clock 29, endpoint 63522182 + 129140163 z. -/
def route1429 : Chain :=
  ⟨⟨2376711442, 4831838208⟩, 29, [], 29⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2376711442 4831838208 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 258079 (mod 524288): B = 2378462482 (mod 4831838208), clock 29, endpoint 572120840 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨2378462482, 4831838208⟩, 29, [], 29⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2378462482 4831838208 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 259435 (mod 524288): B = 2390959378 (mod 4831838208), clock 29, endpoint 191708957 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨2390959378, 4831838208⟩, 29, [], 29⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2390959378 4831838208 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 259553 (mod 524288): B = 2392046866 (mod 4831838208), clock 29, endpoint 63932051 + 129140163 z. -/
def route1432 : Chain :=
  ⟨⟨2392046866, 4831838208⟩, 29, [], 29⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392046866 4831838208 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 259640 (mod 524288): B = 2392848658 (mod 4831838208), clock 29, endpoint 63953480 + 129140163 z. -/
def route1433 : Chain :=
  ⟨⟨2392848658, 4831838208⟩, 29, [], 29⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392848658 4831838208 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 259944 (mod 524288): B = 2395650322 (mod 4831838208), clock 29, endpoint 64028360 + 129140163 z. -/
def route1434 : Chain :=
  ⟨⟨2395650322, 4831838208⟩, 29, [], 29⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2395650322 4831838208 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 260339 (mod 524288): B = 2399290642 (mod 4831838208), clock 29, endpoint 192376964 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨2399290642, 4831838208⟩, 29, [], 29⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2399290642 4831838208 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 260512 (mod 524288): B = 2400885010 (mod 4831838208), clock 29, endpoint 192504800 + 387420489 z. -/
def route1436 : Chain :=
  ⟨⟨2400885010, 4831838208⟩, 29, [], 29⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2400885010 4831838208 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 260734 (mod 524288): B = 2402930962 (mod 4831838208), clock 29, endpoint 64222949 + 129140163 z. -/
def route1437 : Chain :=
  ⟨⟨2402930962, 4831838208⟩, 29, [], 29⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402930962 4831838208 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 260799 (mod 524288): B = 2403530002 (mod 4831838208), clock 29, endpoint 64238960 + 129140163 z. -/
def route1438 : Chain :=
  ⟨⟨2403530002, 4831838208⟩, 29, [], 29⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403530002 4831838208 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 260883 (mod 524288): B = 2404304146 (mod 4831838208), clock 29, endpoint 192778949 + 387420489 z. -/
def route1439 : Chain :=
  ⟨⟨2404304146, 4831838208⟩, 29, [], 29⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404304146 4831838208 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 260911 (mod 524288): B = 2404562194 (mod 4831838208), clock 29, endpoint 7140728 + 14348907 z. -/
def route1440 : Chain :=
  ⟨⟨2404562194, 4831838208⟩, 29, [], 29⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404562194 4831838208 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 261402 (mod 524288): B = 2409087250 (mod 4831838208), clock 29, endpoint 5215386467 + 10460353203 z. -/
def route1441 : Chain :=
  ⟨⟨2409087250, 4831838208⟩, 29, [], 29⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2409087250 4831838208 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 261549 (mod 524288): B = 2410442002 (mod 4831838208), clock 29, endpoint 193271087 + 387420489 z. -/
def route1442 : Chain :=
  ⟨⟨2410442002, 4831838208⟩, 29, [], 29⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410442002 4831838208 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 261568 (mod 524288): B = 2410617106 (mod 4831838208), clock 29, endpoint 193285127 + 387420489 z. -/
def route1443 : Chain :=
  ⟨⟨2410617106, 4831838208⟩, 29, [], 29⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410617106 4831838208 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 261625 (mod 524288): B = 2411142418 (mod 4831838208), clock 29, endpoint 193327247 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨2411142418, 4831838208⟩, 29, [], 29⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411142418 4831838208 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 261676 (mod 524288): B = 2411612434 (mod 4831838208), clock 29, endpoint 64454978 + 129140163 z. -/
def route1445 : Chain :=
  ⟨⟨2411612434, 4831838208⟩, 29, [], 29⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411612434 4831838208 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 261853 (mod 524288): B = 2413243666 (mod 4831838208), clock 29, endpoint 21499526 + 43046721 z. -/
def route1446 : Chain :=
  ⟨⟨2413243666, 4831838208⟩, 29, [], 29⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2413243666 4831838208 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 262329 (mod 524288): B = 2417630482 (mod 4831838208), clock 29, endpoint 193847465 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨2417630482, 4831838208⟩, 29, [], 29⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2417630482 4831838208 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 262949 (mod 524288): B = 2423344402 (mod 4831838208), clock 29, endpoint 64768538 + 129140163 z. -/
def route1448 : Chain :=
  ⟨⟨2423344402, 4831838208⟩, 29, [], 29⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423344402 4831838208 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 262994 (mod 524288): B = 2423759122 (mod 4831838208), clock 29, endpoint 194338865 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨2423759122, 4831838208⟩, 29, [], 29⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423759122 4831838208 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 263528 (mod 524288): B = 2428680466 (mod 4831838208), clock 29, endpoint 194733461 + 387420489 z. -/
def route1450 : Chain :=
  ⟨⟨2428680466, 4831838208⟩, 29, [], 29⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2428680466 4831838208 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 263531 (mod 524288): B = 2428708114 (mod 4831838208), clock 29, endpoint 21637298 + 43046721 z. -/
def route1451 : Chain :=
  ⟨⟨2428708114, 4831838208⟩, 29, [], 29⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2428708114 4831838208 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 263639 (mod 524288): B = 2429703442 (mod 4831838208), clock 29, endpoint 194815484 + 387420489 z. -/
def route1452 : Chain :=
  ⟨⟨2429703442, 4831838208⟩, 29, [], 29⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429703442 4831838208 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 263784 (mod 524288): B = 2431039762 (mod 4831838208), clock 29, endpoint 194922632 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨2431039762, 4831838208⟩, 29, [], 29⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431039762 4831838208 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 264069 (mod 524288): B = 2433666322 (mod 4831838208), clock 29, endpoint 195133232 + 387420489 z. -/
def route1454 : Chain :=
  ⟨⟨2433666322, 4831838208⟩, 29, [], 29⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2433666322 4831838208 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 264435 (mod 524288): B = 2437039378 (mod 4831838208), clock 29, endpoint 21711521 + 43046721 z. -/
def route1455 : Chain :=
  ⟨⟨2437039378, 4831838208⟩, 29, [], 29⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2437039378 4831838208 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 264757 (mod 524288): B = 2440006930 (mod 4831838208), clock 29, endpoint 65213876 + 129140163 z. -/
def route1456 : Chain :=
  ⟨⟨2440006930, 4831838208⟩, 29, [], 29⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2440006930 4831838208 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 264901 (mod 524288): B = 2441334034 (mod 4831838208), clock 29, endpoint 65249345 + 129140163 z. -/
def route1457 : Chain :=
  ⟨⟨2441334034, 4831838208⟩, 29, [], 29⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441334034 4831838208 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 265122 (mod 524288): B = 2443370770 (mod 4831838208), clock 29, endpoint 587734022 + 1162261467 z. -/
def route1458 : Chain :=
  ⟨⟨2443370770, 4831838208⟩, 29, [], 29⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443370770 4831838208 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 265186 (mod 524288): B = 2443960594 (mod 4831838208), clock 29, endpoint 65319545 + 129140163 z. -/
def route1459 : Chain :=
  ⟨⟨2443960594, 4831838208⟩, 29, [], 29⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443960594 4831838208 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 265440 (mod 524288): B = 2446301458 (mod 4831838208), clock 29, endpoint 196146326 + 387420489 z. -/
def route1460 : Chain :=
  ⟨⟨2446301458, 4831838208⟩, 29, [], 29⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2446301458 4831838208 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 265488 (mod 524288): B = 2446743826 (mod 4831838208), clock 29, endpoint 196181795 + 387420489 z. -/
def route1461 : Chain :=
  ⟨⟨2446743826, 4831838208⟩, 29, [], 29⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2446743826 4831838208 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 265507 (mod 524288): B = 2446918930 (mod 4831838208), clock 29, endpoint 196195835 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨2446918930, 4831838208⟩, 29, [], 29⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2446918930 4831838208 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 265773 (mod 524288): B = 2449370386 (mod 4831838208), clock 29, endpoint 196392395 + 387420489 z. -/
def route1463 : Chain :=
  ⟨⟨2449370386, 4831838208⟩, 29, [], 29⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449370386 4831838208 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 265919 (mod 524288): B = 2450715922 (mod 4831838208), clock 29, endpoint 65500094 + 129140163 z. -/
def route1464 : Chain :=
  ⟨⟨2450715922, 4831838208⟩, 29, [], 29⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450715922 4831838208 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 266023 (mod 524288): B = 2451674386 (mod 4831838208), clock 29, endpoint 21841904 + 43046721 z. -/
def route1465 : Chain :=
  ⟨⟨2451674386, 4831838208⟩, 29, [], 29⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2451674386 4831838208 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 266401 (mod 524288): B = 2455158034 (mod 4831838208), clock 29, endpoint 196856453 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨2455158034, 4831838208⟩, 29, [], 29⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2455158034 4831838208 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 266601 (mod 524288): B = 2457001234 (mod 4831838208), clock 29, endpoint 197004242 + 387420489 z. -/
def route1467 : Chain :=
  ⟨⟨2457001234, 4831838208⟩, 29, [], 29⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457001234 4831838208 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 266657 (mod 524288): B = 2457517330 (mod 4831838208), clock 29, endpoint 591136868 + 1162261467 z. -/
def route1468 : Chain :=
  ⟨⟨2457517330, 4831838208⟩, 29, [], 29⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457517330 4831838208 :=
  path (face J) hinv route1468 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth19A
