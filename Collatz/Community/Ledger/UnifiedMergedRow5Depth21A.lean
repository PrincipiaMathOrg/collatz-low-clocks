import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,5) depth 21 part A: 1536 of 9213 merged classes

Row (2,5) is `B = 11026 + 18432 n` (mali's V J map n-70e7a5cbda).
Depth <= 20 merged classes were formalized separately
(UnifiedMergedRow5, UnifiedMergedRow5Deep, UnifiedMergedRow5Depth13,
UnifiedMergedRow5Depth14, UnifiedMergedRow5Depth15,
UnifiedMergedRow5Depth16, UnifiedMergedRow5Depth17,
UnifiedMergedRow5Depth18, UnifiedMergedRow5Depth19,
UnifiedMergedRow5Depth21); these are the
minimal equal-clock merged classes at depth 21, excluding largest
subclasses:
n = 56, 73, 131, 232, 652, 783, 908, 1272, 1427, 1478, 1613, 1728, 2164, 2324, 2468, 2748, 2764, 2786, 2957, 3572, 3917, 3957, 4268, 5761, 5911, 6683, 7200, 7228, 7244, 7428, 7939, 7969, 8008, 8027, 8104, 8129, 8444, 8777, 9571, 9698, 9719, 9750, 10121, 10248, 10518, 10553, 10810, 10924, 11174, 11332, 11795, 11909, 12024, 12526, 12782, 13127, 13409, 14001, 14076, 14198, 14452, 14747, 15028, 15230, 15401, 15632, 15752, 15969, 17545, 17814, 17993, 18452, 18709, 18732, 18906, 18960, 19064, 19121, 19148, 19416, 19635, 19939, 20100, 20136, 20280, 20356, 20873, 21357, 21536, 21593, 21672, 21772, 21857, 22142, 22519, 22985, 24045, 24393, 24628, 25327, 25454, 25644, 25761, 25762, 25836, 25875, 26139, 26382, 26496, 26505, 26746, 26895, 26945, 27180, 27226, 27674, 27779, 27919, 28516, 29308, 29532, 29605, 29624, 29641, 29716, 30511, 30606, 30860, 30942, 30992, 31013, 31176, 31284, 31737, 31795, 33209, 33361, 33505, 33532, 33560, 33677, 33703, 33734, 33752, 34018, 34529, 34579, 34780, 34836, 35248, 35308, 35422, 35675, 35733, 35753, 35816, 35892, 35919, 36025, 37653, 37687, 37741, 37988, 38033, 38370, 38436, 38675, 38681, 38753, 39038, 39957, 40072, 41296, 41365, 41520, 41801, 41904, 41969, 42552, 42588, 42734, 42755, 42812, 43187, 43257, 43345, 43765, 43896, 45603, 45662, 46515, 46774, 46863, 47816, 47817, 48148, 49193, 49545, 49793, 50344, 50356, 50373, 50453, 50782, 50785, 50798, 50814, 50917, 51657, 51764, 52078, 52101, 53060, 53065, 53113, 53322, 53333, 53457, 53542, 53751, 53752, 53809, 54095, 54772, 56456, 56760, 57232, 57353, 57588, 57596, 57622, 57921, 58106, 58334, 58420, 58598, 58625, 58714, 58758, 58872, 59452, 59621, 59834, 59881, 59908, 59925, 59944, 60145, 60984, 61211, 61401, 61836, 61933, 62099, 62608, 62716, 62840, 63153, 63629, 63712, 63724, 63934, 63989, 64201, 64749, 65224, 65376, 65378, 65496, 65564, 66133, 66404, 66543, 66744, 66757, 67444, 67708, 67721, 68156, 68232, 68921, 69432, 69583, 69584, 69929, 70277, 70377, 70433, 70702, 70927, 71045, 71121, 71288, 71336, 71545, 71641, 71761, 71934, 73013, 73617, 73710, 73788, 73807, 74334, 74406, 74543, 74816, 75027, 75541, 75569, 75624, 75656, 76265, 76873, 76884, 77032, 77257, 77269, 77366, 77461, 77549, 77784, 77841, 78317, 78330, 78377, 78478, 78560, 78805, 78998, 79185, 79470, 79689, 79726, 79878, 80337, 80429, 80608, 81009, 81062, 81167, 81199, 81398, 81574, 81777, 82145, 82227, 82231, 82396, 82449, 82473, 82563, 82788, 82820, 83153, 83502, 83533, 83692, 83704, 83764, 84961, 85206, 85286, 85294, 85356, 85359, 85416, 85442, 85473, 85532, 85548, 85567, 85696, 85769, 86261, 87048, 87225, 87548, 87555, 87625, 87851, 87889, 88630, 88785, 89088, 89096, 89143, 89156, 89314, 89392, 89449, 89542, 89544, 90191, 90295, 90305, 90850, 91335, 91513, 91674, 91844, 92102, 92281, 92325, 93025, 93160, 93244, 93272, 93329, 93350, 93384, 93673, 93689, 93956, 94612, 94862, 95560, 96421, 96730, 96774, 96826, 96936, 96993, 97306, 97308, 97327, 97404, 97729, 97855, 98085, 98281, 98804, 98906, 99089, 99441, 99461, 99516, 99537, 99726, 100849, 101644, 101801, 102014, 102192, 102377, 102904, 102961, 103477, 104009, 104244, 104693, 104956, 105091, 105118, 105224, 105452, 105540, 105673, 106679, 106894, 107129, 107459, 107516, 108265, 108819, 108880, 108986, 109297, 109361, 109392, 110900, 111020, 111049, 111144, 111369, 111417, 111449, 112606, 112815, 112825, 113114, 113141, 113350, 113404, 113903, 113939, 114465, 114512, 115368, 115425, 115608, 115736, 115937, 116105, 116495, 116559, 116779, 116862, 116958, 117075, 117080, 117308, 117384, 117834, 118096, 118185, 118214, 118252, 118337, 118502, 118736, 118765, 119686, 119988, 120753, 120817, 120999, 121056, 121079, 121892, 122001, 122016, 122035, 122168, 122409, 122428, 122723, 123436, 123524, 125090, 125128, 125276, 125280, 125421, 125462, 125558, 126016, 126076, 126264, 126481, 126500, 126852, 127089, 127721, 128704, 128771, 128953, 129008, 129158, 129353, 129580, 129732, 129892, 130210, 130316, 130385, 130494, 130639, 130810, 130836, 131152, 131238, 131257, 131273, 131340, 131518, 132089, 132548, 132790, 132879, 132968, 133192, 133246, 133519, 133992, 134009, 134480, 134625, 134711, 134882, 135110, 135310, 136009, 136354, 136433, 136643, 136744, 136801, 136870, 137003, 137173, 137295, 137304, 137648, 138133, 138165, 138200, 138330, 138400, 138412, 138498, 138517, 138657, 138669, 138840, 139269, 139340, 139704, 140467, 140781, 140886, 141340, 141432, 141846, 142171, 142288, 142313, 142332, 142627, 142710, 143140, 143321, 143340, 143758, 143928, 144641, 144717, 144783, 144862, 144994, 145033, 145051, 145068, 145089, 145185, 145252, 145296, 145348, 145488, 145973, 145982, 146049, 146116, 146233, 146246, 146594, 146760, 146914, 147260, 147298, 147324, 147336, 147601, 148517, 148526, 148732, 148744, 148857, 149047, 149256, 149446, 149859, 149903, 150069, 150857, 151116, 151225, 151351, 151409, 152471, 152552, 152655, 152737, 152805, 152870, 152984, 153176, 153310, 153364, 153385, 153823, 153927, 153982, 154032, 154558, 154761, 154846, 155176, 155441, 156258, 156453, 156553, 156752, 156942, 156963, 157039, 157059, 157077, 157165, 157229, 157457, 157680, 157940, 157993, 158023, 158068, 158104, 158145, 158174, 158544, 158671, 159286, 160186, 160653, 161301, 161396, 161636, 161798, 161980, 163088, 163289, 163414, 163832, 164636, 164652, 164668, 164744, 164798, 164910, 164955, 164993, 165086, 165238, 165805, 165827, 165877, 166029, 166068, 166159, 166363, 166540, 167228, 167529, 167793, 167977, 168401, 168412, 168446, 168565, 168687, 168761, 169008, 169039, 169142, 169332, 169820, 169903, 169911, 169973, 170048, 170193, 170209, 170390, 170532, 170578, 170678, 170761, 171091, 171256, 171368, 171524, 171897, 171976, 172795, 172891, 172947, 172966, 173080, 173116, 173119, 173273, 173305, 173772, 173793, 173952, 173968, 173975, 174136, 174224, 174337, 174348, 174504, 174633, 174864, 175080, 175144, 175592, 175817, 175937, 176271, 176357, 176508, 176567, 176679, 176704, 176732, 177079, 177780, 177793, 177964, 177967, 178037, 178414, 178505, 178648, 178705, 179228, 179436, 180044, 180386, 180453, 180791, 180918, 181089, 181091, 181118, 181205, 181281, 181502, 181728, 181751, 182452, 182878, 183015, 183111, 183136, 184544, 184588, 184840, 185939, 185967, 186041, 186222, 186564, 186993, 187011, 187113, 187560, 187637, 187640, 188540, 188707, 188855, 188856, 188896, 189008, 189121, 189351, 189761, 189857, 190206, 190351, 190469, 190665, 190760, 190864, 191320, 191353, 191839, 192437, 192593, 192735, 192813, 192966, 193079, 193220, 193250, 193261, 193300, 193625, 193649, 193758, 193883, 193905, 194081, 194128, 194129, 194537, 194900, 194965, 195048, 195080, 195117, 195190, 195816, 195974, 196145, 196297, 196355, 196408, 196456, 196771, 196805, 196885, 197007, 197982, 198270, 198324, 198540, 198590, 199207, 199302, 199945, 200126, 200160, 200480, 200501, 200528, 200643, 200824, 200993, 200995, 201508, 201606, 201641, 202025, 202044, 202228, 202691, 202805, 202881, 202976, 203023, 203128, 203792, 204353, 204385, 204387, 204539, 204897, 205144, 205174, 205613, 205692, 205784, 206012, 206316, 207048, 207200, 207313, 207484, 207662, 208211, 208425, 208444, 208455, 208569, 208580, 208641, 208854, 208968, 209006, 209009, 209268, 209343, 209571, 209590, 209645, 209719, 209761, 209960, 210414, 210759, 210873, 210937, 211257, 211385, 212301, 212335, 212497, 212525, 212813, 212945, 212984, 213124, 213380, 214158, 214851, 214888, 214916, 215248, 215625, 215720, 216483, 216510, 217310, 217392, 217459, 217506, 217635, 217845, 217873, 217889, 217905, 217933, 218484, 218675, 219209, 220281, 221294, 221407, 221517, 221616, 221913, 222300, 222303, 222577, 222756, 222959, 223938, 224209, 224656, 224884, 224964, 225140, 225395, 225534, 225836, 225843, 225910, 226040, 226103, 226657, 226743, 226914, 227009, 227294, 227448, 228329, 228348, 228435, 228977, 229099, 229247, 229312, 229385, 229459, 229915, 229945, 230276, 230277, 230390, 230625, 230758, 230777, 230841, 230900, 230968, 230993, 231164, 231289, 231609, 232245, 232375, 232429, 232431, 232488, 232888, 233142, 233638, 234006, 234019, 234216, 234220, 234516, 234932, 234981, 235152, 235888, 236069, 236105, 236501, 236636, 236675, 236732, 236808, 236845, 236898, 237449, 237596, 237710, 237901, 238160, 238313, 238388, 238617, 238713, 238842, 238940, 238959, 239281, 239569, 240117, 240480, 240508, 240630, 240801, 240803, 240917, 240993, 241069, 241571, 241592, 241795, 242118, 242556, 242686, 242784, 242948, 243116, 244161, 244303, 244360, 244533, 244552, 244609, 244799, 244856, 245688, 245750, 246179, 246238, 246276, 246692, 246857, 246920, 246977, 247352, 247688, 248425, 248454, 248546, 248717, 248720, 249151, 249216, 249289, 249299, 249740, 250681, 250707, 250745, 251513, 251913, 252257, 252430, 252556, 252616, 252696, 252753, 252889, 253137, 253188, 253495, 253666, 253812, 253864, 254049, 254120, 254249, 255000, 255528, 255949, 256063, 256120, 256465, 256483, 256548, 256557, 256841, 257087, 257396, 257453, 257540, 257624, 257767, 257912, 258093, 258606, 258673, 258693, 258948, 259052, 260192, 260384, 260460, 260990, 261060, 261306, 261411, 261583, 261614, 261924, 261937, 261965, 262051, 262564, 262764, 262906, 262915, 262916, 263064, 263241, 263520, 263550, 263979, 264400, 264418, 264430, 264492, 265214, 265283, 265670, 265683, 265857, 266089, 266516, 266729, 266760, 267894, 268279, 268380, 268471, 268707, 268890, 269112, 269220, 269302, 269473, 269580, 269815, 270736, 270810, 270833, 270945, 270980, 271817, 272161, 272429, 272581, 272655, 272828, 273256, 273472, 273656, 273745, 274153, 274286, 274677, 274803, 275112, 275305, 275337, 275682, 275734, 276366, 276444, 276872, 276900, 277157, 277389, 277444, 277645, 277902, 278121, 278390, 278521, 278565, 278918, 279032, 279089, 280144, 280668, 280785, 281324, 281860, 282040, 282364, 282639, 282744, 282838, 282857, 283313, 283753, 284000, 284360, 284512, 285628, 285827, 286065, 286321, 286369, 286633, 286728, 286956, 287217, 287332, 287754, 288041, 288060, 288128, 288352, 288433, 288734, 288756, 289244, 289388, 289662, 289738, 289798, 289814, 289913, 290036, 290270, 290280, 290470, 290489, 290526, 290529, 290686, 290737, 290876, 290981, 291001, 291061, 291642, 291923, 292128, 292540, 293116, 293772, 293943, 294285, 294371, 294428, 294505, 294644, 294864, 295166, 295608, 295932, 296049, 296213, 296444, 296470, 296538, 296744, 297169, 297308, 297872, 299060, 299867, 300060, 300086, 300228, 300439, 300934, 301105, 301190, 301790, 301805, 302138, 302302, 302417, 302496, 302782, 303949, 303968, 304015, 304072, 304173, 305091, 305150, 305224, 305646, 306096, 306358, 306444, 306662, 307121, 308366, 308600, 308716, 308830, 308868, 309049, 309091, 309436, 309593, 309630, 309817, 310060, 310355, 310451, 310677, 310753, 311440, 311830, 311926, 312067, 312408, 312561, 312821, 313064, 313305, 313692, 313850, 314351, 314408, 314920, 315721, 315756, 315832, 315990, 316461, 316823, 317072, 317574, 317622, 317733, 318134, 318228, 318385, 319076, 319857, 320056, 320096, 320097, 320161, 320646, 320794, 320911, 320952, 321079, 321238, 321424, 322124, 322172, 322400, 322552, 322817, 323064, 323763, 323862, 324150, 324207, 324225, 324461, 324885, 325037, 325208, 325252, 325353, 325886, 326073, 326168, 326472, 326536, 326737, 326835, 326908, 327481, 327811, 327975, 327989, 327991, 328070, 328077, 328183, 328184, 328214, 328241, 328392, 328494, 328564, 328995, 329103, 329143, 329527, 329721, 330102, 330366, 330488, 331450, 331496, 331531, 331791, 331932, 332112, 332408, 332677, 333025, 333200, 333694, 333882, 334281, 334324, 334672, 335144, 335689, 335943, 336156, 336916, 337076, 337224, 337240, 337272, 337313, 337583, 337652, 337840, 338573, 339064, 339618, 340057, 340513, 340606, 341084, 341125, 341268, 341728, 342076, 342248, 342380, 342552, 343092 (mod 2097152).
Arms `B` and `9B-1` meet at equal clock 32, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. All 9213 classes together are
9213/2097152 of row parameter, pairwise disjoint, disjoint from
depth <= 20 classes and from mali's largest paid row-5 class
`n = 29 (mod 32)` (excluded largest subclasses: 1725, 5757, 34717, 41533, 47645, 58141, 65053, 73309, 85373, 109085, 119037, 132605, 146237, 155517, 156925, 167133, 168989, 176829, 179133, 204669, 205757, 216637, 227901, 232125, 232253, 244477, 249341, 257405, 258749, 260317, 270141, 280381, 286397, 305053, 309053, 311933, 321437, 324957, 332125, 332605, 343389, 366109, 368861, 371453, 371869, 392893, 396797, 399549, 403101, 403613, 417597, 423613, 439421, 453565, 463421, 472061, 480637, 481501, 485533, 510973, 512317, 513373, 525341, 528253, 535101, 538877, 550589, 550781, 555965, 567069, 570909, 573053, 589181, 590397, 592893, 602653, 617021, 620637, 632701, 638653, 646685, 647421, 667325, 684573, 697149, 720221, 722077, 722173, 742077, 742941, 759965, 761885, 779933, 781885, 785629, 788221, 791229, 794877, 799773, 805405, 805533, 809085, 814781, 823549, 825469, 841053, 841501, 870141, 870749, 876765, 887741, 894781, 902173, 921117, 934205, 936893, 945981, 959005, 961917, 964829, 967357, 968349, 969469, 989181, 990013, 1012029, 1016189, 1028413, 1044381, 1049277, 1054813, 1067165, 1074717, 1093245, 1093437, 1095517, 1100349, 1103965, 1106269, 1115933, 1116669, 1122109, 1123581, 1136573, 1136797, 1148605, 1149501, 1155229, 1157469, 1175805, 1182237, 1183293, 1187709, 1188413, 1225533, 1227517, 1233949, 1239581, 1248765, 1260477, 1263101, 1266205, 1283101, 1296029, 1300125, 1315133, 1325213, 1335837, 1350557, 1352861, 1362621, 1363581, 1372989, 1379965, 1406653, 1410877, 1427261, 1433949, 1438045, 1442045, 1446461, 1447453, 1461725, 1470877, 1472349, 1474365, 1489725, 1497757, 1501949, 1506109, 1516253, 1524253, 1532061, 1533693, 1544061, 1551901, 1566877, 1569725, 1606685, 1611677, 1629213, 1631581, 1646845, 1652893, 1660765, 1666749, 1673981, 1681085, 1681181, 1689949, 1705213, 1711133, 1712829, 1720477, 1720893, 1724765, 1725117, 1726813, 1728509, 1733693, 1738973, 1740605, 1741757, 1758141, 1760797, 1764925, 1765693, 1765917, 1770301, 1780605, 1785533, 1786173, 1787037, 1789405, 1792829, 1809949, 1818493, 1829213, 1833213, 1836189, 1851933, 1853117, 1892925, 1900029, 1915485, 1919741, 1919933, 1920893, 1945405, 1945949, 1968317, 1977725, 1979453, 1979645, 1980989, 1986077, 1988445, 1992541, 2024157, 2030109, 2035229, 2039357, 2042973, 2045277, 2048157, 2052253, 2066653, 2068733, 2070749, 2074717, 2077501, 2082589, 2083389, 2087005).
Split into parts ['A', 'B', 'C', 'D', 'E', 'F'] only for the 1MB upload limit.
Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow5Depth21A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 56 (mod 2097152): B = 1043218 (mod 38654705664), clock 32, endpoint 94103 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨1043218, 38654705664⟩, 32, [], 32⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043218 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 73 (mod 2097152): B = 1356562 (mod 38654705664), clock 32, endpoint 40790 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨1356562, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356562 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 131 (mod 2097152): B = 2425618 (mod 38654705664), clock 32, endpoint 218801 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨2425618, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2425618 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 232 (mod 2097152): B = 4287250 (mod 38654705664), clock 32, endpoint 128909 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨4287250, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4287250 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 652 (mod 2097152): B = 12028690 (mod 38654705664), clock 32, endpoint 40187 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨12028690, 38654705664⟩, 32, [], 32⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12028690 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 783 (mod 2097152): B = 14443282 (mod 38654705664), clock 32, endpoint 16085 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨14443282, 38654705664⟩, 32, [], 32⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14443282 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 908 (mod 2097152): B = 16747282 (mod 38654705664), clock 32, endpoint 1510670 + 3486784401 z. -/
def route6 : Chain :=
  ⟨⟨16747282, 38654705664⟩, 32, [], 32⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16747282 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1272 (mod 2097152): B = 23456530 (mod 38654705664), clock 32, endpoint 705287 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨23456530, 38654705664⟩, 32, [], 32⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23456530 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1427 (mod 2097152): B = 26313490 (mod 38654705664), clock 32, endpoint 791189 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨26313490, 38654705664⟩, 32, [], 32⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26313490 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1478 (mod 2097152): B = 27253522 (mod 38654705664), clock 32, endpoint 273152 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨27253522, 38654705664⟩, 32, [], 32⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27253522 38654705664 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1613 (mod 2097152): B = 29741842 (mod 38654705664), clock 32, endpoint 298091 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨29741842, 38654705664⟩, 32, [], 32⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29741842 38654705664 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1728 (mod 2097152): B = 31861522 (mod 38654705664), clock 32, endpoint 958007 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨31861522, 38654705664⟩, 32, [], 32⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31861522 38654705664 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2164 (mod 2097152): B = 39897874 (mod 38654705664), clock 32, endpoint 399881 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨39897874, 38654705664⟩, 32, [], 32⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39897874 38654705664 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2324 (mod 2097152): B = 42846994 (mod 38654705664), clock 32, endpoint 143147 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨42846994, 38654705664⟩, 32, [], 32⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42846994 38654705664 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2468 (mod 2097152): B = 45501202 (mod 38654705664), clock 32, endpoint 456041 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨45501202, 38654705664⟩, 32, [], 32⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45501202 38654705664 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2748 (mod 2097152): B = 50662162 (mod 38654705664), clock 32, endpoint 169256 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨50662162, 38654705664⟩, 32, [], 32⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50662162 38654705664 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2764 (mod 2097152): B = 50957074 (mod 38654705664), clock 32, endpoint 510725 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨50957074, 38654705664⟩, 32, [], 32⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50957074 38654705664 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2786 (mod 2097152): B = 51362578 (mod 38654705664), clock 32, endpoint 171596 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨51362578, 38654705664⟩, 32, [], 32⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51362578 38654705664 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2957 (mod 2097152): B = 54514450 (mod 38654705664), clock 32, endpoint 182126 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨54514450, 38654705664⟩, 32, [], 32⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54514450 38654705664 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3572 (mod 2097152): B = 65850130 (mod 38654705664), clock 32, endpoint 659990 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨65850130, 38654705664⟩, 32, [], 32⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65850130 38654705664 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3917 (mod 2097152): B = 72209170 (mod 38654705664), clock 32, endpoint 2171171 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨72209170, 38654705664⟩, 32, [], 32⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72209170 38654705664 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3957 (mod 2097152): B = 72946450 (mod 38654705664), clock 32, endpoint 6580016 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨72946450, 38654705664⟩, 32, [], 32⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72946450 38654705664 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4268 (mod 2097152): B = 78678802 (mod 38654705664), clock 32, endpoint 262856 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨78678802, 38654705664⟩, 32, [], 32⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78678802 38654705664 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5761 (mod 2097152): B = 106197778 (mod 38654705664), clock 32, endpoint 1064378 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨106197778, 38654705664⟩, 32, [], 32⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106197778 38654705664 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5911 (mod 2097152): B = 108962578 (mod 38654705664), clock 32, endpoint 1092089 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨108962578, 38654705664⟩, 32, [], 32⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108962578 38654705664 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6683 (mod 2097152): B = 123192082 (mod 38654705664), clock 32, endpoint 3704114 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨123192082, 38654705664⟩, 32, [], 32⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123192082 38654705664 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7200 (mod 2097152): B = 132721426 (mod 38654705664), clock 32, endpoint 443405 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨132721426, 38654705664⟩, 32, [], 32⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132721426 38654705664 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7228 (mod 2097152): B = 133237522 (mod 38654705664), clock 32, endpoint 12018476 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨133237522, 38654705664⟩, 32, [], 32⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133237522 38654705664 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7244 (mod 2097152): B = 133532434 (mod 38654705664), clock 32, endpoint 4015028 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨133532434, 38654705664⟩, 32, [], 32⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133532434 38654705664 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7428 (mod 2097152): B = 136923922 (mod 38654705664), clock 32, endpoint 457445 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨136923922, 38654705664⟩, 32, [], 32⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136923922 38654705664 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7939 (mod 2097152): B = 146342674 (mod 38654705664), clock 32, endpoint 4400201 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨146342674, 38654705664⟩, 32, [], 32⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146342674 38654705664 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7969 (mod 2097152): B = 146895634 (mod 38654705664), clock 32, endpoint 13250486 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨146895634, 38654705664⟩, 32, [], 32⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146895634 38654705664 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 8008 (mod 2097152): B = 147614482 (mod 38654705664), clock 32, endpoint 4438442 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨147614482, 38654705664⟩, 32, [], 32⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147614482 38654705664 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8027 (mod 2097152): B = 147964690 (mod 38654705664), clock 32, endpoint 4448972 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨147964690, 38654705664⟩, 32, [], 32⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147964690 38654705664 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8104 (mod 2097152): B = 149383954 (mod 38654705664), clock 32, endpoint 40424807 + 10460353203 z. -/
def route34 : Chain :=
  ⟨⟨149383954, 38654705664⟩, 32, [], 32⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149383954 38654705664 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8129 (mod 2097152): B = 149844754 (mod 38654705664), clock 32, endpoint 4505501 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨149844754, 38654705664⟩, 32, [], 32⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149844754 38654705664 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8444 (mod 2097152): B = 155650834 (mod 38654705664), clock 32, endpoint 1560026 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨155650834, 38654705664⟩, 32, [], 32⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155650834 38654705664 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8777 (mod 2097152): B = 161788690 (mod 38654705664), clock 32, endpoint 43781654 + 10460353203 z. -/
def route37 : Chain :=
  ⟨⟨161788690, 38654705664⟩, 32, [], 32⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161788690 38654705664 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 9571 (mod 2097152): B = 176423698 (mod 38654705664), clock 32, endpoint 5304671 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨176423698, 38654705664⟩, 32, [], 32⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176423698 38654705664 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 9698 (mod 2097152): B = 178764562 (mod 38654705664), clock 32, endpoint 1791686 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨178764562, 38654705664⟩, 32, [], 32⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178764562 38654705664 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 9719 (mod 2097152): B = 179151634 (mod 38654705664), clock 32, endpoint 1795565 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨179151634, 38654705664⟩, 32, [], 32⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179151634 38654705664 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9750 (mod 2097152): B = 179723026 (mod 38654705664), clock 32, endpoint 200144 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨179723026, 38654705664⟩, 32, [], 32⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179723026 38654705664 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 10121 (mod 2097152): B = 186561298 (mod 38654705664), clock 32, endpoint 5609486 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨186561298, 38654705664⟩, 32, [], 32⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186561298 38654705664 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 10248 (mod 2097152): B = 188902162 (mod 38654705664), clock 32, endpoint 17039612 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨188902162, 38654705664⟩, 32, [], 32⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188902162 38654705664 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 10518 (mod 2097152): B = 193878802 (mod 38654705664), clock 32, endpoint 5829509 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨193878802, 38654705664⟩, 32, [], 32⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193878802 38654705664 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 10553 (mod 2097152): B = 194523922 (mod 38654705664), clock 32, endpoint 52640138 + 10460353203 z. -/
def route45 : Chain :=
  ⟨⟨194523922, 38654705664⟩, 32, [], 32⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194523922 38654705664 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 10810 (mod 2097152): B = 199260946 (mod 38654705664), clock 32, endpoint 665705 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨199260946, 38654705664⟩, 32, [], 32⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199260946 38654705664 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10924 (mod 2097152): B = 201362194 (mod 38654705664), clock 32, endpoint 672725 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨201362194, 38654705664⟩, 32, [], 32⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201362194 38654705664 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 11174 (mod 2097152): B = 205970194 (mod 38654705664), clock 32, endpoint 18579206 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨205970194, 38654705664⟩, 32, [], 32⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205970194 38654705664 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 11332 (mod 2097152): B = 208882450 (mod 38654705664), clock 32, endpoint 2093546 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨208882450, 38654705664⟩, 32, [], 32⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208882450 38654705664 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 11795 (mod 2097152): B = 217416466 (mod 38654705664), clock 32, endpoint 6537233 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨217416466, 38654705664⟩, 32, [], 32⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217416466 38654705664 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 11909 (mod 2097152): B = 219517714 (mod 38654705664), clock 32, endpoint 6600413 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨219517714, 38654705664⟩, 32, [], 32⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219517714 38654705664 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 12024 (mod 2097152): B = 221637394 (mod 38654705664), clock 32, endpoint 19992440 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨221637394, 38654705664⟩, 32, [], 32⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221637394 38654705664 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 12526 (mod 2097152): B = 230890258 (mod 38654705664), clock 32, endpoint 771374 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨230890258, 38654705664⟩, 32, [], 32⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230890258 38654705664 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 12782 (mod 2097152): B = 235608850 (mod 38654705664), clock 32, endpoint 21252719 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨235608850, 38654705664⟩, 32, [], 32⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235608850 38654705664 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 13127 (mod 2097152): B = 241967890 (mod 38654705664), clock 32, endpoint 7275440 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨241967890, 38654705664⟩, 32, [], 32⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241967890 38654705664 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 13409 (mod 2097152): B = 247165714 (mod 38654705664), clock 32, endpoint 2477243 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨247165714, 38654705664⟩, 32, [], 32⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247165714 38654705664 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 14001 (mod 2097152): B = 258077458 (mod 38654705664), clock 32, endpoint 7759820 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨258077458, 38654705664⟩, 32, [], 32⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258077458 38654705664 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 14076 (mod 2097152): B = 259459858 (mod 38654705664), clock 32, endpoint 2600462 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨259459858, 38654705664⟩, 32, [], 32⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259459858 38654705664 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 14198 (mod 2097152): B = 261708562 (mod 38654705664), clock 32, endpoint 874334 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨261708562, 38654705664⟩, 32, [], 32⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261708562 38654705664 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 14452 (mod 2097152): B = 266390290 (mod 38654705664), clock 32, endpoint 8009768 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨266390290, 38654705664⟩, 32, [], 32⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266390290 38654705664 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 14747 (mod 2097152): B = 271827730 (mod 38654705664), clock 32, endpoint 8173259 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨271827730, 38654705664⟩, 32, [], 32⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271827730 38654705664 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 15028 (mod 2097152): B = 277007122 (mod 38654705664), clock 32, endpoint 925445 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨277007122, 38654705664⟩, 32, [], 32⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277007122 38654705664 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 15230 (mod 2097152): B = 280730386 (mod 38654705664), clock 32, endpoint 937883 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨280730386, 38654705664⟩, 32, [], 32⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280730386 38654705664 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 15401 (mod 2097152): B = 283882258 (mod 38654705664), clock 32, endpoint 25607135 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨283882258, 38654705664⟩, 32, [], 32⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283882258 38654705664 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 15632 (mod 2097152): B = 288140050 (mod 38654705664), clock 32, endpoint 2887913 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨288140050, 38654705664⟩, 32, [], 32⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288140050 38654705664 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 15752 (mod 2097152): B = 290351890 (mod 38654705664), clock 32, endpoint 78572153 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨290351890, 38654705664⟩, 32, [], 32⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290351890 38654705664 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 15969 (mod 2097152): B = 294351634 (mod 38654705664), clock 32, endpoint 8850503 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨294351634, 38654705664⟩, 32, [], 32⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294351634 38654705664 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 17545 (mod 2097152): B = 323400466 (mod 38654705664), clock 32, endpoint 29171810 + 3486784401 z. -/
def route68 : Chain :=
  ⟨⟨323400466, 38654705664⟩, 32, [], 32⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323400466 38654705664 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 17814 (mod 2097152): B = 328358674 (mod 38654705664), clock 32, endpoint 1097003 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨328358674, 38654705664⟩, 32, [], 32⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328358674 38654705664 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 17993 (mod 2097152): B = 331658002 (mod 38654705664), clock 32, endpoint 29916668 + 3486784401 z. -/
def route70 : Chain :=
  ⟨⟨331658002, 38654705664⟩, 32, [], 32⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331658002 38654705664 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 18452 (mod 2097152): B = 340118290 (mod 38654705664), clock 32, endpoint 3408869 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨340118290, 38654705664⟩, 32, [], 32⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340118290 38654705664 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 18709 (mod 2097152): B = 344855314 (mod 38654705664), clock 32, endpoint 10369037 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨344855314, 38654705664⟩, 32, [], 32⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344855314 38654705664 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 18732 (mod 2097152): B = 345279250 (mod 38654705664), clock 32, endpoint 1153532 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨345279250, 38654705664⟩, 32, [], 32⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345279250 38654705664 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 18906 (mod 2097152): B = 348486418 (mod 38654705664), clock 32, endpoint 3492740 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨348486418, 38654705664⟩, 32, [], 32⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348486418 38654705664 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 18960 (mod 2097152): B = 349481746 (mod 38654705664), clock 32, endpoint 1167572 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨349481746, 38654705664⟩, 32, [], 32⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349481746 38654705664 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 19064 (mod 2097152): B = 351398674 (mod 38654705664), clock 32, endpoint 31697345 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨351398674, 38654705664⟩, 32, [], 32⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351398674 38654705664 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 19121 (mod 2097152): B = 352449298 (mod 38654705664), clock 32, endpoint 31792115 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨352449298, 38654705664⟩, 32, [], 32⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352449298 38654705664 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 19148 (mod 2097152): B = 352946962 (mod 38654705664), clock 32, endpoint 393050 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨352946962, 38654705664⟩, 32, [], 32⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352946962 38654705664 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 19416 (mod 2097152): B = 357886738 (mod 38654705664), clock 32, endpoint 1195652 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨357886738, 38654705664⟩, 32, [], 32⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357886738 38654705664 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 19635 (mod 2097152): B = 361923346 (mod 38654705664), clock 32, endpoint 10882235 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨361923346, 38654705664⟩, 32, [], 32⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361923346 38654705664 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 19939 (mod 2097152): B = 367526674 (mod 38654705664), clock 32, endpoint 11050715 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨367526674, 38654705664⟩, 32, [], 32⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367526674 38654705664 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 20100 (mod 2097152): B = 370494226 (mod 38654705664), clock 32, endpoint 1237772 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨370494226, 38654705664⟩, 32, [], 32⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370494226 38654705664 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 20136 (mod 2097152): B = 371157778 (mod 38654705664), clock 32, endpoint 11159894 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨371157778, 38654705664⟩, 32, [], 32⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371157778 38654705664 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 20280 (mod 2097152): B = 373811986 (mod 38654705664), clock 32, endpoint 3746567 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨373811986, 38654705664⟩, 32, [], 32⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373811986 38654705664 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 20356 (mod 2097152): B = 375212818 (mod 38654705664), clock 32, endpoint 33845465 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨375212818, 38654705664⟩, 32, [], 32⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375212818 38654705664 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 20873 (mod 2097152): B = 384742162 (mod 38654705664), clock 32, endpoint 312345335 + 31381059609 z. -/
def route86 : Chain :=
  ⟨⟨384742162, 38654705664⟩, 32, [], 32⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384742162 38654705664 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 21357 (mod 2097152): B = 393663250 (mod 38654705664), clock 32, endpoint 3945530 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨393663250, 38654705664⟩, 32, [], 32⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393663250 38654705664 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 21536 (mod 2097152): B = 396962578 (mod 38654705664), clock 32, endpoint 3978596 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨396962578, 38654705664⟩, 32, [], 32⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396962578 38654705664 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 21593 (mod 2097152): B = 398013202 (mod 38654705664), clock 32, endpoint 3989126 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨398013202, 38654705664⟩, 32, [], 32⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398013202 38654705664 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 21672 (mod 2097152): B = 399469330 (mod 38654705664), clock 32, endpoint 108100433 + 10460353203 z. -/
def route90 : Chain :=
  ⟨⟨399469330, 38654705664⟩, 32, [], 32⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399469330 38654705664 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 21772 (mod 2097152): B = 401312530 (mod 38654705664), clock 32, endpoint 1340732 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨401312530, 38654705664⟩, 32, [], 32⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401312530 38654705664 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 21857 (mod 2097152): B = 402879250 (mod 38654705664), clock 32, endpoint 4037897 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨402879250, 38654705664⟩, 32, [], 32⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402879250 38654705664 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 22142 (mod 2097152): B = 408132370 (mod 38654705664), clock 32, endpoint 4090547 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨408132370, 38654705664⟩, 32, [], 32⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408132370 38654705664 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 22519 (mod 2097152): B = 415081234 (mod 38654705664), clock 32, endpoint 1386731 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨415081234, 38654705664⟩, 32, [], 32⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415081234 38654705664 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 22985 (mod 2097152): B = 423670546 (mod 38654705664), clock 32, endpoint 114649526 + 10460353203 z. -/
def route95 : Chain :=
  ⟨⟨423670546, 38654705664⟩, 32, [], 32⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423670546 38654705664 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 24045 (mod 2097152): B = 443208466 (mod 38654705664), clock 32, endpoint 13326302 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨443208466, 38654705664⟩, 32, [], 32⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443208466 38654705664 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 24393 (mod 2097152): B = 449622802 (mod 38654705664), clock 32, endpoint 121672469 + 10460353203 z. -/
def route97 : Chain :=
  ⟨⟨449622802, 38654705664⟩, 32, [], 32⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449622802 38654705664 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 24628 (mod 2097152): B = 453954322 (mod 38654705664), clock 32, endpoint 1516601 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨453954322, 38654705664⟩, 32, [], 32⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453954322 38654705664 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 25327 (mod 2097152): B = 466838290 (mod 38654705664), clock 32, endpoint 14036795 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨466838290, 38654705664⟩, 32, [], 32⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466838290 38654705664 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 25454 (mod 2097152): B = 469179154 (mod 38654705664), clock 32, endpoint 4702394 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨469179154, 38654705664⟩, 32, [], 32⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469179154 38654705664 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 25644 (mod 2097152): B = 472681234 (mod 38654705664), clock 32, endpoint 4737494 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨472681234, 38654705664⟩, 32, [], 32⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472681234 38654705664 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 25761 (mod 2097152): B = 474837778 (mod 38654705664), clock 32, endpoint 14277323 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨474837778, 38654705664⟩, 32, [], 32⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474837778 38654705664 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 25762 (mod 2097152): B = 474856210 (mod 38654705664), clock 32, endpoint 42833630 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨474856210, 38654705664⟩, 32, [], 32⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474856210 38654705664 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 25836 (mod 2097152): B = 476220178 (mod 38654705664), clock 32, endpoint 4772963 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨476220178, 38654705664⟩, 32, [], 32⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476220178 38654705664 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 25875 (mod 2097152): B = 476939026 (mod 38654705664), clock 32, endpoint 14340503 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨476939026, 38654705664⟩, 32, [], 32⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476939026 38654705664 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 26139 (mod 2097152): B = 481805074 (mod 38654705664), clock 32, endpoint 14486813 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨481805074, 38654705664⟩, 32, [], 32⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481805074 38654705664 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 26382 (mod 2097152): B = 486284050 (mod 38654705664), clock 32, endpoint 1624610 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨486284050, 38654705664⟩, 32, [], 32⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486284050 38654705664 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 26496 (mod 2097152): B = 488385298 (mod 38654705664), clock 32, endpoint 1631630 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨488385298, 38654705664⟩, 32, [], 32⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488385298 38654705664 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 26505 (mod 2097152): B = 488551186 (mod 38654705664), clock 32, endpoint 44068961 + 3486784401 z. -/
def route109 : Chain :=
  ⟨⟨488551186, 38654705664⟩, 32, [], 32⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488551186 38654705664 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 26746 (mod 2097152): B = 492993298 (mod 38654705664), clock 32, endpoint 4941074 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨492993298, 38654705664⟩, 32, [], 32⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492993298 38654705664 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 26895 (mod 2097152): B = 495739666 (mod 38654705664), clock 32, endpoint 1656200 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨495739666, 38654705664⟩, 32, [], 32⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495739666 38654705664 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 26945 (mod 2097152): B = 496661266 (mod 38654705664), clock 32, endpoint 44800517 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨496661266, 38654705664⟩, 32, [], 32⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 496661266 38654705664 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 27180 (mod 2097152): B = 500992786 (mod 38654705664), clock 32, endpoint 1673750 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨500992786, 38654705664⟩, 32, [], 32⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500992786 38654705664 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 27226 (mod 2097152): B = 501840658 (mod 38654705664), clock 32, endpoint 15089240 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨501840658, 38654705664⟩, 32, [], 32⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501840658 38654705664 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 27674 (mod 2097152): B = 510098194 (mod 38654705664), clock 32, endpoint 1704170 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨510098194, 38654705664⟩, 32, [], 32⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510098194 38654705664 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 27779 (mod 2097152): B = 512033554 (mod 38654705664), clock 32, endpoint 15395717 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨512033554, 38654705664⟩, 32, [], 32⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512033554 38654705664 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 27919 (mod 2097152): B = 514614034 (mod 38654705664), clock 32, endpoint 573086 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨514614034, 38654705664⟩, 32, [], 32⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514614034 38654705664 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 28516 (mod 2097152): B = 525617938 (mod 38654705664), clock 32, endpoint 15804173 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨525617938, 38654705664⟩, 32, [], 32⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525617938 38654705664 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 29308 (mod 2097152): B = 540216082 (mod 38654705664), clock 32, endpoint 16243103 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨540216082, 38654705664⟩, 32, [], 32⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540216082 38654705664 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 29532 (mod 2097152): B = 544344850 (mod 38654705664), clock 32, endpoint 16367246 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨544344850, 38654705664⟩, 32, [], 32⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544344850 38654705664 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 29605 (mod 2097152): B = 545690386 (mod 38654705664), clock 32, endpoint 49223108 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨545690386, 38654705664⟩, 32, [], 32⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545690386 38654705664 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 29624 (mod 2097152): B = 546040594 (mod 38654705664), clock 32, endpoint 16418234 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨546040594, 38654705664⟩, 32, [], 32⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546040594 38654705664 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 29641 (mod 2097152): B = 546353938 (mod 38654705664), clock 32, endpoint 147848888 + 10460353203 z. -/
def route123 : Chain :=
  ⟨⟨546353938, 38654705664⟩, 32, [], 32⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546353938 38654705664 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 29716 (mod 2097152): B = 547736338 (mod 38654705664), clock 32, endpoint 5489741 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨547736338, 38654705664⟩, 32, [], 32⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547736338 38654705664 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 30511 (mod 2097152): B = 562389778 (mod 38654705664), clock 32, endpoint 1878869 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨562389778, 38654705664⟩, 32, [], 32⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562389778 38654705664 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 30606 (mod 2097152): B = 564140818 (mod 38654705664), clock 32, endpoint 1884719 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨564140818, 38654705664⟩, 32, [], 32⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564140818 38654705664 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 30860 (mod 2097152): B = 568822546 (mod 38654705664), clock 32, endpoint 1900361 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨568822546, 38654705664⟩, 32, [], 32⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568822546 38654705664 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 30942 (mod 2097152): B = 570333970 (mod 38654705664), clock 32, endpoint 1905410 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨570333970, 38654705664⟩, 32, [], 32⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570333970 38654705664 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 30992 (mod 2097152): B = 571255570 (mod 38654705664), clock 32, endpoint 17176394 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨571255570, 38654705664⟩, 32, [], 32⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571255570 38654705664 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 31013 (mod 2097152): B = 571642642 (mod 38654705664), clock 32, endpoint 51564089 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨571642642, 38654705664⟩, 32, [], 32⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571642642 38654705664 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 31176 (mod 2097152): B = 574647058 (mod 38654705664), clock 32, endpoint 1919819 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨574647058, 38654705664⟩, 32, [], 32⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574647058 38654705664 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 31284 (mod 2097152): B = 576637714 (mod 38654705664), clock 32, endpoint 1926470 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨576637714, 38654705664⟩, 32, [], 32⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 576637714 38654705664 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 31737 (mod 2097152): B = 584987410 (mod 38654705664), clock 32, endpoint 17589278 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨584987410, 38654705664⟩, 32, [], 32⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584987410 38654705664 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 31795 (mod 2097152): B = 586056466 (mod 38654705664), clock 32, endpoint 52864265 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨586056466, 38654705664⟩, 32, [], 32⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586056466 38654705664 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 33209 (mod 2097152): B = 612119314 (mod 38654705664), clock 32, endpoint 18405074 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨612119314, 38654705664⟩, 32, [], 32⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612119314 38654705664 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 33361 (mod 2097152): B = 614920978 (mod 38654705664), clock 32, endpoint 18489314 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨614920978, 38654705664⟩, 32, [], 32⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614920978 38654705664 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 33505 (mod 2097152): B = 617575186 (mod 38654705664), clock 32, endpoint 6189707 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨617575186, 38654705664⟩, 32, [], 32⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617575186 38654705664 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 33532 (mod 2097152): B = 618072850 (mod 38654705664), clock 32, endpoint 18584084 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨618072850, 38654705664⟩, 32, [], 32⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618072850 38654705664 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 33560 (mod 2097152): B = 618588946 (mod 38654705664), clock 32, endpoint 6199868 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨618588946, 38654705664⟩, 32, [], 32⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618588946 38654705664 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 33677 (mod 2097152): B = 620745490 (mod 38654705664), clock 32, endpoint 18664445 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨620745490, 38654705664⟩, 32, [], 32⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 620745490 38654705664 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 33703 (mod 2097152): B = 621224722 (mod 38654705664), clock 32, endpoint 2075429 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨621224722, 38654705664⟩, 32, [], 32⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621224722 38654705664 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 33734 (mod 2097152): B = 621796114 (mod 38654705664), clock 32, endpoint 18696035 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨621796114, 38654705664⟩, 32, [], 32⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621796114 38654705664 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 33752 (mod 2097152): B = 622127890 (mod 38654705664), clock 32, endpoint 6235337 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨622127890, 38654705664⟩, 32, [], 32⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 622127890 38654705664 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 34018 (mod 2097152): B = 627030802 (mod 38654705664), clock 32, endpoint 6284477 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨627030802, 38654705664⟩, 32, [], 32⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627030802 38654705664 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 34529 (mod 2097152): B = 636449554 (mod 38654705664), clock 32, endpoint 172229672 + 10460353203 z. -/
def route145 : Chain :=
  ⟨⟨636449554, 38654705664⟩, 32, [], 32⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 636449554 38654705664 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 34579 (mod 2097152): B = 637371154 (mod 38654705664), clock 32, endpoint 19164341 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨637371154, 38654705664⟩, 32, [], 32⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637371154 38654705664 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 34780 (mod 2097152): B = 641075986 (mod 38654705664), clock 32, endpoint 6425246 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨641075986, 38654705664⟩, 32, [], 32⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 641075986 38654705664 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 34836 (mod 2097152): B = 642108178 (mod 38654705664), clock 32, endpoint 19306775 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨642108178, 38654705664⟩, 32, [], 32⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642108178 38654705664 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 35248 (mod 2097152): B = 649702162 (mod 38654705664), clock 32, endpoint 2170568 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨649702162, 38654705664⟩, 32, [], 32⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649702162 38654705664 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 35308 (mod 2097152): B = 650808082 (mod 38654705664), clock 32, endpoint 6522788 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨650808082, 38654705664⟩, 32, [], 32⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650808082 38654705664 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 35422 (mod 2097152): B = 652909330 (mod 38654705664), clock 32, endpoint 6543848 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨652909330, 38654705664⟩, 32, [], 32⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652909330 38654705664 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 35675 (mod 2097152): B = 657572626 (mod 38654705664), clock 32, endpoint 59315267 + 3486784401 z. -/
def route152 : Chain :=
  ⟨⟨657572626, 38654705664⟩, 32, [], 32⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 657572626 38654705664 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 35733 (mod 2097152): B = 658641682 (mod 38654705664), clock 32, endpoint 19803899 + 1162261467 z. -/
def route153 : Chain :=
  ⟨⟨658641682, 38654705664⟩, 32, [], 32⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658641682 38654705664 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 35753 (mod 2097152): B = 659010322 (mod 38654705664), clock 32, endpoint 59444948 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨659010322, 38654705664⟩, 32, [], 32⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659010322 38654705664 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 35816 (mod 2097152): B = 660171538 (mod 38654705664), clock 32, endpoint 19849898 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨660171538, 38654705664⟩, 32, [], 32⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660171538 38654705664 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 35892 (mod 2097152): B = 661572370 (mod 38654705664), clock 32, endpoint 736742 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨661572370, 38654705664⟩, 32, [], 32⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661572370 38654705664 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 35919 (mod 2097152): B = 662070034 (mod 38654705664), clock 32, endpoint 19906985 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨662070034, 38654705664⟩, 32, [], 32⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 662070034 38654705664 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 36025 (mod 2097152): B = 664023826 (mod 38654705664), clock 32, endpoint 19965728 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨664023826, 38654705664⟩, 32, [], 32⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 664023826 38654705664 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 37653 (mod 2097152): B = 694031122 (mod 38654705664), clock 32, endpoint 6955994 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨694031122, 38654705664⟩, 32, [], 32⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694031122 38654705664 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 37687 (mod 2097152): B = 694657810 (mod 38654705664), clock 32, endpoint 20886824 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨694657810, 38654705664⟩, 32, [], 32⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694657810 38654705664 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 37741 (mod 2097152): B = 695653138 (mod 38654705664), clock 32, endpoint 774695 + 43046721 z. -/
def route161 : Chain :=
  ⟨⟨695653138, 38654705664⟩, 32, [], 32⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695653138 38654705664 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 37988 (mod 2097152): B = 700205842 (mod 38654705664), clock 32, endpoint 259922 + 14348907 z. -/
def route162 : Chain :=
  ⟨⟨700205842, 38654705664⟩, 32, [], 32⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700205842 38654705664 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 38033 (mod 2097152): B = 701035282 (mod 38654705664), clock 32, endpoint 7026194 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨701035282, 38654705664⟩, 32, [], 32⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 701035282 38654705664 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 38370 (mod 2097152): B = 707246866 (mod 38654705664), clock 32, endpoint 2362817 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨707246866, 38654705664⟩, 32, [], 32⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 707246866 38654705664 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 38436 (mod 2097152): B = 708463378 (mod 38654705664), clock 32, endpoint 5176368200 + 282429536481 z. -/
def route165 : Chain :=
  ⟨⟨708463378, 38654705664⟩, 32, [], 32⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708463378 38654705664 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 38675 (mod 2097152): B = 712868626 (mod 38654705664), clock 32, endpoint 64303148 + 3486784401 z. -/
def route166 : Chain :=
  ⟨⟨712868626, 38654705664⟩, 32, [], 32⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 712868626 38654705664 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 38681 (mod 2097152): B = 712979218 (mod 38654705664), clock 32, endpoint 7145903 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨712979218, 38654705664⟩, 32, [], 32⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 712979218 38654705664 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 38753 (mod 2097152): B = 714306322 (mod 38654705664), clock 32, endpoint 7159205 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨714306322, 38654705664⟩, 32, [], 32⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 714306322 38654705664 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 39038 (mod 2097152): B = 719559442 (mod 38654705664), clock 32, endpoint 7211855 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨719559442, 38654705664⟩, 32, [], 32⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 719559442 38654705664 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 39957 (mod 2097152): B = 736498450 (mod 38654705664), clock 32, endpoint 22144880 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨736498450, 38654705664⟩, 32, [], 32⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736498450 38654705664 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 40072 (mod 2097152): B = 738618130 (mod 38654705664), clock 32, endpoint 66625841 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨738618130, 38654705664⟩, 32, [], 32⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 738618130 38654705664 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 41296 (mod 2097152): B = 761178898 (mod 38654705664), clock 32, endpoint 22886966 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨761178898, 38654705664⟩, 32, [], 32⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761178898 38654705664 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 41365 (mod 2097152): B = 762450706 (mod 38654705664), clock 32, endpoint 22925207 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨762450706, 38654705664⟩, 32, [], 32⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762450706 38654705664 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 41520 (mod 2097152): B = 765307666 (mod 38654705664), clock 32, endpoint 23011109 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨765307666, 38654705664⟩, 32, [], 32⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 765307666 38654705664 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 41801 (mod 2097152): B = 770487058 (mod 38654705664), clock 32, endpoint 208501571 + 10460353203 z. -/
def route175 : Chain :=
  ⟨⟨770487058, 38654705664⟩, 32, [], 32⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 770487058 38654705664 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 41904 (mod 2097152): B = 772385554 (mod 38654705664), clock 32, endpoint 2580437 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨772385554, 38654705664⟩, 32, [], 32⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772385554 38654705664 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 41969 (mod 2097152): B = 773583634 (mod 38654705664), clock 32, endpoint 69779846 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨773583634, 38654705664⟩, 32, [], 32⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 773583634 38654705664 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 42552 (mod 2097152): B = 784329490 (mod 38654705664), clock 32, endpoint 23583053 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨784329490, 38654705664⟩, 32, [], 32⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784329490 38654705664 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 42588 (mod 2097152): B = 784993042 (mod 38654705664), clock 32, endpoint 2622557 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨784993042, 38654705664⟩, 32, [], 32⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784993042 38654705664 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 42734 (mod 2097152): B = 787684114 (mod 38654705664), clock 32, endpoint 2631548 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨787684114, 38654705664⟩, 32, [], 32⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 787684114 38654705664 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 42755 (mod 2097152): B = 788071186 (mod 38654705664), clock 32, endpoint 71086673 + 3486784401 z. -/
def route181 : Chain :=
  ⟨⟨788071186, 38654705664⟩, 32, [], 32⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788071186 38654705664 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 42812 (mod 2097152): B = 789121810 (mod 38654705664), clock 32, endpoint 71181443 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨789121810, 38654705664⟩, 32, [], 32⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789121810 38654705664 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 43187 (mod 2097152): B = 796033810 (mod 38654705664), clock 32, endpoint 71804927 + 3486784401 z. -/
def route183 : Chain :=
  ⟨⟨796033810, 38654705664⟩, 32, [], 32⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796033810 38654705664 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 43257 (mod 2097152): B = 797324050 (mod 38654705664), clock 32, endpoint 215763932 + 10460353203 z. -/
def route184 : Chain :=
  ⟨⟨797324050, 38654705664⟩, 32, [], 32⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797324050 38654705664 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 43345 (mod 2097152): B = 798946066 (mod 38654705664), clock 32, endpoint 24022541 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨798946066, 38654705664⟩, 32, [], 32⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798946066 38654705664 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 43765 (mod 2097152): B = 806687506 (mod 38654705664), clock 32, endpoint 72765926 + 3486784401 z. -/
def route186 : Chain :=
  ⟨⟨806687506, 38654705664⟩, 32, [], 32⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806687506 38654705664 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 43896 (mod 2097152): B = 809102098 (mod 38654705664), clock 32, endpoint 24327911 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨809102098, 38654705664⟩, 32, [], 32⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809102098 38654705664 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 45603 (mod 2097152): B = 840565522 (mod 38654705664), clock 32, endpoint 25273946 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨840565522, 38654705664⟩, 32, [], 32⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840565522 38654705664 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 45662 (mod 2097152): B = 841653010 (mod 38654705664), clock 32, endpoint 8435549 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨841653010, 38654705664⟩, 32, [], 32⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841653010 38654705664 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 46515 (mod 2097152): B = 857375506 (mod 38654705664), clock 32, endpoint 77338154 + 3486784401 z. -/
def route190 : Chain :=
  ⟨⟨857375506, 38654705664⟩, 32, [], 32⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857375506 38654705664 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 46774 (mod 2097152): B = 862149394 (mod 38654705664), clock 32, endpoint 2880326 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨862149394, 38654705664⟩, 32, [], 32⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 862149394 38654705664 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 46863 (mod 2097152): B = 863789842 (mod 38654705664), clock 32, endpoint 2885807 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨863789842, 38654705664⟩, 32, [], 32⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863789842 38654705664 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 47816 (mod 2097152): B = 881355538 (mod 38654705664), clock 32, endpoint 26500412 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨881355538, 38654705664⟩, 32, [], 32⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881355538 38654705664 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 47817 (mod 2097152): B = 881373970 (mod 38654705664), clock 32, endpoint 79502897 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨881373970, 38654705664⟩, 32, [], 32⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881373970 38654705664 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 48148 (mod 2097152): B = 887474962 (mod 38654705664), clock 32, endpoint 2964935 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨887474962, 38654705664⟩, 32, [], 32⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 887474962 38654705664 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 49193 (mod 2097152): B = 906736402 (mod 38654705664), clock 32, endpoint 27263558 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨906736402, 38654705664⟩, 32, [], 32⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 906736402 38654705664 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 49545 (mod 2097152): B = 913224466 (mod 38654705664), clock 32, endpoint 247127753 + 10460353203 z. -/
def route197 : Chain :=
  ⟨⟨913224466, 38654705664⟩, 32, [], 32⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913224466 38654705664 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 49793 (mod 2097152): B = 917795602 (mod 38654705664), clock 32, endpoint 9198695 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨917795602, 38654705664⟩, 32, [], 32⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 917795602 38654705664 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 50344 (mod 2097152): B = 927951634 (mod 38654705664), clock 32, endpoint 83704358 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨927951634, 38654705664⟩, 32, [], 32⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927951634 38654705664 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 50356 (mod 2097152): B = 928172818 (mod 38654705664), clock 32, endpoint 1033634 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨928172818, 38654705664⟩, 32, [], 32⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928172818 38654705664 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 50373 (mod 2097152): B = 928486162 (mod 38654705664), clock 32, endpoint 27917525 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨928486162, 38654705664⟩, 32, [], 32⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 928486162 38654705664 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 50453 (mod 2097152): B = 929960722 (mod 38654705664), clock 32, endpoint 3106874 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨929960722, 38654705664⟩, 32, [], 32⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929960722 38654705664 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 50782 (mod 2097152): B = 936024850 (mod 38654705664), clock 32, endpoint 28144199 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨936024850, 38654705664⟩, 32, [], 32⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936024850 38654705664 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 50785 (mod 2097152): B = 936080146 (mod 38654705664), clock 32, endpoint 84437579 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨936080146, 38654705664⟩, 32, [], 32⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936080146 38654705664 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 50798 (mod 2097152): B = 936319762 (mod 38654705664), clock 32, endpoint 9384356 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨936319762, 38654705664⟩, 32, [], 32⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936319762 38654705664 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 50814 (mod 2097152): B = 936614674 (mod 38654705664), clock 32, endpoint 3129104 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨936614674, 38654705664⟩, 32, [], 32⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936614674 38654705664 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 50917 (mod 2097152): B = 938513170 (mod 38654705664), clock 32, endpoint 84657044 + 3486784401 z. -/
def route207 : Chain :=
  ⟨⟨938513170, 38654705664⟩, 32, [], 32⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938513170 38654705664 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 51657 (mod 2097152): B = 952152850 (mod 38654705664), clock 32, endpoint 85887389 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨952152850, 38654705664⟩, 32, [], 32⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 952152850 38654705664 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 51764 (mod 2097152): B = 954125074 (mod 38654705664), clock 32, endpoint 3187604 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨954125074, 38654705664⟩, 32, [], 32⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954125074 38654705664 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 52078 (mod 2097152): B = 959912722 (mod 38654705664), clock 32, endpoint 28862453 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨959912722, 38654705664⟩, 32, [], 32⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959912722 38654705664 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 52101 (mod 2097152): B = 960336658 (mod 38654705664), clock 32, endpoint 86625596 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨960336658, 38654705664⟩, 32, [], 32⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960336658 38654705664 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 53060 (mod 2097152): B = 978012946 (mod 38654705664), clock 32, endpoint 1089137 + 43046721 z. -/
def route212 : Chain :=
  ⟨⟨978012946, 38654705664⟩, 32, [], 32⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978012946 38654705664 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 53065 (mod 2097152): B = 978105106 (mod 38654705664), clock 32, endpoint 88228370 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨978105106, 38654705664⟩, 32, [], 32⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978105106 38654705664 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 53113 (mod 2097152): B = 978989842 (mod 38654705664), clock 32, endpoint 29436059 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨978989842, 38654705664⟩, 32, [], 32⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978989842 38654705664 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 53322 (mod 2097152): B = 982842130 (mod 38654705664), clock 32, endpoint 3283544 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨982842130, 38654705664⟩, 32, [], 32⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 982842130 38654705664 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 53333 (mod 2097152): B = 983044882 (mod 38654705664), clock 32, endpoint 9852662 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨983044882, 38654705664⟩, 32, [], 32⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983044882 38654705664 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 53457 (mod 2097152): B = 985330450 (mod 38654705664), clock 32, endpoint 88880120 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨985330450, 38654705664⟩, 32, [], 32⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 985330450 38654705664 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 53542 (mod 2097152): B = 986897170 (mod 38654705664), clock 32, endpoint 9891272 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨986897170, 38654705664⟩, 32, [], 32⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 986897170 38654705664 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 53751 (mod 2097152): B = 990749458 (mod 38654705664), clock 32, endpoint 9929882 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨990749458, 38654705664⟩, 32, [], 32⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990749458 38654705664 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 53752 (mod 2097152): B = 990767890 (mod 38654705664), clock 32, endpoint 29790200 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨990767890, 38654705664⟩, 32, [], 32⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 990767890 38654705664 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 53809 (mod 2097152): B = 991818514 (mod 38654705664), clock 32, endpoint 29821790 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨991818514, 38654705664⟩, 32, [], 32⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991818514 38654705664 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 54095 (mod 2097152): B = 997090066 (mod 38654705664), clock 32, endpoint 3331145 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨997090066, 38654705664⟩, 32, [], 32⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 997090066 38654705664 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 54772 (mod 2097152): B = 1009568530 (mod 38654705664), clock 32, endpoint 3372833 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨1009568530, 38654705664⟩, 32, [], 32⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1009568530 38654705664 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 56456 (mod 2097152): B = 1040608018 (mod 38654705664), clock 32, endpoint 281599031 + 10460353203 z. -/
def route224 : Chain :=
  ⟨⟨1040608018, 38654705664⟩, 32, [], 32⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040608018 38654705664 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 56760 (mod 2097152): B = 1046211346 (mod 38654705664), clock 32, endpoint 283115351 + 10460353203 z. -/
def route225 : Chain :=
  ⟨⟨1046211346, 38654705664⟩, 32, [], 32⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046211346 38654705664 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 57232 (mod 2097152): B = 1054911250 (mod 38654705664), clock 32, endpoint 10572950 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨1054911250, 38654705664⟩, 32, [], 32⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054911250 38654705664 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 57353 (mod 2097152): B = 1057141522 (mod 38654705664), clock 32, endpoint 95357720 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨1057141522, 38654705664⟩, 32, [], 32⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057141522 38654705664 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 57588 (mod 2097152): B = 1061473042 (mod 38654705664), clock 32, endpoint 1182080 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨1061473042, 38654705664⟩, 32, [], 32⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061473042 38654705664 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 57596 (mod 2097152): B = 1061620498 (mod 38654705664), clock 32, endpoint 31920581 + 1162261467 z. -/
def route229 : Chain :=
  ⟨⟨1061620498, 38654705664⟩, 32, [], 32⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061620498 38654705664 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 57622 (mod 2097152): B = 1062099730 (mod 38654705664), clock 32, endpoint 3548333 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨1062099730, 38654705664⟩, 32, [], 32⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062099730 38654705664 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 57921 (mod 2097152): B = 1067610898 (mod 38654705664), clock 32, endpoint 32100698 + 1162261467 z. -/
def route231 : Chain :=
  ⟨⟨1067610898, 38654705664⟩, 32, [], 32⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1067610898 38654705664 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 58106 (mod 2097152): B = 1071020818 (mod 38654705664), clock 32, endpoint 10734410 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨1071020818, 38654705664⟩, 32, [], 32⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071020818 38654705664 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 58334 (mod 2097152): B = 1075223314 (mod 38654705664), clock 32, endpoint 10776530 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨1075223314, 38654705664⟩, 32, [], 32⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1075223314 38654705664 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 58420 (mod 2097152): B = 1076808466 (mod 38654705664), clock 32, endpoint 3597473 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨1076808466, 38654705664⟩, 32, [], 32⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1076808466 38654705664 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 58598 (mod 2097152): B = 1080089362 (mod 38654705664), clock 32, endpoint 97427693 + 3486784401 z. -/
def route235 : Chain :=
  ⟨⟨1080089362, 38654705664⟩, 32, [], 32⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080089362 38654705664 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 58625 (mod 2097152): B = 1080587026 (mod 38654705664), clock 32, endpoint 97472585 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨1080587026, 38654705664⟩, 32, [], 32⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1080587026 38654705664 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 58714 (mod 2097152): B = 1082227474 (mod 38654705664), clock 32, endpoint 10846730 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨1082227474, 38654705664⟩, 32, [], 32⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082227474 38654705664 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 58758 (mod 2097152): B = 1083038482 (mod 38654705664), clock 32, endpoint 97693715 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨1083038482, 38654705664⟩, 32, [], 32⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083038482 38654705664 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 58872 (mod 2097152): B = 1085139730 (mod 38654705664), clock 32, endpoint 97883255 + 3486784401 z. -/
def route239 : Chain :=
  ⟨⟨1085139730, 38654705664⟩, 32, [], 32⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085139730 38654705664 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 59452 (mod 2097152): B = 1095830290 (mod 38654705664), clock 32, endpoint 98847578 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨1095830290, 38654705664⟩, 32, [], 32⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1095830290 38654705664 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 59621 (mod 2097152): B = 1098945298 (mod 38654705664), clock 32, endpoint 33042854 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨1098945298, 38654705664⟩, 32, [], 32⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098945298 38654705664 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 59834 (mod 2097152): B = 1102871314 (mod 38654705664), clock 32, endpoint 3684548 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨1102871314, 38654705664⟩, 32, [], 32⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1102871314 38654705664 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 59881 (mod 2097152): B = 1103737618 (mod 38654705664), clock 32, endpoint 99560846 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨1103737618, 38654705664⟩, 32, [], 32⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1103737618 38654705664 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 59908 (mod 2097152): B = 1104235282 (mod 38654705664), clock 32, endpoint 3689102 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨1104235282, 38654705664⟩, 32, [], 32⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104235282 38654705664 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 59925 (mod 2097152): B = 1104548626 (mod 38654705664), clock 32, endpoint 33211334 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨1104548626, 38654705664⟩, 32, [], 32⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104548626 38654705664 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 59944 (mod 2097152): B = 1104898834 (mod 38654705664), clock 32, endpoint 33221864 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨1104898834, 38654705664⟩, 32, [], 32⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1104898834 38654705664 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 60145 (mod 2097152): B = 1108603666 (mod 38654705664), clock 32, endpoint 11111087 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨1108603666, 38654705664⟩, 32, [], 32⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108603666 38654705664 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 60984 (mod 2097152): B = 1124068114 (mod 38654705664), clock 32, endpoint 33798242 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨1124068114, 38654705664⟩, 32, [], 32⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1124068114 38654705664 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 61211 (mod 2097152): B = 1128252178 (mod 38654705664), clock 32, endpoint 11308016 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨1128252178, 38654705664⟩, 32, [], 32⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1128252178 38654705664 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 61401 (mod 2097152): B = 1131754258 (mod 38654705664), clock 32, endpoint 11343116 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨1131754258, 38654705664⟩, 32, [], 32⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131754258 38654705664 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 61836 (mod 2097152): B = 1139772178 (mod 38654705664), clock 32, endpoint 11423477 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨1139772178, 38654705664⟩, 32, [], 32⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1139772178 38654705664 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 61933 (mod 2097152): B = 1141560082 (mod 38654705664), clock 32, endpoint 11441396 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨1141560082, 38654705664⟩, 32, [], 32⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141560082 38654705664 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 62099 (mod 2097152): B = 1144619794 (mod 38654705664), clock 32, endpoint 3824021 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨1144619794, 38654705664⟩, 32, [], 32⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1144619794 38654705664 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 62608 (mod 2097152): B = 1154001682 (mod 38654705664), clock 32, endpoint 34698278 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨1154001682, 38654705664⟩, 32, [], 32⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1154001682 38654705664 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 62716 (mod 2097152): B = 1155992338 (mod 38654705664), clock 32, endpoint 104274398 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨1155992338, 38654705664⟩, 32, [], 32⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155992338 38654705664 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 62840 (mod 2097152): B = 1158277906 (mod 38654705664), clock 32, endpoint 3869651 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨1158277906, 38654705664⟩, 32, [], 32⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158277906 38654705664 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 63153 (mod 2097152): B = 1164047122 (mod 38654705664), clock 32, endpoint 105000968 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨1164047122, 38654705664⟩, 32, [], 32⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1164047122 38654705664 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 63629 (mod 2097152): B = 1172820754 (mod 38654705664), clock 32, endpoint 35264126 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨1172820754, 38654705664⟩, 32, [], 32⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172820754 38654705664 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 63712 (mod 2097152): B = 1174350610 (mod 38654705664), clock 32, endpoint 35310125 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨1174350610, 38654705664⟩, 32, [], 32⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174350610 38654705664 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 63724 (mod 2097152): B = 1174571794 (mod 38654705664), clock 32, endpoint 35316776 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨1174571794, 38654705664⟩, 32, [], 32⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1174571794 38654705664 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 63934 (mod 2097152): B = 1178442514 (mod 38654705664), clock 32, endpoint 437447 + 14348907 z. -/
def route261 : Chain :=
  ⟨⟨1178442514, 38654705664⟩, 32, [], 32⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178442514 38654705664 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 63989 (mod 2097152): B = 1179456274 (mod 38654705664), clock 32, endpoint 11821214 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨1179456274, 38654705664⟩, 32, [], 32⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179456274 38654705664 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 64201 (mod 2097152): B = 1183363858 (mod 38654705664), clock 32, endpoint 320230199 + 10460353203 z. -/
def route263 : Chain :=
  ⟨⟨1183363858, 38654705664⟩, 32, [], 32⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1183363858 38654705664 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 64749 (mod 2097152): B = 1193464594 (mod 38654705664), clock 32, endpoint 107654528 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨1193464594, 38654705664⟩, 32, [], 32⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1193464594 38654705664 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 65224 (mod 2097152): B = 1202219794 (mod 38654705664), clock 32, endpoint 12049364 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨1202219794, 38654705664⟩, 32, [], 32⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1202219794 38654705664 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 65376 (mod 2097152): B = 1205021458 (mod 38654705664), clock 32, endpoint 12077444 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨1205021458, 38654705664⟩, 32, [], 32⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205021458 38654705664 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 65378 (mod 2097152): B = 1205058322 (mod 38654705664), clock 32, endpoint 12077813 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨1205058322, 38654705664⟩, 32, [], 32⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205058322 38654705664 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 65496 (mod 2097152): B = 1207233298 (mod 38654705664), clock 32, endpoint 36298835 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨1207233298, 38654705664⟩, 32, [], 32⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207233298 38654705664 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 65564 (mod 2097152): B = 1208486674 (mod 38654705664), clock 32, endpoint 36336521 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨1208486674, 38654705664⟩, 32, [], 32⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208486674 38654705664 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 66133 (mod 2097152): B = 1218974482 (mod 38654705664), clock 32, endpoint 4072430 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨1218974482, 38654705664⟩, 32, [], 32⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1218974482 38654705664 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 66404 (mod 2097152): B = 1223969554 (mod 38654705664), clock 32, endpoint 12267353 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨1223969554, 38654705664⟩, 32, [], 32⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1223969554 38654705664 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 66543 (mod 2097152): B = 1226531602 (mod 38654705664), clock 32, endpoint 36879092 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨1226531602, 38654705664⟩, 32, [], 32⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1226531602 38654705664 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 66744 (mod 2097152): B = 1230236434 (mod 38654705664), clock 32, endpoint 12330164 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨1230236434, 38654705664⟩, 32, [], 32⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230236434 38654705664 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 66757 (mod 2097152): B = 1230476050 (mod 38654705664), clock 32, endpoint 110993078 + 3486784401 z. -/
def route274 : Chain :=
  ⟨⟨1230476050, 38654705664⟩, 32, [], 32⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230476050 38654705664 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 67444 (mod 2097152): B = 1243138834 (mod 38654705664), clock 32, endpoint 4153160 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨1243138834, 38654705664⟩, 32, [], 32⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1243138834 38654705664 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 67708 (mod 2097152): B = 1248004882 (mod 38654705664), clock 32, endpoint 37524746 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨1248004882, 38654705664⟩, 32, [], 32⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248004882 38654705664 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 67721 (mod 2097152): B = 1248244498 (mod 38654705664), clock 32, endpoint 337787552 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨1248244498, 38654705664⟩, 32, [], 32⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1248244498 38654705664 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 68156 (mod 2097152): B = 1256262418 (mod 38654705664), clock 32, endpoint 12591011 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨1256262418, 38654705664⟩, 32, [], 32⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256262418 38654705664 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 68232 (mod 2097152): B = 1257663250 (mod 38654705664), clock 32, endpoint 12605051 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨1257663250, 38654705664⟩, 32, [], 32⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1257663250 38654705664 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 68921 (mod 2097152): B = 1270362898 (mod 38654705664), clock 32, endpoint 114591005 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨1270362898, 38654705664⟩, 32, [], 32⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270362898 38654705664 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 69432 (mod 2097152): B = 1279781650 (mod 38654705664), clock 32, endpoint 38480204 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨1279781650, 38654705664⟩, 32, [], 32⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1279781650 38654705664 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 69583 (mod 2097152): B = 1282564882 (mod 38654705664), clock 32, endpoint 12854630 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨1282564882, 38654705664⟩, 32, [], 32⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282564882 38654705664 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 69584 (mod 2097152): B = 1282583314 (mod 38654705664), clock 32, endpoint 38564444 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨1282583314, 38654705664⟩, 32, [], 32⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282583314 38654705664 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 69929 (mod 2097152): B = 1288942354 (mod 38654705664), clock 32, endpoint 9417621674 + 282429536481 z. -/
def route284 : Chain :=
  ⟨⟨1288942354, 38654705664⟩, 32, [], 32⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1288942354 38654705664 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 70277 (mod 2097152): B = 1295356690 (mod 38654705664), clock 32, endpoint 38948510 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨1295356690, 38654705664⟩, 32, [], 32⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1295356690 38654705664 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 70377 (mod 2097152): B = 1297199890 (mod 38654705664), clock 32, endpoint 117011792 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨1297199890, 38654705664⟩, 32, [], 32⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1297199890 38654705664 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 70433 (mod 2097152): B = 1298232082 (mod 38654705664), clock 32, endpoint 4337219 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨1298232082, 38654705664⟩, 32, [], 32⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298232082 38654705664 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 70702 (mod 2097152): B = 1303190290 (mod 38654705664), clock 32, endpoint 13061351 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨1303190290, 38654705664⟩, 32, [], 32⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303190290 38654705664 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 70927 (mod 2097152): B = 1307337490 (mod 38654705664), clock 32, endpoint 4367639 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨1307337490, 38654705664⟩, 32, [], 32⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1307337490 38654705664 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 71045 (mod 2097152): B = 1309512466 (mod 38654705664), clock 32, endpoint 118122428 + 3486784401 z. -/
def route290 : Chain :=
  ⟨⟨1309512466, 38654705664⟩, 32, [], 32⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309512466 38654705664 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 71121 (mod 2097152): B = 1310913298 (mod 38654705664), clock 32, endpoint 118248788 + 3486784401 z. -/
def route291 : Chain :=
  ⟨⟨1310913298, 38654705664⟩, 32, [], 32⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1310913298 38654705664 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 71288 (mod 2097152): B = 1313991442 (mod 38654705664), clock 32, endpoint 118526447 + 3486784401 z. -/
def route292 : Chain :=
  ⟨⟨1313991442, 38654705664⟩, 32, [], 32⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313991442 38654705664 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 71336 (mod 2097152): B = 1314876178 (mod 38654705664), clock 32, endpoint 39535418 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨1314876178, 38654705664⟩, 32, [], 32⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1314876178 38654705664 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 71545 (mod 2097152): B = 1318728466 (mod 38654705664), clock 32, endpoint 39651248 + 1162261467 z. -/
def route294 : Chain :=
  ⟨⟨1318728466, 38654705664⟩, 32, [], 32⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318728466 38654705664 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 71641 (mod 2097152): B = 1320497938 (mod 38654705664), clock 32, endpoint 119113355 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨1320497938, 38654705664⟩, 32, [], 32⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1320497938 38654705664 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 71761 (mod 2097152): B = 1322709778 (mod 38654705664), clock 32, endpoint 39770957 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨1322709778, 38654705664⟩, 32, [], 32⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322709778 38654705664 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 71934 (mod 2097152): B = 1325898514 (mod 38654705664), clock 32, endpoint 4429649 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨1325898514, 38654705664⟩, 32, [], 32⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1325898514 38654705664 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 73013 (mod 2097152): B = 1345786642 (mod 38654705664), clock 32, endpoint 40464827 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨1345786642, 38654705664⟩, 32, [], 32⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345786642 38654705664 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 73617 (mod 2097152): B = 1356919570 (mod 38654705664), clock 32, endpoint 13599857 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨1356919570, 38654705664⟩, 32, [], 32⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356919570 38654705664 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 73710 (mod 2097152): B = 1358633746 (mod 38654705664), clock 32, endpoint 13617038 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨1358633746, 38654705664⟩, 32, [], 32⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358633746 38654705664 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 73788 (mod 2097152): B = 1360071442 (mod 38654705664), clock 32, endpoint 13631447 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨1360071442, 38654705664⟩, 32, [], 32⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360071442 38654705664 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 73807 (mod 2097152): B = 1360421650 (mod 38654705664), clock 32, endpoint 13634957 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨1360421650, 38654705664⟩, 32, [], 32⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360421650 38654705664 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 74334 (mod 2097152): B = 1370135314 (mod 38654705664), clock 32, endpoint 4577438 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨1370135314, 38654705664⟩, 32, [], 32⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1370135314 38654705664 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 74406 (mod 2097152): B = 1371462418 (mod 38654705664), clock 32, endpoint 41236841 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨1371462418, 38654705664⟩, 32, [], 32⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371462418 38654705664 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 74543 (mod 2097152): B = 1373987602 (mod 38654705664), clock 32, endpoint 4590308 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨1373987602, 38654705664⟩, 32, [], 32⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1373987602 38654705664 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 74816 (mod 2097152): B = 1379019538 (mod 38654705664), clock 32, endpoint 13821356 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨1379019538, 38654705664⟩, 32, [], 32⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379019538 38654705664 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 75027 (mod 2097152): B = 1382908690 (mod 38654705664), clock 32, endpoint 124743017 + 3486784401 z. -/
def route307 : Chain :=
  ⟨⟨1382908690, 38654705664⟩, 32, [], 32⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382908690 38654705664 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 75541 (mod 2097152): B = 1392382738 (mod 38654705664), clock 32, endpoint 41865869 + 1162261467 z. -/
def route308 : Chain :=
  ⟨⟨1392382738, 38654705664⟩, 32, [], 32⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392382738 38654705664 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 75569 (mod 2097152): B = 1392898834 (mod 38654705664), clock 32, endpoint 4653488 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨1392898834, 38654705664⟩, 32, [], 32⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392898834 38654705664 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 75624 (mod 2097152): B = 1393912594 (mod 38654705664), clock 32, endpoint 41911868 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨1393912594, 38654705664⟩, 32, [], 32⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1393912594 38654705664 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 75656 (mod 2097152): B = 1394502418 (mod 38654705664), clock 32, endpoint 125788808 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨1394502418, 38654705664⟩, 32, [], 32⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1394502418 38654705664 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 76265 (mod 2097152): B = 1405727506 (mod 38654705664), clock 32, endpoint 380404046 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨1405727506, 38654705664⟩, 32, [], 32⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405727506 38654705664 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 76873 (mod 2097152): B = 1416934162 (mod 38654705664), clock 32, endpoint 42604076 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨1416934162, 38654705664⟩, 32, [], 32⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416934162 38654705664 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 76884 (mod 2097152): B = 1417136914 (mod 38654705664), clock 32, endpoint 526052 + 14348907 z. -/
def route314 : Chain :=
  ⟨⟨1417136914, 38654705664⟩, 32, [], 32⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1417136914 38654705664 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 77032 (mod 2097152): B = 1419864850 (mod 38654705664), clock 32, endpoint 42692195 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨1419864850, 38654705664⟩, 32, [], 32⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1419864850 38654705664 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 77257 (mod 2097152): B = 1424012050 (mod 38654705664), clock 32, endpoint 128450675 + 3486784401 z. -/
def route316 : Chain :=
  ⟨⟨1424012050, 38654705664⟩, 32, [], 32⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424012050 38654705664 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 77269 (mod 2097152): B = 1424233234 (mod 38654705664), clock 32, endpoint 14274515 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨1424233234, 38654705664⟩, 32, [], 32⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424233234 38654705664 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 77366 (mod 2097152): B = 1426021138 (mod 38654705664), clock 32, endpoint 14292434 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨1426021138, 38654705664⟩, 32, [], 32⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426021138 38654705664 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 77461 (mod 2097152): B = 1427772178 (mod 38654705664), clock 32, endpoint 14309984 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨1427772178, 38654705664⟩, 32, [], 32⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427772178 38654705664 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 77549 (mod 2097152): B = 1429394194 (mod 38654705664), clock 32, endpoint 1591805 + 43046721 z. -/
def route320 : Chain :=
  ⟨⟨1429394194, 38654705664⟩, 32, [], 32⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1429394194 38654705664 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 77784 (mod 2097152): B = 1433725714 (mod 38654705664), clock 32, endpoint 14369654 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨1433725714, 38654705664⟩, 32, [], 32⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1433725714 38654705664 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 77841 (mod 2097152): B = 1434776338 (mod 38654705664), clock 32, endpoint 14380184 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨1434776338, 38654705664⟩, 32, [], 32⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1434776338 38654705664 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 78317 (mod 2097152): B = 1443549970 (mod 38654705664), clock 32, endpoint 43404356 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨1443549970, 38654705664⟩, 32, [], 32⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443549970 38654705664 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 78330 (mod 2097152): B = 1443789586 (mod 38654705664), clock 32, endpoint 4823507 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨1443789586, 38654705664⟩, 32, [], 32⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443789586 38654705664 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 78377 (mod 2097152): B = 1444655890 (mod 38654705664), clock 32, endpoint 130312820 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨1444655890, 38654705664⟩, 32, [], 32⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444655890 38654705664 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 78478 (mod 2097152): B = 1446517522 (mod 38654705664), clock 32, endpoint 43493582 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨1446517522, 38654705664⟩, 32, [], 32⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1446517522 38654705664 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 78560 (mod 2097152): B = 1448028946 (mod 38654705664), clock 32, endpoint 130617080 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨1448028946, 38654705664⟩, 32, [], 32⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1448028946 38654705664 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 78805 (mod 2097152): B = 1452544786 (mod 38654705664), clock 32, endpoint 4852757 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨1452544786, 38654705664⟩, 32, [], 32⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1452544786 38654705664 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 78998 (mod 2097152): B = 1456102162 (mod 38654705664), clock 32, endpoint 43781771 + 1162261467 z. -/
def route329 : Chain :=
  ⟨⟨1456102162, 38654705664⟩, 32, [], 32⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1456102162 38654705664 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 79185 (mod 2097152): B = 1459548946 (mod 38654705664), clock 32, endpoint 131656223 + 3486784401 z. -/
def route330 : Chain :=
  ⟨⟨1459548946, 38654705664⟩, 32, [], 32⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459548946 38654705664 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 79470 (mod 2097152): B = 1464802066 (mod 38654705664), clock 32, endpoint 4893707 + 129140163 z. -/
def route331 : Chain :=
  ⟨⟨1464802066, 38654705664⟩, 32, [], 32⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464802066 38654705664 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 79689 (mod 2097152): B = 1468838674 (mod 38654705664), clock 32, endpoint 44164730 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨1468838674, 38654705664⟩, 32, [], 32⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468838674 38654705664 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 79726 (mod 2097152): B = 1469520658 (mod 38654705664), clock 32, endpoint 132555710 + 3486784401 z. -/
def route333 : Chain :=
  ⟨⟨1469520658, 38654705664⟩, 32, [], 32⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1469520658 38654705664 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 79878 (mod 2097152): B = 1472322322 (mod 38654705664), clock 32, endpoint 14756492 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨1472322322, 38654705664⟩, 32, [], 32⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1472322322 38654705664 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 80337 (mod 2097152): B = 1480782610 (mod 38654705664), clock 32, endpoint 400714715 + 10460353203 z. -/
def route335 : Chain :=
  ⟨⟨1480782610, 38654705664⟩, 32, [], 32⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1480782610 38654705664 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 80429 (mod 2097152): B = 1482478354 (mod 38654705664), clock 32, endpoint 14858282 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨1482478354, 38654705664⟩, 32, [], 32⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1482478354 38654705664 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 80608 (mod 2097152): B = 1485777682 (mod 38654705664), clock 32, endpoint 134022143 + 3486784401 z. -/
def route337 : Chain :=
  ⟨⟨1485777682, 38654705664⟩, 32, [], 32⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485777682 38654705664 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 81009 (mod 2097152): B = 1493168914 (mod 38654705664), clock 32, endpoint 44896286 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨1493168914, 38654705664⟩, 32, [], 32⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1493168914 38654705664 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 81062 (mod 2097152): B = 1494145810 (mod 38654705664), clock 32, endpoint 44925659 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨1494145810, 38654705664⟩, 32, [], 32⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494145810 38654705664 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 81167 (mod 2097152): B = 1496081170 (mod 38654705664), clock 32, endpoint 44983856 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨1496081170, 38654705664⟩, 32, [], 32⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496081170 38654705664 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 81199 (mod 2097152): B = 1496670994 (mod 38654705664), clock 32, endpoint 5000177 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨1496670994, 38654705664⟩, 32, [], 32⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1496670994 38654705664 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 81398 (mod 2097152): B = 1500338962 (mod 38654705664), clock 32, endpoint 15037292 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨1500338962, 38654705664⟩, 32, [], 32⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500338962 38654705664 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 81574 (mod 2097152): B = 1503582994 (mod 38654705664), clock 32, endpoint 406884728 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨1503582994, 38654705664⟩, 32, [], 32⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503582994 38654705664 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 81777 (mod 2097152): B = 1507324690 (mod 38654705664), clock 32, endpoint 135965756 + 3486784401 z. -/
def route344 : Chain :=
  ⟨⟨1507324690, 38654705664⟩, 32, [], 32⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1507324690 38654705664 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 82145 (mod 2097152): B = 1514107666 (mod 38654705664), clock 32, endpoint 1229198429 + 31381059609 z. -/
def route345 : Chain :=
  ⟨⟨1514107666, 38654705664⟩, 32, [], 32⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514107666 38654705664 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 82227 (mod 2097152): B = 1515619090 (mod 38654705664), clock 32, endpoint 45571313 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨1515619090, 38654705664⟩, 32, [], 32⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515619090 38654705664 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 82231 (mod 2097152): B = 1515692818 (mod 38654705664), clock 32, endpoint 5063726 + 129140163 z. -/
def route347 : Chain :=
  ⟨⟨1515692818, 38654705664⟩, 32, [], 32⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1515692818 38654705664 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 82396 (mod 2097152): B = 1518734098 (mod 38654705664), clock 32, endpoint 5073887 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨1518734098, 38654705664⟩, 32, [], 32⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518734098 38654705664 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 82449 (mod 2097152): B = 1519710994 (mod 38654705664), clock 32, endpoint 137083043 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨1519710994, 38654705664⟩, 32, [], 32⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1519710994 38654705664 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 82473 (mod 2097152): B = 1520153362 (mod 38654705664), clock 32, endpoint 411368834 + 10460353203 z. -/
def route350 : Chain :=
  ⟨⟨1520153362, 38654705664⟩, 32, [], 32⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520153362 38654705664 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 82563 (mod 2097152): B = 1521812242 (mod 38654705664), clock 32, endpoint 137272583 + 3486784401 z. -/
def route351 : Chain :=
  ⟨⟨1521812242, 38654705664⟩, 32, [], 32⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1521812242 38654705664 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 82788 (mod 2097152): B = 1525959442 (mod 38654705664), clock 32, endpoint 45882227 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨1525959442, 38654705664⟩, 32, [], 32⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525959442 38654705664 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 82820 (mod 2097152): B = 1526549266 (mod 38654705664), clock 32, endpoint 5099996 + 129140163 z. -/
def route353 : Chain :=
  ⟨⟨1526549266, 38654705664⟩, 32, [], 32⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1526549266 38654705664 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 83153 (mod 2097152): B = 1532687122 (mod 38654705664), clock 32, endpoint 46084511 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨1532687122, 38654705664⟩, 32, [], 32⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1532687122 38654705664 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 83502 (mod 2097152): B = 1539119890 (mod 38654705664), clock 32, endpoint 1713998 + 43046721 z. -/
def route355 : Chain :=
  ⟨⟨1539119890, 38654705664⟩, 32, [], 32⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539119890 38654705664 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 83533 (mod 2097152): B = 1539691282 (mod 38654705664), clock 32, endpoint 46295111 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨1539691282, 38654705664⟩, 32, [], 32⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539691282 38654705664 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 83692 (mod 2097152): B = 1542621970 (mod 38654705664), clock 32, endpoint 46383230 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨1542621970, 38654705664⟩, 32, [], 32⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542621970 38654705664 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 83704 (mod 2097152): B = 1542843154 (mod 38654705664), clock 32, endpoint 46389881 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨1542843154, 38654705664⟩, 32, [], 32⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542843154 38654705664 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 83764 (mod 2097152): B = 1543949074 (mod 38654705664), clock 32, endpoint 5158127 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨1543949074, 38654705664⟩, 32, [], 32⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1543949074 38654705664 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 84961 (mod 2097152): B = 1566012178 (mod 38654705664), clock 32, endpoint 141259565 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨1566012178, 38654705664⟩, 32, [], 32⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1566012178 38654705664 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 85206 (mod 2097152): B = 1570528018 (mod 38654705664), clock 32, endpoint 15740768 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨1570528018, 38654705664⟩, 32, [], 32⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570528018 38654705664 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 85286 (mod 2097152): B = 1572002578 (mod 38654705664), clock 32, endpoint 47266640 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨1572002578, 38654705664⟩, 32, [], 32⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1572002578 38654705664 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 85294 (mod 2097152): B = 1572150034 (mod 38654705664), clock 32, endpoint 1750781 + 43046721 z. -/
def route363 : Chain :=
  ⟨⟨1572150034, 38654705664⟩, 32, [], 32⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1572150034 38654705664 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 85356 (mod 2097152): B = 1573292818 (mod 38654705664), clock 32, endpoint 15768479 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨1573292818, 38654705664⟩, 32, [], 32⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573292818 38654705664 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 85359 (mod 2097152): B = 1573348114 (mod 38654705664), clock 32, endpoint 47307098 + 1162261467 z. -/
def route365 : Chain :=
  ⟨⟨1573348114, 38654705664⟩, 32, [], 32⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573348114 38654705664 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 85416 (mod 2097152): B = 1574398738 (mod 38654705664), clock 32, endpoint 142016060 + 3486784401 z. -/
def route366 : Chain :=
  ⟨⟨1574398738, 38654705664⟩, 32, [], 32⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574398738 38654705664 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 85442 (mod 2097152): B = 1574877970 (mod 38654705664), clock 32, endpoint 5261456 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨1574877970, 38654705664⟩, 32, [], 32⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1574877970 38654705664 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 85473 (mod 2097152): B = 1575449362 (mod 38654705664), clock 32, endpoint 47370278 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨1575449362, 38654705664⟩, 32, [], 32⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575449362 38654705664 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 85532 (mod 2097152): B = 1576536850 (mod 38654705664), clock 32, endpoint 426626777 + 10460353203 z. -/
def route369 : Chain :=
  ⟨⟨1576536850, 38654705664⟩, 32, [], 32⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576536850 38654705664 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 85548 (mod 2097152): B = 1576831762 (mod 38654705664), clock 32, endpoint 15803948 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨1576831762, 38654705664⟩, 32, [], 32⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1576831762 38654705664 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 85567 (mod 2097152): B = 1577181970 (mod 38654705664), clock 32, endpoint 15807458 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨1577181970, 38654705664⟩, 32, [], 32⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1577181970 38654705664 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 85696 (mod 2097152): B = 1579559698 (mod 38654705664), clock 32, endpoint 47493866 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨1579559698, 38654705664⟩, 32, [], 32⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579559698 38654705664 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 85769 (mod 2097152): B = 1580905234 (mod 38654705664), clock 32, endpoint 142602968 + 3486784401 z. -/
def route373 : Chain :=
  ⟨⟨1580905234, 38654705664⟩, 32, [], 32⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580905234 38654705664 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 86261 (mod 2097152): B = 1589973778 (mod 38654705664), clock 32, endpoint 47806994 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨1589973778, 38654705664⟩, 32, [], 32⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1589973778 38654705664 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 87048 (mod 2097152): B = 1604479762 (mod 38654705664), clock 32, endpoint 144729470 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨1604479762, 38654705664⟩, 32, [], 32⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1604479762 38654705664 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 87225 (mod 2097152): B = 1607742226 (mod 38654705664), clock 32, endpoint 48341252 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨1607742226, 38654705664⟩, 32, [], 32⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607742226 38654705664 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 87548 (mod 2097152): B = 1613695762 (mod 38654705664), clock 32, endpoint 48520262 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨1613695762, 38654705664⟩, 32, [], 32⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1613695762 38654705664 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 87555 (mod 2097152): B = 1613824786 (mod 38654705664), clock 32, endpoint 48524141 + 1162261467 z. -/
def route378 : Chain :=
  ⟨⟨1613824786, 38654705664⟩, 32, [], 32⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1613824786 38654705664 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 87625 (mod 2097152): B = 1615115026 (mod 38654705664), clock 32, endpoint 145688807 + 3486784401 z. -/
def route379 : Chain :=
  ⟨⟨1615115026, 38654705664⟩, 32, [], 32⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615115026 38654705664 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 87851 (mod 2097152): B = 1619280658 (mod 38654705664), clock 32, endpoint 16229396 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨1619280658, 38654705664⟩, 32, [], 32⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619280658 38654705664 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 87889 (mod 2097152): B = 1619981074 (mod 38654705664), clock 32, endpoint 16236416 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨1619981074, 38654705664⟩, 32, [], 32⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1619981074 38654705664 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 88630 (mod 2097152): B = 1633639186 (mod 38654705664), clock 32, endpoint 16373306 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨1633639186, 38654705664⟩, 32, [], 32⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1633639186 38654705664 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 88785 (mod 2097152): B = 1636496146 (mod 38654705664), clock 32, endpoint 49205819 + 1162261467 z. -/
def route383 : Chain :=
  ⟨⟨1636496146, 38654705664⟩, 32, [], 32⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1636496146 38654705664 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 89088 (mod 2097152): B = 1642081042 (mod 38654705664), clock 32, endpoint 16457915 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨1642081042, 38654705664⟩, 32, [], 32⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642081042 38654705664 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 89096 (mod 2097152): B = 1642228498 (mod 38654705664), clock 32, endpoint 49378178 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨1642228498, 38654705664⟩, 32, [], 32⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642228498 38654705664 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 89143 (mod 2097152): B = 1643094802 (mod 38654705664), clock 32, endpoint 16468076 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨1643094802, 38654705664⟩, 32, [], 32⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643094802 38654705664 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 89156 (mod 2097152): B = 1643334418 (mod 38654705664), clock 32, endpoint 16470479 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨1643334418, 38654705664⟩, 32, [], 32⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643334418 38654705664 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 89314 (mod 2097152): B = 1646246674 (mod 38654705664), clock 32, endpoint 16499666 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨1646246674, 38654705664⟩, 32, [], 32⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1646246674 38654705664 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 89392 (mod 2097152): B = 1647684370 (mod 38654705664), clock 32, endpoint 16514075 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨1647684370, 38654705664⟩, 32, [], 32⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1647684370 38654705664 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 89449 (mod 2097152): B = 1648734994 (mod 38654705664), clock 32, endpoint 16524605 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨1648734994, 38654705664⟩, 32, [], 32⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1648734994 38654705664 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 89542 (mod 2097152): B = 1650449170 (mod 38654705664), clock 32, endpoint 16541786 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨1650449170, 38654705664⟩, 32, [], 32⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650449170 38654705664 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 89544 (mod 2097152): B = 1650486034 (mod 38654705664), clock 32, endpoint 16542155 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨1650486034, 38654705664⟩, 32, [], 32⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650486034 38654705664 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 90191 (mod 2097152): B = 1662411538 (mod 38654705664), clock 32, endpoint 49985039 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨1662411538, 38654705664⟩, 32, [], 32⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662411538 38654705664 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 90295 (mod 2097152): B = 1664328466 (mod 38654705664), clock 32, endpoint 50042675 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨1664328466, 38654705664⟩, 32, [], 32⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664328466 38654705664 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 90305 (mod 2097152): B = 1664512786 (mod 38654705664), clock 32, endpoint 50048219 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨1664512786, 38654705664⟩, 32, [], 32⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664512786 38654705664 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 90850 (mod 2097152): B = 1674558226 (mod 38654705664), clock 32, endpoint 5594474 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨1674558226, 38654705664⟩, 32, [], 32⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1674558226 38654705664 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 91335 (mod 2097152): B = 1683497746 (mod 38654705664), clock 32, endpoint 50619053 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨1683497746, 38654705664⟩, 32, [], 32⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683497746 38654705664 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 91513 (mod 2097152): B = 1686778642 (mod 38654705664), clock 32, endpoint 50717702 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨1686778642, 38654705664⟩, 32, [], 32⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686778642 38654705664 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 91674 (mod 2097152): B = 1689746194 (mod 38654705664), clock 32, endpoint 16935644 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨1689746194, 38654705664⟩, 32, [], 32⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1689746194 38654705664 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 91844 (mod 2097152): B = 1692879634 (mod 38654705664), clock 32, endpoint 50901149 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨1692879634, 38654705664⟩, 32, [], 32⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1692879634 38654705664 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 92102 (mod 2097152): B = 1697635090 (mod 38654705664), clock 32, endpoint 51044132 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨1697635090, 38654705664⟩, 32, [], 32⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1697635090 38654705664 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 92281 (mod 2097152): B = 1700934418 (mod 38654705664), clock 32, endpoint 153430004 + 3486784401 z. -/
def route402 : Chain :=
  ⟨⟨1700934418, 38654705664⟩, 32, [], 32⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1700934418 38654705664 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 92325 (mod 2097152): B = 1701745426 (mod 38654705664), clock 32, endpoint 51167720 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨1701745426, 38654705664⟩, 32, [], 32⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1701745426 38654705664 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 93025 (mod 2097152): B = 1714647826 (mod 38654705664), clock 32, endpoint 17185223 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨1714647826, 38654705664⟩, 32, [], 32⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714647826 38654705664 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 93160 (mod 2097152): B = 1717136146 (mod 38654705664), clock 32, endpoint 17210162 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨1717136146, 38654705664⟩, 32, [], 32⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717136146 38654705664 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 93244 (mod 2097152): B = 1718684434 (mod 38654705664), clock 32, endpoint 51677039 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨1718684434, 38654705664⟩, 32, [], 32⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718684434 38654705664 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 93272 (mod 2097152): B = 1719200530 (mod 38654705664), clock 32, endpoint 17230853 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨1719200530, 38654705664⟩, 32, [], 32⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1719200530 38654705664 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 93329 (mod 2097152): B = 1720251154 (mod 38654705664), clock 32, endpoint 17241383 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨1720251154, 38654705664⟩, 32, [], 32⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1720251154 38654705664 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 93350 (mod 2097152): B = 1720638226 (mod 38654705664), clock 32, endpoint 17245262 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨1720638226, 38654705664⟩, 32, [], 32⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1720638226 38654705664 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 93384 (mod 2097152): B = 1721264914 (mod 38654705664), clock 32, endpoint 51754628 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨1721264914, 38654705664⟩, 32, [], 32⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721264914 38654705664 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 93673 (mod 2097152): B = 1726591762 (mod 38654705664), clock 32, endpoint 17304932 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨1726591762, 38654705664⟩, 32, [], 32⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726591762 38654705664 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 93689 (mod 2097152): B = 1726886674 (mod 38654705664), clock 32, endpoint 155770985 + 3486784401 z. -/
def route412 : Chain :=
  ⟨⟨1726886674, 38654705664⟩, 32, [], 32⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1726886674 38654705664 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 93956 (mod 2097152): B = 1731808018 (mod 38654705664), clock 32, endpoint 17357213 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨1731808018, 38654705664⟩, 32, [], 32⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731808018 38654705664 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 94612 (mod 2097152): B = 1743899410 (mod 38654705664), clock 32, endpoint 5826134 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨1743899410, 38654705664⟩, 32, [], 32⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1743899410 38654705664 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 94862 (mod 2097152): B = 1748507410 (mod 38654705664), clock 32, endpoint 157721249 + 3486784401 z. -/
def route415 : Chain :=
  ⟨⟨1748507410, 38654705664⟩, 32, [], 32⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748507410 38654705664 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 95560 (mod 2097152): B = 1761372946 (mod 38654705664), clock 32, endpoint 158881763 + 3486784401 z. -/
def route416 : Chain :=
  ⟨⟨1761372946, 38654705664⟩, 32, [], 32⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761372946 38654705664 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 96421 (mod 2097152): B = 1777242898 (mod 38654705664), clock 32, endpoint 160313285 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨1777242898, 38654705664⟩, 32, [], 32⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777242898 38654705664 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 96730 (mod 2097152): B = 1782938386 (mod 38654705664), clock 32, endpoint 17869673 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨1782938386, 38654705664⟩, 32, [], 32⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1782938386 38654705664 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 96774 (mod 2097152): B = 1783749394 (mod 38654705664), clock 32, endpoint 17877800 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨1783749394, 38654705664⟩, 32, [], 32⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783749394 38654705664 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 96826 (mod 2097152): B = 1784707858 (mod 38654705664), clock 32, endpoint 1987490 + 43046721 z. -/
def route420 : Chain :=
  ⟨⟨1784707858, 38654705664⟩, 32, [], 32⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784707858 38654705664 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 96936 (mod 2097152): B = 1786735378 (mod 38654705664), clock 32, endpoint 53723180 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨1786735378, 38654705664⟩, 32, [], 32⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1786735378 38654705664 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 96993 (mod 2097152): B = 1787786002 (mod 38654705664), clock 32, endpoint 53754770 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨1787786002, 38654705664⟩, 32, [], 32⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1787786002 38654705664 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 97306 (mod 2097152): B = 1793555218 (mod 38654705664), clock 32, endpoint 17976080 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨1793555218, 38654705664⟩, 32, [], 32⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793555218 38654705664 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 97308 (mod 2097152): B = 1793592082 (mod 38654705664), clock 32, endpoint 17976449 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨1793592082, 38654705664⟩, 32, [], 32⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793592082 38654705664 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 97327 (mod 2097152): B = 1793942290 (mod 38654705664), clock 32, endpoint 17979959 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨1793942290, 38654705664⟩, 32, [], 32⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1793942290 38654705664 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 97404 (mod 2097152): B = 1795361554 (mod 38654705664), clock 32, endpoint 161947649 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨1795361554, 38654705664⟩, 32, [], 32⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795361554 38654705664 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 97729 (mod 2097152): B = 1801351954 (mod 38654705664), clock 32, endpoint 54162668 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨1801351954, 38654705664⟩, 32, [], 32⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801351954 38654705664 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 97855 (mod 2097152): B = 1803674386 (mod 38654705664), clock 32, endpoint 54232499 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨1803674386, 38654705664⟩, 32, [], 32⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1803674386 38654705664 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 98085 (mod 2097152): B = 1807913746 (mod 38654705664), clock 32, endpoint 489239696 + 10460353203 z. -/
def route429 : Chain :=
  ⟨⟨1807913746, 38654705664⟩, 32, [], 32⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807913746 38654705664 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 98281 (mod 2097152): B = 1811526418 (mod 38654705664), clock 32, endpoint 163405775 + 3486784401 z. -/
def route430 : Chain :=
  ⟨⟨1811526418, 38654705664⟩, 32, [], 32⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1811526418 38654705664 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 98804 (mod 2097152): B = 1821166354 (mod 38654705664), clock 32, endpoint 6084272 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨1821166354, 38654705664⟩, 32, [], 32⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1821166354 38654705664 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 98906 (mod 2097152): B = 1823046418 (mod 38654705664), clock 32, endpoint 18271658 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨1823046418, 38654705664⟩, 32, [], 32⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1823046418 38654705664 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 99089 (mod 2097152): B = 1826419474 (mod 38654705664), clock 32, endpoint 6101822 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨1826419474, 38654705664⟩, 32, [], 32⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826419474 38654705664 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 99441 (mod 2097152): B = 1832907538 (mod 38654705664), clock 32, endpoint 496003268 + 10460353203 z. -/
def route434 : Chain :=
  ⟨⟨1832907538, 38654705664⟩, 32, [], 32⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832907538 38654705664 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 99461 (mod 2097152): B = 1833276178 (mod 38654705664), clock 32, endpoint 165367676 + 3486784401 z. -/
def route435 : Chain :=
  ⟨⟨1833276178, 38654705664⟩, 32, [], 32⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833276178 38654705664 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 99516 (mod 2097152): B = 1834289938 (mod 38654705664), clock 32, endpoint 165459125 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨1834289938, 38654705664⟩, 32, [], 32⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834289938 38654705664 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 99537 (mod 2097152): B = 1834677010 (mod 38654705664), clock 32, endpoint 165494036 + 3486784401 z. -/
def route437 : Chain :=
  ⟨⟨1834677010, 38654705664⟩, 32, [], 32⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1834677010 38654705664 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 99726 (mod 2097152): B = 1838160658 (mod 38654705664), clock 32, endpoint 55269425 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨1838160658, 38654705664⟩, 32, [], 32⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1838160658 38654705664 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 100849 (mod 2097152): B = 1858859794 (mod 38654705664), clock 32, endpoint 55891802 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨1858859794, 38654705664⟩, 32, [], 32⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858859794 38654705664 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 101644 (mod 2097152): B = 1873513234 (mod 38654705664), clock 32, endpoint 18777467 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨1873513234, 38654705664⟩, 32, [], 32⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873513234 38654705664 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 101801 (mod 2097152): B = 1876407058 (mod 38654705664), clock 32, endpoint 56419409 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨1876407058, 38654705664⟩, 32, [], 32⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876407058 38654705664 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 102014 (mod 2097152): B = 1880333074 (mod 38654705664), clock 32, endpoint 18845819 + 387420489 z. -/
def route442 : Chain :=
  ⟨⟨1880333074, 38654705664⟩, 32, [], 32⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880333074 38654705664 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 102192 (mod 2097152): B = 1883613970 (mod 38654705664), clock 32, endpoint 6292901 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨1883613970, 38654705664⟩, 32, [], 32⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883613970 38654705664 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 102377 (mod 2097152): B = 1887023890 (mod 38654705664), clock 32, endpoint 510647699 + 10460353203 z. -/
def route444 : Chain :=
  ⟨⟨1887023890, 38654705664⟩, 32, [], 32⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887023890 38654705664 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 102904 (mod 2097152): B = 1896737554 (mod 38654705664), clock 32, endpoint 171092108 + 3486784401 z. -/
def route445 : Chain :=
  ⟨⟨1896737554, 38654705664⟩, 32, [], 32⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896737554 38654705664 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 102961 (mod 2097152): B = 1897788178 (mod 38654705664), clock 32, endpoint 171186878 + 3486784401 z. -/
def route446 : Chain :=
  ⟨⟨1897788178, 38654705664⟩, 32, [], 32⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1897788178 38654705664 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 103477 (mod 2097152): B = 1907299090 (mod 38654705664), clock 32, endpoint 172044791 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨1907299090, 38654705664⟩, 32, [], 32⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1907299090 38654705664 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 104009 (mod 2097152): B = 1917104914 (mod 38654705664), clock 32, endpoint 518787929 + 10460353203 z. -/
def route448 : Chain :=
  ⟨⟨1917104914, 38654705664⟩, 32, [], 32⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917104914 38654705664 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 104244 (mod 2097152): B = 1921436434 (mod 38654705664), clock 32, endpoint 6419261 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨1921436434, 38654705664⟩, 32, [], 32⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921436434 38654705664 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 104693 (mod 2097152): B = 1929712402 (mod 38654705664), clock 32, endpoint 58022183 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨1929712402, 38654705664⟩, 32, [], 32⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929712402 38654705664 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 104956 (mod 2097152): B = 1934560018 (mod 38654705664), clock 32, endpoint 19389314 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨1934560018, 38654705664⟩, 32, [], 32⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934560018 38654705664 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 105091 (mod 2097152): B = 1937048338 (mod 38654705664), clock 32, endpoint 19414253 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨1937048338, 38654705664⟩, 32, [], 32⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937048338 38654705664 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 105118 (mod 2097152): B = 1937546002 (mod 38654705664), clock 32, endpoint 6473081 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨1937546002, 38654705664⟩, 32, [], 32⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1937546002 38654705664 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 105224 (mod 2097152): B = 1939499794 (mod 38654705664), clock 32, endpoint 19438823 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨1939499794, 38654705664⟩, 32, [], 32⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939499794 38654705664 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 105452 (mod 2097152): B = 1943702290 (mod 38654705664), clock 32, endpoint 19480943 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨1943702290, 38654705664⟩, 32, [], 32⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943702290 38654705664 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 105540 (mod 2097152): B = 1945324306 (mod 38654705664), clock 32, endpoint 2166356 + 43046721 z. -/
def route456 : Chain :=
  ⟨⟨1945324306, 38654705664⟩, 32, [], 32⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945324306 38654705664 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 105673 (mod 2097152): B = 1947775762 (mod 38654705664), clock 32, endpoint 175695923 + 3486784401 z. -/
def route457 : Chain :=
  ⟨⟨1947775762, 38654705664⟩, 32, [], 32⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947775762 38654705664 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 106679 (mod 2097152): B = 1966318354 (mod 38654705664), clock 32, endpoint 177368528 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨1966318354, 38654705664⟩, 32, [], 32⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966318354 38654705664 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 106894 (mod 2097152): B = 1970281234 (mod 38654705664), clock 32, endpoint 19747334 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨1970281234, 38654705664⟩, 32, [], 32⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970281234 38654705664 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 107129 (mod 2097152): B = 1974612754 (mod 38654705664), clock 32, endpoint 59372237 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨1974612754, 38654705664⟩, 32, [], 32⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1974612754 38654705664 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 107459 (mod 2097152): B = 1980695314 (mod 38654705664), clock 32, endpoint 59555126 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨1980695314, 38654705664⟩, 32, [], 32⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980695314 38654705664 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 107516 (mod 2097152): B = 1981745938 (mod 38654705664), clock 32, endpoint 59586716 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨1981745938, 38654705664⟩, 32, [], 32⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1981745938 38654705664 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 108265 (mod 2097152): B = 1995551506 (mod 38654705664), clock 32, endpoint 180005456 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨1995551506, 38654705664⟩, 32, [], 32⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1995551506 38654705664 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 108819 (mod 2097152): B = 2005762834 (mod 38654705664), clock 32, endpoint 20102951 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨2005762834, 38654705664⟩, 32, [], 32⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005762834 38654705664 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 108880 (mod 2097152): B = 2006887186 (mod 38654705664), clock 32, endpoint 181027973 + 3486784401 z. -/
def route465 : Chain :=
  ⟨⟨2006887186, 38654705664⟩, 32, [], 32⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2006887186 38654705664 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 108986 (mod 2097152): B = 2008840978 (mod 38654705664), clock 32, endpoint 745697 + 14348907 z. -/
def route466 : Chain :=
  ⟨⟨2008840978, 38654705664⟩, 32, [], 32⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008840978 38654705664 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 109297 (mod 2097152): B = 2014573330 (mod 38654705664), clock 32, endpoint 60573764 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨2014573330, 38654705664⟩, 32, [], 32⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014573330 38654705664 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 109361 (mod 2097152): B = 2015752978 (mod 38654705664), clock 32, endpoint 6734360 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨2015752978, 38654705664⟩, 32, [], 32⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2015752978 38654705664 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 109392 (mod 2097152): B = 2016324370 (mod 38654705664), clock 32, endpoint 60626414 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨2016324370, 38654705664⟩, 32, [], 32⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2016324370 38654705664 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 110900 (mod 2097152): B = 2044119826 (mod 38654705664), clock 32, endpoint 6829130 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨2044119826, 38654705664⟩, 32, [], 32⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2044119826 38654705664 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 111020 (mod 2097152): B = 2046331666 (mod 38654705664), clock 32, endpoint 6836519 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨2046331666, 38654705664⟩, 32, [], 32⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046331666 38654705664 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 111049 (mod 2097152): B = 2046866194 (mod 38654705664), clock 32, endpoint 61544738 + 1162261467 z. -/
def route472 : Chain :=
  ⟨⟨2046866194, 38654705664⟩, 32, [], 32⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046866194 38654705664 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 111144 (mod 2097152): B = 2048617234 (mod 38654705664), clock 32, endpoint 61597388 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨2048617234, 38654705664⟩, 32, [], 32⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048617234 38654705664 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 111369 (mod 2097152): B = 2052764434 (mod 38654705664), clock 32, endpoint 185166254 + 3486784401 z. -/
def route474 : Chain :=
  ⟨⟨2052764434, 38654705664⟩, 32, [], 32⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2052764434 38654705664 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 111417 (mod 2097152): B = 2053649170 (mod 38654705664), clock 32, endpoint 61748687 + 1162261467 z. -/
def route475 : Chain :=
  ⟨⟨2053649170, 38654705664⟩, 32, [], 32⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2053649170 38654705664 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 111449 (mod 2097152): B = 2054238994 (mod 38654705664), clock 32, endpoint 185299265 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨2054238994, 38654705664⟩, 32, [], 32⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054238994 38654705664 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 112606 (mod 2097152): B = 2075564818 (mod 38654705664), clock 32, endpoint 20802548 + 387420489 z. -/
def route477 : Chain :=
  ⟨⟨2075564818, 38654705664⟩, 32, [], 32⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075564818 38654705664 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 112815 (mod 2097152): B = 2079417106 (mod 38654705664), clock 32, endpoint 20841158 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨2079417106, 38654705664⟩, 32, [], 32⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2079417106 38654705664 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 112825 (mod 2097152): B = 2079601426 (mod 38654705664), clock 32, endpoint 62529014 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨2079601426, 38654705664⟩, 32, [], 32⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2079601426 38654705664 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 113114 (mod 2097152): B = 2084928274 (mod 38654705664), clock 32, endpoint 2321822 + 43046721 z. -/
def route480 : Chain :=
  ⟨⟨2084928274, 38654705664⟩, 32, [], 32⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084928274 38654705664 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 113141 (mod 2097152): B = 2085425938 (mod 38654705664), clock 32, endpoint 62704145 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨2085425938, 38654705664⟩, 32, [], 32⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2085425938 38654705664 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 113350 (mod 2097152): B = 2089278226 (mod 38654705664), clock 32, endpoint 62819975 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨2089278226, 38654705664⟩, 32, [], 32⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089278226 38654705664 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 113404 (mod 2097152): B = 2090273554 (mod 38654705664), clock 32, endpoint 20949968 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨2090273554, 38654705664⟩, 32, [], 32⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090273554 38654705664 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 113903 (mod 2097152): B = 2099471122 (mod 38654705664), clock 32, endpoint 63126452 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨2099471122, 38654705664⟩, 32, [], 32⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099471122 38654705664 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 113939 (mod 2097152): B = 2100134674 (mod 38654705664), clock 32, endpoint 63146405 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨2100134674, 38654705664⟩, 32, [], 32⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100134674 38654705664 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 114465 (mod 2097152): B = 2109829906 (mod 38654705664), clock 32, endpoint 7048658 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨2109829906, 38654705664⟩, 32, [], 32⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2109829906 38654705664 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 114512 (mod 2097152): B = 2110696210 (mod 38654705664), clock 32, endpoint 190391897 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨2110696210, 38654705664⟩, 32, [], 32⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2110696210 38654705664 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 115368 (mod 2097152): B = 2126474002 (mod 38654705664), clock 32, endpoint 63938369 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨2126474002, 38654705664⟩, 32, [], 32⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126474002 38654705664 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 115425 (mod 2097152): B = 2127524626 (mod 38654705664), clock 32, endpoint 63969959 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨2127524626, 38654705664⟩, 32, [], 32⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127524626 38654705664 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 115608 (mod 2097152): B = 2130897682 (mod 38654705664), clock 32, endpoint 21357128 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨2130897682, 38654705664⟩, 32, [], 32⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2130897682 38654705664 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 115736 (mod 2097152): B = 2133256978 (mod 38654705664), clock 32, endpoint 64142318 + 1162261467 z. -/
def route491 : Chain :=
  ⟨⟨2133256978, 38654705664⟩, 32, [], 32⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2133256978 38654705664 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 115937 (mod 2097152): B = 2136961810 (mod 38654705664), clock 32, endpoint 21417905 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨2136961810, 38654705664⟩, 32, [], 32⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2136961810 38654705664 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 116105 (mod 2097152): B = 2140058386 (mod 38654705664), clock 32, endpoint 193040462 + 3486784401 z. -/
def route493 : Chain :=
  ⟨⟨2140058386, 38654705664⟩, 32, [], 32⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140058386 38654705664 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 116495 (mod 2097152): B = 2147246866 (mod 38654705664), clock 32, endpoint 21520991 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨2147246866, 38654705664⟩, 32, [], 32⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147246866 38654705664 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 116559 (mod 2097152): B = 2148426514 (mod 38654705664), clock 32, endpoint 2392535 + 43046721 z. -/
def route495 : Chain :=
  ⟨⟨2148426514, 38654705664⟩, 32, [], 32⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148426514 38654705664 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 116779 (mod 2097152): B = 2152481554 (mod 38654705664), clock 32, endpoint 64720358 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨2152481554, 38654705664⟩, 32, [], 32⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152481554 38654705664 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 116862 (mod 2097152): B = 2154011410 (mod 38654705664), clock 32, endpoint 21588788 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨2154011410, 38654705664⟩, 32, [], 32⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154011410 38654705664 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 116958 (mod 2097152): B = 2155780882 (mod 38654705664), clock 32, endpoint 2400725 + 43046721 z. -/
def route498 : Chain :=
  ⟨⟨2155780882, 38654705664⟩, 32, [], 32⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155780882 38654705664 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 117075 (mod 2097152): B = 2157937426 (mod 38654705664), clock 32, endpoint 64884404 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨2157937426, 38654705664⟩, 32, [], 32⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157937426 38654705664 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 117080 (mod 2097152): B = 2158029586 (mod 38654705664), clock 32, endpoint 64887176 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨2158029586, 38654705664⟩, 32, [], 32⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2158029586 38654705664 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 117308 (mod 2097152): B = 2162232082 (mod 38654705664), clock 32, endpoint 65013536 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨2162232082, 38654705664⟩, 32, [], 32⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162232082 38654705664 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 117384 (mod 2097152): B = 2163632914 (mod 38654705664), clock 32, endpoint 65055656 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨2163632914, 38654705664⟩, 32, [], 32⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163632914 38654705664 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 117834 (mod 2097152): B = 2171927314 (mod 38654705664), clock 32, endpoint 7256117 + 129140163 z. -/
def route503 : Chain :=
  ⟨⟨2171927314, 38654705664⟩, 32, [], 32⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171927314 38654705664 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 118096 (mod 2097152): B = 2176756498 (mod 38654705664), clock 32, endpoint 65450252 + 1162261467 z. -/
def route504 : Chain :=
  ⟨⟨2176756498, 38654705664⟩, 32, [], 32⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176756498 38654705664 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 118185 (mod 2097152): B = 2178396946 (mod 38654705664), clock 32, endpoint 196498730 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨2178396946, 38654705664⟩, 32, [], 32⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178396946 38654705664 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 118214 (mod 2097152): B = 2178931474 (mod 38654705664), clock 32, endpoint 7279517 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨2178931474, 38654705664⟩, 32, [], 32⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178931474 38654705664 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 118252 (mod 2097152): B = 2179631890 (mod 38654705664), clock 32, endpoint 7281857 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨2179631890, 38654705664⟩, 32, [], 32⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179631890 38654705664 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 118337 (mod 2097152): B = 2181198610 (mod 38654705664), clock 32, endpoint 196751450 + 3486784401 z. -/
def route508 : Chain :=
  ⟨⟨2181198610, 38654705664⟩, 32, [], 32⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181198610 38654705664 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 118502 (mod 2097152): B = 2184239890 (mod 38654705664), clock 32, endpoint 65675261 + 1162261467 z. -/
def route509 : Chain :=
  ⟨⟨2184239890, 38654705664⟩, 32, [], 32⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184239890 38654705664 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 118736 (mod 2097152): B = 2188552978 (mod 38654705664), clock 32, endpoint 197414840 + 3486784401 z. -/
def route510 : Chain :=
  ⟨⟨2188552978, 38654705664⟩, 32, [], 32⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188552978 38654705664 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 118765 (mod 2097152): B = 2189087506 (mod 38654705664), clock 32, endpoint 7313447 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨2189087506, 38654705664⟩, 32, [], 32⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2189087506 38654705664 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 119686 (mod 2097152): B = 2206063378 (mod 38654705664), clock 32, endpoint 22110482 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨2206063378, 38654705664⟩, 32, [], 32⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206063378 38654705664 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 119988 (mod 2097152): B = 2211629842 (mod 38654705664), clock 32, endpoint 7388759 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨2211629842, 38654705664⟩, 32, [], 32⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2211629842 38654705664 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 120753 (mod 2097152): B = 2225730322 (mod 38654705664), clock 32, endpoint 66922787 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨2225730322, 38654705664⟩, 32, [], 32⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2225730322 38654705664 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 120817 (mod 2097152): B = 2226909970 (mod 38654705664), clock 32, endpoint 66958256 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨2226909970, 38654705664⟩, 32, [], 32⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2226909970 38654705664 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 120999 (mod 2097152): B = 2230264594 (mod 38654705664), clock 32, endpoint 22353041 + 387420489 z. -/
def route516 : Chain :=
  ⟨⟨2230264594, 38654705664⟩, 32, [], 32⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230264594 38654705664 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 121056 (mod 2097152): B = 2231315218 (mod 38654705664), clock 32, endpoint 22363571 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨2231315218, 38654705664⟩, 32, [], 32⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231315218 38654705664 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 121079 (mod 2097152): B = 2231739154 (mod 38654705664), clock 32, endpoint 67103459 + 1162261467 z. -/
def route518 : Chain :=
  ⟨⟨2231739154, 38654705664⟩, 32, [], 32⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231739154 38654705664 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 121892 (mod 2097152): B = 2246724370 (mod 38654705664), clock 32, endpoint 22518011 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨2246724370, 38654705664⟩, 32, [], 32⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246724370 38654705664 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 122001 (mod 2097152): B = 2248733458 (mod 38654705664), clock 32, endpoint 7512716 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨2248733458, 38654705664⟩, 32, [], 32⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248733458 38654705664 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 122016 (mod 2097152): B = 2249009938 (mod 38654705664), clock 32, endpoint 67622753 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨2249009938, 38654705664⟩, 32, [], 32⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249009938 38654705664 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 122035 (mod 2097152): B = 2249360146 (mod 38654705664), clock 32, endpoint 67633283 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨2249360146, 38654705664⟩, 32, [], 32⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249360146 38654705664 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 122168 (mod 2097152): B = 2251811602 (mod 38654705664), clock 32, endpoint 67706993 + 1162261467 z. -/
def route523 : Chain :=
  ⟨⟨2251811602, 38654705664⟩, 32, [], 32⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2251811602 38654705664 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 122409 (mod 2097152): B = 2256253714 (mod 38654705664), clock 32, endpoint 203521673 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨2256253714, 38654705664⟩, 32, [], 32⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256253714 38654705664 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 122428 (mod 2097152): B = 2256603922 (mod 38654705664), clock 32, endpoint 203553263 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨2256603922, 38654705664⟩, 32, [], 32⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256603922 38654705664 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 122723 (mod 2097152): B = 2262041362 (mod 38654705664), clock 32, endpoint 7557176 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨2262041362, 38654705664⟩, 32, [], 32⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262041362 38654705664 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 123436 (mod 2097152): B = 2275183378 (mod 38654705664), clock 32, endpoint 68409731 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨2275183378, 38654705664⟩, 32, [], 32⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2275183378 38654705664 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 123524 (mod 2097152): B = 2276805394 (mod 38654705664), clock 32, endpoint 22819502 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨2276805394, 38654705664⟩, 32, [], 32⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276805394 38654705664 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 125090 (mod 2097152): B = 2305669906 (mod 38654705664), clock 32, endpoint 23108798 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨2305669906, 38654705664⟩, 32, [], 32⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2305669906 38654705664 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 125128 (mod 2097152): B = 2306370322 (mod 38654705664), clock 32, endpoint 23115818 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨2306370322, 38654705664⟩, 32, [], 32⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2306370322 38654705664 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 125276 (mod 2097152): B = 2309098258 (mod 38654705664), clock 32, endpoint 69429476 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨2309098258, 38654705664⟩, 32, [], 32⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309098258 38654705664 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 125280 (mod 2097152): B = 2309171986 (mod 38654705664), clock 32, endpoint 23143898 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨2309171986, 38654705664⟩, 32, [], 32⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309171986 38654705664 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 125421 (mod 2097152): B = 2311770898 (mod 38654705664), clock 32, endpoint 7723316 + 129140163 z. -/
def route533 : Chain :=
  ⟨⟨2311770898, 38654705664⟩, 32, [], 32⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311770898 38654705664 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 125462 (mod 2097152): B = 2312526610 (mod 38654705664), clock 32, endpoint 23177522 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨2312526610, 38654705664⟩, 32, [], 32⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312526610 38654705664 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 125558 (mod 2097152): B = 2314296082 (mod 38654705664), clock 32, endpoint 2577251 + 43046721 z. -/
def route535 : Chain :=
  ⟨⟨2314296082, 38654705664⟩, 32, [], 32⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2314296082 38654705664 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 126016 (mod 2097152): B = 2322737938 (mod 38654705664), clock 32, endpoint 7759955 + 129140163 z. -/
def route536 : Chain :=
  ⟨⟨2322737938, 38654705664⟩, 32, [], 32⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2322737938 38654705664 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 126076 (mod 2097152): B = 2323843858 (mod 38654705664), clock 32, endpoint 628855589 + 10460353203 z. -/
def route537 : Chain :=
  ⟨⟨2323843858, 38654705664⟩, 32, [], 32⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323843858 38654705664 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 126264 (mod 2097152): B = 2327309074 (mod 38654705664), clock 32, endpoint 209931104 + 3486784401 z. -/
def route538 : Chain :=
  ⟨⟨2327309074, 38654705664⟩, 32, [], 32⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327309074 38654705664 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 126481 (mod 2097152): B = 2331308818 (mod 38654705664), clock 32, endpoint 210291896 + 3486784401 z. -/
def route539 : Chain :=
  ⟨⟨2331308818, 38654705664⟩, 32, [], 32⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331308818 38654705664 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 126500 (mod 2097152): B = 2331659026 (mod 38654705664), clock 32, endpoint 210323486 + 3486784401 z. -/
def route540 : Chain :=
  ⟨⟨2331659026, 38654705664⟩, 32, [], 32⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331659026 38654705664 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 126852 (mod 2097152): B = 2338147090 (mod 38654705664), clock 32, endpoint 7811435 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨2338147090, 38654705664⟩, 32, [], 32⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338147090 38654705664 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 127089 (mod 2097152): B = 2342515474 (mod 38654705664), clock 32, endpoint 633908315 + 10460353203 z. -/
def route542 : Chain :=
  ⟨⟨2342515474, 38654705664⟩, 32, [], 32⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2342515474 38654705664 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 127721 (mod 2097152): B = 2354164498 (mod 38654705664), clock 32, endpoint 212353553 + 3486784401 z. -/
def route543 : Chain :=
  ⟨⟨2354164498, 38654705664⟩, 32, [], 32⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354164498 38654705664 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 128704 (mod 2097152): B = 2372283154 (mod 38654705664), clock 32, endpoint 23776436 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨2372283154, 38654705664⟩, 32, [], 32⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372283154 38654705664 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 128771 (mod 2097152): B = 2373518098 (mod 38654705664), clock 32, endpoint 71366438 + 1162261467 z. -/
def route545 : Chain :=
  ⟨⟨2373518098, 38654705664⟩, 32, [], 32⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2373518098 38654705664 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 128953 (mod 2097152): B = 2376872722 (mod 38654705664), clock 32, endpoint 23822435 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨2376872722, 38654705664⟩, 32, [], 32⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2376872722 38654705664 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 129008 (mod 2097152): B = 2377886482 (mod 38654705664), clock 32, endpoint 23832596 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨2377886482, 38654705664⟩, 32, [], 32⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2377886482 38654705664 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 129158 (mod 2097152): B = 2380651282 (mod 38654705664), clock 32, endpoint 71580917 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨2380651282, 38654705664⟩, 32, [], 32⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2380651282 38654705664 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 129353 (mod 2097152): B = 2384245522 (mod 38654705664), clock 32, endpoint 71688989 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨2384245522, 38654705664⟩, 32, [], 32⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384245522 38654705664 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 129580 (mod 2097152): B = 2388429586 (mod 38654705664), clock 32, endpoint 23938265 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨2388429586, 38654705664⟩, 32, [], 32⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388429586 38654705664 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 129732 (mod 2097152): B = 2391231250 (mod 38654705664), clock 32, endpoint 23966345 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨2391231250, 38654705664⟩, 32, [], 32⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2391231250 38654705664 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 129892 (mod 2097152): B = 2394180370 (mod 38654705664), clock 32, endpoint 7998635 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨2394180370, 38654705664⟩, 32, [], 32⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394180370 38654705664 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 130210 (mod 2097152): B = 2400041746 (mod 38654705664), clock 32, endpoint 72163946 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨2400041746, 38654705664⟩, 32, [], 32⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2400041746 38654705664 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 130316 (mod 2097152): B = 2401995538 (mod 38654705664), clock 32, endpoint 8024744 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨2401995538, 38654705664⟩, 32, [], 32⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401995538 38654705664 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 130385 (mod 2097152): B = 2403267346 (mod 38654705664), clock 32, endpoint 216782795 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨2403267346, 38654705664⟩, 32, [], 32⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403267346 38654705664 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 130494 (mod 2097152): B = 2405276434 (mod 38654705664), clock 32, endpoint 8035706 + 129140163 z. -/
def route556 : Chain :=
  ⟨⟨2405276434, 38654705664⟩, 32, [], 32⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2405276434 38654705664 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 130639 (mod 2097152): B = 2407949074 (mod 38654705664), clock 32, endpoint 8044634 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨2407949074, 38654705664⟩, 32, [], 32⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2407949074 38654705664 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 130810 (mod 2097152): B = 2411100946 (mod 38654705664), clock 32, endpoint 8055164 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨2411100946, 38654705664⟩, 32, [], 32⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411100946 38654705664 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 130836 (mod 2097152): B = 2411580178 (mod 38654705664), clock 32, endpoint 8056766 + 129140163 z. -/
def route559 : Chain :=
  ⟨⟨2411580178, 38654705664⟩, 32, [], 32⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411580178 38654705664 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 131152 (mod 2097152): B = 2417404690 (mod 38654705664), clock 32, endpoint 8076224 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨2417404690, 38654705664⟩, 32, [], 32⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2417404690 38654705664 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 131238 (mod 2097152): B = 2418989842 (mod 38654705664), clock 32, endpoint 72733673 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨2418989842, 38654705664⟩, 32, [], 32⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418989842 38654705664 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 131257 (mod 2097152): B = 2419340050 (mod 38654705664), clock 32, endpoint 72744203 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨2419340050, 38654705664⟩, 32, [], 32⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419340050 38654705664 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 131273 (mod 2097152): B = 2419634962 (mod 38654705664), clock 32, endpoint 218259209 + 3486784401 z. -/
def route563 : Chain :=
  ⟨⟨2419634962, 38654705664⟩, 32, [], 32⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419634962 38654705664 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 131340 (mod 2097152): B = 2420869906 (mod 38654705664), clock 32, endpoint 2695934 + 43046721 z. -/
def route564 : Chain :=
  ⟨⟨2420869906, 38654705664⟩, 32, [], 32⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420869906 38654705664 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 131518 (mod 2097152): B = 2424150802 (mod 38654705664), clock 32, endpoint 2699588 + 43046721 z. -/
def route565 : Chain :=
  ⟨⟨2424150802, 38654705664⟩, 32, [], 32⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2424150802 38654705664 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 132089 (mod 2097152): B = 2434675474 (mod 38654705664), clock 32, endpoint 219615914 + 3486784401 z. -/
def route566 : Chain :=
  ⟨⟨2434675474, 38654705664⟩, 32, [], 32⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2434675474 38654705664 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 132548 (mod 2097152): B = 2443135762 (mod 38654705664), clock 32, endpoint 220379069 + 3486784401 z. -/
def route567 : Chain :=
  ⟨⟨2443135762, 38654705664⟩, 32, [], 32⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443135762 38654705664 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 132790 (mod 2097152): B = 2447596306 (mod 38654705664), clock 32, endpoint 2725697 + 43046721 z. -/
def route568 : Chain :=
  ⟨⟨2447596306, 38654705664⟩, 32, [], 32⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2447596306 38654705664 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 132879 (mod 2097152): B = 2449236754 (mod 38654705664), clock 32, endpoint 2727524 + 43046721 z. -/
def route569 : Chain :=
  ⟨⟨2449236754, 38654705664⟩, 32, [], 32⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449236754 38654705664 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 132968 (mod 2097152): B = 2450877202 (mod 38654705664), clock 32, endpoint 24564152 + 387420489 z. -/
def route570 : Chain :=
  ⟨⟨2450877202, 38654705664⟩, 32, [], 32⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450877202 38654705664 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 133192 (mod 2097152): B = 2455005970 (mod 38654705664), clock 32, endpoint 73816598 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨2455005970, 38654705664⟩, 32, [], 32⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2455005970 38654705664 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 133246 (mod 2097152): B = 2456001298 (mod 38654705664), clock 32, endpoint 2735057 + 43046721 z. -/
def route572 : Chain :=
  ⟨⟨2456001298, 38654705664⟩, 32, [], 32⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2456001298 38654705664 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 133519 (mod 2097152): B = 2461033234 (mod 38654705664), clock 32, endpoint 24665942 + 387420489 z. -/
def route573 : Chain :=
  ⟨⟨2461033234, 38654705664⟩, 32, [], 32⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461033234 38654705664 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 133992 (mod 2097152): B = 2469751570 (mod 38654705664), clock 32, endpoint 668339687 + 10460353203 z. -/
def route574 : Chain :=
  ⟨⟨2469751570, 38654705664⟩, 32, [], 32⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2469751570 38654705664 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 134009 (mod 2097152): B = 2470064914 (mod 38654705664), clock 32, endpoint 222808160 + 3486784401 z. -/
def route575 : Chain :=
  ⟨⟨2470064914, 38654705664⟩, 32, [], 32⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2470064914 38654705664 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 134480 (mod 2097152): B = 2478746386 (mod 38654705664), clock 32, endpoint 223591259 + 3486784401 z. -/
def route576 : Chain :=
  ⟨⟨2478746386, 38654705664⟩, 32, [], 32⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2478746386 38654705664 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 134625 (mod 2097152): B = 2481419026 (mod 38654705664), clock 32, endpoint 223832342 + 3486784401 z. -/
def route577 : Chain :=
  ⟨⟨2481419026, 38654705664⟩, 32, [], 32⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2481419026 38654705664 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 134711 (mod 2097152): B = 2483004178 (mod 38654705664), clock 32, endpoint 8295383 + 129140163 z. -/
def route578 : Chain :=
  ⟨⟨2483004178, 38654705664⟩, 32, [], 32⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2483004178 38654705664 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 134882 (mod 2097152): B = 2486156050 (mod 38654705664), clock 32, endpoint 8305913 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨2486156050, 38654705664⟩, 32, [], 32⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2486156050 38654705664 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 135110 (mod 2097152): B = 2490358546 (mod 38654705664), clock 32, endpoint 8319953 + 129140163 z. -/
def route580 : Chain :=
  ⟨⟨2490358546, 38654705664⟩, 32, [], 32⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2490358546 38654705664 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 135310 (mod 2097152): B = 2494044946 (mod 38654705664), clock 32, endpoint 74990414 + 1162261467 z. -/
def route581 : Chain :=
  ⟨⟨2494044946, 38654705664⟩, 32, [], 32⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2494044946 38654705664 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 136009 (mod 2097152): B = 2506928914 (mod 38654705664), clock 32, endpoint 226133417 + 3486784401 z. -/
def route582 : Chain :=
  ⟨⟨2506928914, 38654705664⟩, 32, [], 32⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2506928914 38654705664 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 136354 (mod 2097152): B = 2513287954 (mod 38654705664), clock 32, endpoint 25189670 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨2513287954, 38654705664⟩, 32, [], 32⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2513287954 38654705664 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 136433 (mod 2097152): B = 2514744082 (mod 38654705664), clock 32, endpoint 680515121 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨2514744082, 38654705664⟩, 32, [], 32⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2514744082 38654705664 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 136643 (mod 2097152): B = 2518614802 (mod 38654705664), clock 32, endpoint 227187524 + 3486784401 z. -/
def route585 : Chain :=
  ⟨⟨2518614802, 38654705664⟩, 32, [], 32⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2518614802 38654705664 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 136744 (mod 2097152): B = 2520476434 (mod 38654705664), clock 32, endpoint 75785150 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨2520476434, 38654705664⟩, 32, [], 32⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520476434 38654705664 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 136801 (mod 2097152): B = 2521527058 (mod 38654705664), clock 32, endpoint 75816740 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨2521527058, 38654705664⟩, 32, [], 32⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2521527058 38654705664 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 136870 (mod 2097152): B = 2522798866 (mod 38654705664), clock 32, endpoint 75854981 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨2522798866, 38654705664⟩, 32, [], 32⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2522798866 38654705664 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 137003 (mod 2097152): B = 2525250322 (mod 38654705664), clock 32, endpoint 75928691 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨2525250322, 38654705664⟩, 32, [], 32⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2525250322 38654705664 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 137173 (mod 2097152): B = 2528383762 (mod 38654705664), clock 32, endpoint 25340969 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨2528383762, 38654705664⟩, 32, [], 32⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528383762 38654705664 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 137295 (mod 2097152): B = 2530632466 (mod 38654705664), clock 32, endpoint 8454503 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨2530632466, 38654705664⟩, 32, [], 32⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530632466 38654705664 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 137304 (mod 2097152): B = 2530798354 (mod 38654705664), clock 32, endpoint 25365170 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨2530798354, 38654705664⟩, 32, [], 32⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530798354 38654705664 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 137648 (mod 2097152): B = 2537138962 (mod 38654705664), clock 32, endpoint 25428719 + 387420489 z. -/
def route593 : Chain :=
  ⟨⟨2537138962, 38654705664⟩, 32, [], 32⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2537138962 38654705664 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 138133 (mod 2097152): B = 2546078482 (mod 38654705664), clock 32, endpoint 76554947 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨2546078482, 38654705664⟩, 32, [], 32⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546078482 38654705664 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 138165 (mod 2097152): B = 2546668306 (mod 38654705664), clock 32, endpoint 229718045 + 3486784401 z. -/
def route595 : Chain :=
  ⟨⟨2546668306, 38654705664⟩, 32, [], 32⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546668306 38654705664 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 138200 (mod 2097152): B = 2547313426 (mod 38654705664), clock 32, endpoint 76592081 + 1162261467 z. -/
def route596 : Chain :=
  ⟨⟨2547313426, 38654705664⟩, 32, [], 32⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547313426 38654705664 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 138330 (mod 2097152): B = 2549709586 (mod 38654705664), clock 32, endpoint 25554710 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨2549709586, 38654705664⟩, 32, [], 32⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2549709586 38654705664 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 138400 (mod 2097152): B = 2550999826 (mod 38654705664), clock 32, endpoint 230108762 + 3486784401 z. -/
def route598 : Chain :=
  ⟨⟨2550999826, 38654705664⟩, 32, [], 32⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2550999826 38654705664 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 138412 (mod 2097152): B = 2551221010 (mod 38654705664), clock 32, endpoint 2071158437 + 31381059609 z. -/
def route599 : Chain :=
  ⟨⟨2551221010, 38654705664⟩, 32, [], 32⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551221010 38654705664 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 138498 (mod 2097152): B = 2552806162 (mod 38654705664), clock 32, endpoint 8528582 + 129140163 z. -/
def route600 : Chain :=
  ⟨⟨2552806162, 38654705664⟩, 32, [], 32⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552806162 38654705664 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 138517 (mod 2097152): B = 2553156370 (mod 38654705664), clock 32, endpoint 8529752 + 129140163 z. -/
def route601 : Chain :=
  ⟨⟨2553156370, 38654705664⟩, 32, [], 32⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2553156370 38654705664 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 138657 (mod 2097152): B = 2555736850 (mod 38654705664), clock 32, endpoint 25615118 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨2555736850, 38654705664⟩, 32, [], 32⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2555736850 38654705664 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 138669 (mod 2097152): B = 2555958034 (mod 38654705664), clock 32, endpoint 8539112 + 129140163 z. -/
def route603 : Chain :=
  ⟨⟨2555958034, 38654705664⟩, 32, [], 32⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2555958034 38654705664 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 138840 (mod 2097152): B = 2559109906 (mod 38654705664), clock 32, endpoint 8549642 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨2559109906, 38654705664⟩, 32, [], 32⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2559109906 38654705664 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 139269 (mod 2097152): B = 2567017234 (mod 38654705664), clock 32, endpoint 231553586 + 3486784401 z. -/
def route605 : Chain :=
  ⟨⟨2567017234, 38654705664⟩, 32, [], 32⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2567017234 38654705664 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 139340 (mod 2097152): B = 2568325906 (mod 38654705664), clock 32, endpoint 77223881 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨2568325906, 38654705664⟩, 32, [], 32⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2568325906 38654705664 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 139704 (mod 2097152): B = 2575035154 (mod 38654705664), clock 32, endpoint 25808537 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨2575035154, 38654705664⟩, 32, [], 32⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2575035154 38654705664 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 140467 (mod 2097152): B = 2589098770 (mod 38654705664), clock 32, endpoint 77848472 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨2589098770, 38654705664⟩, 32, [], 32⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589098770 38654705664 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 140781 (mod 2097152): B = 2594886418 (mod 38654705664), clock 32, endpoint 26007500 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨2594886418, 38654705664⟩, 32, [], 32⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594886418 38654705664 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 140886 (mod 2097152): B = 2596821778 (mod 38654705664), clock 32, endpoint 234242057 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨2596821778, 38654705664⟩, 32, [], 32⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596821778 38654705664 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 141340 (mod 2097152): B = 2605189906 (mod 38654705664), clock 32, endpoint 26110766 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨2605189906, 38654705664⟩, 32, [], 32⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2605189906 38654705664 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 141432 (mod 2097152): B = 2606885650 (mod 38654705664), clock 32, endpoint 235149851 + 3486784401 z. -/
def route612 : Chain :=
  ⟨⟨2606885650, 38654705664⟩, 32, [], 32⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2606885650 38654705664 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 141846 (mod 2097152): B = 2614516498 (mod 38654705664), clock 32, endpoint 2911583 + 43046721 z. -/
def route613 : Chain :=
  ⟨⟨2614516498, 38654705664⟩, 32, [], 32⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614516498 38654705664 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 142171 (mod 2097152): B = 2620506898 (mod 38654705664), clock 32, endpoint 8754761 + 129140163 z. -/
def route614 : Chain :=
  ⟨⟨2620506898, 38654705664⟩, 32, [], 32⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2620506898 38654705664 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 142288 (mod 2097152): B = 2622663442 (mod 38654705664), clock 32, endpoint 26285897 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨2622663442, 38654705664⟩, 32, [], 32⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2622663442 38654705664 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 142313 (mod 2097152): B = 2623124242 (mod 38654705664), clock 32, endpoint 236614628 + 3486784401 z. -/
def route616 : Chain :=
  ⟨⟨2623124242, 38654705664⟩, 32, [], 32⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623124242 38654705664 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 142332 (mod 2097152): B = 2623474450 (mod 38654705664), clock 32, endpoint 236646218 + 3486784401 z. -/
def route617 : Chain :=
  ⟨⟨2623474450, 38654705664⟩, 32, [], 32⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623474450 38654705664 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 142627 (mod 2097152): B = 2628911890 (mod 38654705664), clock 32, endpoint 8782841 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨2628911890, 38654705664⟩, 32, [], 32⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2628911890 38654705664 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 142710 (mod 2097152): B = 2630441746 (mod 38654705664), clock 32, endpoint 8787953 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨2630441746, 38654705664⟩, 32, [], 32⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2630441746 38654705664 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 143140 (mod 2097152): B = 2638367506 (mod 38654705664), clock 32, endpoint 8814431 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨2638367506, 38654705664⟩, 32, [], 32⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2638367506 38654705664 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 143321 (mod 2097152): B = 2641703698 (mod 38654705664), clock 32, endpoint 79430186 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨2641703698, 38654705664⟩, 32, [], 32⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641703698 38654705664 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 143340 (mod 2097152): B = 2642053906 (mod 38654705664), clock 32, endpoint 79440716 + 1162261467 z. -/
def route622 : Chain :=
  ⟨⟨2642053906, 38654705664⟩, 32, [], 32⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2642053906 38654705664 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 143758 (mod 2097152): B = 2649758482 (mod 38654705664), clock 32, endpoint 79672376 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨2649758482, 38654705664⟩, 32, [], 32⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2649758482 38654705664 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 143928 (mod 2097152): B = 2652891922 (mod 38654705664), clock 32, endpoint 26588864 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨2652891922, 38654705664⟩, 32, [], 32⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652891922 38654705664 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 144641 (mod 2097152): B = 2666033938 (mod 38654705664), clock 32, endpoint 80161742 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨2666033938, 38654705664⟩, 32, [], 32⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2666033938 38654705664 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 144717 (mod 2097152): B = 2667434770 (mod 38654705664), clock 32, endpoint 80203862 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨2667434770, 38654705664⟩, 32, [], 32⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2667434770 38654705664 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 144783 (mod 2097152): B = 2668651282 (mod 38654705664), clock 32, endpoint 26746814 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨2668651282, 38654705664⟩, 32, [], 32⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668651282 38654705664 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 144862 (mod 2097152): B = 2670107410 (mod 38654705664), clock 32, endpoint 722558009 + 10460353203 z. -/
def route628 : Chain :=
  ⟨⟨2670107410, 38654705664⟩, 32, [], 32⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2670107410 38654705664 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 144994 (mod 2097152): B = 2672540434 (mod 38654705664), clock 32, endpoint 26785793 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨2672540434, 38654705664⟩, 32, [], 32⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2672540434 38654705664 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 145033 (mod 2097152): B = 2673259282 (mod 38654705664), clock 32, endpoint 241136975 + 3486784401 z. -/
def route630 : Chain :=
  ⟨⟨2673259282, 38654705664⟩, 32, [], 32⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2673259282 38654705664 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 145051 (mod 2097152): B = 2673591058 (mod 38654705664), clock 32, endpoint 26796323 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨2673591058, 38654705664⟩, 32, [], 32⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2673591058 38654705664 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 145068 (mod 2097152): B = 2673904402 (mod 38654705664), clock 32, endpoint 26799464 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨2673904402, 38654705664⟩, 32, [], 32⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2673904402 38654705664 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 145089 (mod 2097152): B = 2674291474 (mod 38654705664), clock 32, endpoint 26803343 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨2674291474, 38654705664⟩, 32, [], 32⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2674291474 38654705664 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 145185 (mod 2097152): B = 2676060946 (mod 38654705664), clock 32, endpoint 80463233 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨2676060946, 38654705664⟩, 32, [], 32⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676060946 38654705664 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 145252 (mod 2097152): B = 2677295890 (mod 38654705664), clock 32, endpoint 26833457 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨2677295890, 38654705664⟩, 32, [], 32⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2677295890 38654705664 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 145296 (mod 2097152): B = 2678106898 (mod 38654705664), clock 32, endpoint 26841584 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨2678106898, 38654705664⟩, 32, [], 32⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2678106898 38654705664 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 145348 (mod 2097152): B = 2679065362 (mod 38654705664), clock 32, endpoint 2983466 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨2679065362, 38654705664⟩, 32, [], 32⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2679065362 38654705664 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 145488 (mod 2097152): B = 2681645842 (mod 38654705664), clock 32, endpoint 26877053 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨2681645842, 38654705664⟩, 32, [], 32⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2681645842 38654705664 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 145973 (mod 2097152): B = 2690585362 (mod 38654705664), clock 32, endpoint 80899949 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨2690585362, 38654705664⟩, 32, [], 32⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2690585362 38654705664 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 145982 (mod 2097152): B = 2690751250 (mod 38654705664), clock 32, endpoint 2996480 + 43046721 z. -/
def route640 : Chain :=
  ⟨⟨2690751250, 38654705664⟩, 32, [], 32⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2690751250 38654705664 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 146049 (mod 2097152): B = 2691986194 (mod 38654705664), clock 32, endpoint 80942069 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨2691986194, 38654705664⟩, 32, [], 32⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2691986194 38654705664 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 146116 (mod 2097152): B = 2693221138 (mod 38654705664), clock 32, endpoint 80979203 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨2693221138, 38654705664⟩, 32, [], 32⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2693221138 38654705664 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 146233 (mod 2097152): B = 2695377682 (mod 38654705664), clock 32, endpoint 243132131 + 3486784401 z. -/
def route643 : Chain :=
  ⟨⟨2695377682, 38654705664⟩, 32, [], 32⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695377682 38654705664 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 146246 (mod 2097152): B = 2695617298 (mod 38654705664), clock 32, endpoint 27017084 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨2695617298, 38654705664⟩, 32, [], 32⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2695617298 38654705664 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 146594 (mod 2097152): B = 2702031634 (mod 38654705664), clock 32, endpoint 243732341 + 3486784401 z. -/
def route645 : Chain :=
  ⟨⟨2702031634, 38654705664⟩, 32, [], 32⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2702031634 38654705664 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 146760 (mod 2097152): B = 2705091346 (mod 38654705664), clock 32, endpoint 244008335 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨2705091346, 38654705664⟩, 32, [], 32⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705091346 38654705664 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 146914 (mod 2097152): B = 2707929874 (mod 38654705664), clock 32, endpoint 81421463 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨2707929874, 38654705664⟩, 32, [], 32⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707929874 38654705664 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 147260 (mod 2097152): B = 2714307346 (mod 38654705664), clock 32, endpoint 81613217 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨2714307346, 38654705664⟩, 32, [], 32⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2714307346 38654705664 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 147298 (mod 2097152): B = 2715007762 (mod 38654705664), clock 32, endpoint 81634277 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨2715007762, 38654705664⟩, 32, [], 32⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715007762 38654705664 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 147324 (mod 2097152): B = 2715486994 (mod 38654705664), clock 32, endpoint 81648686 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨2715486994, 38654705664⟩, 32, [], 32⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715486994 38654705664 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 147336 (mod 2097152): B = 2715708178 (mod 38654705664), clock 32, endpoint 81655337 + 1162261467 z. -/
def route651 : Chain :=
  ⟨⟨2715708178, 38654705664⟩, 32, [], 32⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2715708178 38654705664 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 147601 (mod 2097152): B = 2720592658 (mod 38654705664), clock 32, endpoint 27267401 + 387420489 z. -/
def route652 : Chain :=
  ⟨⟨2720592658, 38654705664⟩, 32, [], 32⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2720592658 38654705664 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 148517 (mod 2097152): B = 2737476370 (mod 38654705664), clock 32, endpoint 246929573 + 3486784401 z. -/
def route653 : Chain :=
  ⟨⟨2737476370, 38654705664⟩, 32, [], 32⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737476370 38654705664 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 148526 (mod 2097152): B = 2737642258 (mod 38654705664), clock 32, endpoint 27438284 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨2737642258, 38654705664⟩, 32, [], 32⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2737642258 38654705664 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 148732 (mod 2097152): B = 2741439250 (mod 38654705664), clock 32, endpoint 82429013 + 1162261467 z. -/
def route655 : Chain :=
  ⟨⟨2741439250, 38654705664⟩, 32, [], 32⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741439250 38654705664 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 148744 (mod 2097152): B = 2741660434 (mod 38654705664), clock 32, endpoint 82435664 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨2741660434, 38654705664⟩, 32, [], 32⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741660434 38654705664 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 148857 (mod 2097152): B = 2743743250 (mod 38654705664), clock 32, endpoint 27499430 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨2743743250, 38654705664⟩, 32, [], 32⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2743743250 38654705664 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 149047 (mod 2097152): B = 2747245330 (mod 38654705664), clock 32, endpoint 27534530 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨2747245330, 38654705664⟩, 32, [], 32⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2747245330 38654705664 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 149256 (mod 2097152): B = 2751097618 (mod 38654705664), clock 32, endpoint 27573140 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨2751097618, 38654705664⟩, 32, [], 32⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2751097618 38654705664 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 149446 (mod 2097152): B = 2754599698 (mod 38654705664), clock 32, endpoint 27608240 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨2754599698, 38654705664⟩, 32, [], 32⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2754599698 38654705664 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 149859 (mod 2097152): B = 2762212114 (mod 38654705664), clock 32, endpoint 9228179 + 129140163 z. -/
def route661 : Chain :=
  ⟨⟨2762212114, 38654705664⟩, 32, [], 32⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2762212114 38654705664 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 149903 (mod 2097152): B = 2763023122 (mod 38654705664), clock 32, endpoint 83077994 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨2763023122, 38654705664⟩, 32, [], 32⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2763023122 38654705664 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 150069 (mod 2097152): B = 2766082834 (mod 38654705664), clock 32, endpoint 249509972 + 3486784401 z. -/
def route663 : Chain :=
  ⟨⟨2766082834, 38654705664⟩, 32, [], 32⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2766082834 38654705664 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 150857 (mod 2097152): B = 2780607250 (mod 38654705664), clock 32, endpoint 83606708 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨2780607250, 38654705664⟩, 32, [], 32⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2780607250 38654705664 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 151116 (mod 2097152): B = 2785381138 (mod 38654705664), clock 32, endpoint 27916751 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨2785381138, 38654705664⟩, 32, [], 32⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785381138 38654705664 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 151225 (mod 2097152): B = 2787390226 (mod 38654705664), clock 32, endpoint 83810657 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨2787390226, 38654705664⟩, 32, [], 32⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2787390226 38654705664 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 151351 (mod 2097152): B = 2789712658 (mod 38654705664), clock 32, endpoint 83880488 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨2789712658, 38654705664⟩, 32, [], 32⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2789712658 38654705664 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 151409 (mod 2097152): B = 2790781714 (mod 38654705664), clock 32, endpoint 251737895 + 3486784401 z. -/
def route668 : Chain :=
  ⟨⟨2790781714, 38654705664⟩, 32, [], 32⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2790781714 38654705664 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 152471 (mod 2097152): B = 2810356498 (mod 38654705664), clock 32, endpoint 28167068 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨2810356498, 38654705664⟩, 32, [], 32⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2810356498 38654705664 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 152552 (mod 2097152): B = 2811849490 (mod 38654705664), clock 32, endpoint 253638278 + 3486784401 z. -/
def route670 : Chain :=
  ⟨⟨2811849490, 38654705664⟩, 32, [], 32⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2811849490 38654705664 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 152655 (mod 2097152): B = 2813747986 (mod 38654705664), clock 32, endpoint 28201061 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨2813747986, 38654705664⟩, 32, [], 32⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2813747986 38654705664 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 152737 (mod 2097152): B = 2815259410 (mod 38654705664), clock 32, endpoint 28216208 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨2815259410, 38654705664⟩, 32, [], 32⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815259410 38654705664 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 152805 (mod 2097152): B = 2816512786 (mod 38654705664), clock 32, endpoint 254058923 + 3486784401 z. -/
def route673 : Chain :=
  ⟨⟨2816512786, 38654705664⟩, 32, [], 32⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2816512786 38654705664 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 152870 (mod 2097152): B = 2817710866 (mod 38654705664), clock 32, endpoint 28240778 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨2817710866, 38654705664⟩, 32, [], 32⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2817710866 38654705664 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 152984 (mod 2097152): B = 2819812114 (mod 38654705664), clock 32, endpoint 28261838 + 387420489 z. -/
def route675 : Chain :=
  ⟨⟨2819812114, 38654705664⟩, 32, [], 32⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2819812114 38654705664 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 153176 (mod 2097152): B = 2823351058 (mod 38654705664), clock 32, endpoint 28297307 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨2823351058, 38654705664⟩, 32, [], 32⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2823351058 38654705664 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 153310 (mod 2097152): B = 2825820946 (mod 38654705664), clock 32, endpoint 84966185 + 1162261467 z. -/
def route677 : Chain :=
  ⟨⟨2825820946, 38654705664⟩, 32, [], 32⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2825820946 38654705664 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 153364 (mod 2097152): B = 2826816274 (mod 38654705664), clock 32, endpoint 254988344 + 3486784401 z. -/
def route678 : Chain :=
  ⟨⟨2826816274, 38654705664⟩, 32, [], 32⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2826816274 38654705664 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 153385 (mod 2097152): B = 2827203346 (mod 38654705664), clock 32, endpoint 28335917 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨2827203346, 38654705664⟩, 32, [], 32⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2827203346 38654705664 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 153823 (mod 2097152): B = 2835276562 (mod 38654705664), clock 32, endpoint 85250495 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨2835276562, 38654705664⟩, 32, [], 32⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2835276562 38654705664 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 153927 (mod 2097152): B = 2837193490 (mod 38654705664), clock 32, endpoint 85308131 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨2837193490, 38654705664⟩, 32, [], 32⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2837193490 38654705664 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 153982 (mod 2097152): B = 2838207250 (mod 38654705664), clock 32, endpoint 9482069 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨2838207250, 38654705664⟩, 32, [], 32⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2838207250 38654705664 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 154032 (mod 2097152): B = 2839128850 (mod 38654705664), clock 32, endpoint 85366325 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨2839128850, 38654705664⟩, 32, [], 32⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839128850 38654705664 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 154558 (mod 2097152): B = 2848824082 (mod 38654705664), clock 32, endpoint 9517538 + 129140163 z. -/
def route684 : Chain :=
  ⟨⟨2848824082, 38654705664⟩, 32, [], 32⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2848824082 38654705664 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 154761 (mod 2097152): B = 2852565778 (mod 38654705664), clock 32, endpoint 771933071 + 10460353203 z. -/
def route685 : Chain :=
  ⟨⟨2852565778, 38654705664⟩, 32, [], 32⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852565778 38654705664 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 154846 (mod 2097152): B = 2854132498 (mod 38654705664), clock 32, endpoint 28605818 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨2854132498, 38654705664⟩, 32, [], 32⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2854132498 38654705664 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 155176 (mod 2097152): B = 2860215058 (mod 38654705664), clock 32, endpoint 86000339 + 1162261467 z. -/
def route687 : Chain :=
  ⟨⟨2860215058, 38654705664⟩, 32, [], 32⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860215058 38654705664 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 155441 (mod 2097152): B = 2865099538 (mod 38654705664), clock 32, endpoint 258441617 + 3486784401 z. -/
def route688 : Chain :=
  ⟨⟨2865099538, 38654705664⟩, 32, [], 32⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2865099538 38654705664 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 156258 (mod 2097152): B = 2880158482 (mod 38654705664), clock 32, endpoint 28866665 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨2880158482, 38654705664⟩, 32, [], 32⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2880158482 38654705664 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 156453 (mod 2097152): B = 2883752722 (mod 38654705664), clock 32, endpoint 260124191 + 3486784401 z. -/
def route690 : Chain :=
  ⟨⟨2883752722, 38654705664⟩, 32, [], 32⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2883752722 38654705664 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 156553 (mod 2097152): B = 2885595922 (mod 38654705664), clock 32, endpoint 86763485 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨2885595922, 38654705664⟩, 32, [], 32⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2885595922 38654705664 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 156752 (mod 2097152): B = 2889263890 (mod 38654705664), clock 32, endpoint 28957925 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨2889263890, 38654705664⟩, 32, [], 32⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2889263890 38654705664 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 156942 (mod 2097152): B = 2892765970 (mod 38654705664), clock 32, endpoint 28993025 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨2892765970, 38654705664⟩, 32, [], 32⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892765970 38654705664 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 156963 (mod 2097152): B = 2893153042 (mod 38654705664), clock 32, endpoint 28996904 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨2893153042, 38654705664⟩, 32, [], 32⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2893153042 38654705664 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 157039 (mod 2097152): B = 2894553874 (mod 38654705664), clock 32, endpoint 29010944 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨2894553874, 38654705664⟩, 32, [], 32⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894553874 38654705664 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 157059 (mod 2097152): B = 2894922514 (mod 38654705664), clock 32, endpoint 87043916 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨2894922514, 38654705664⟩, 32, [], 32⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894922514 38654705664 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 157077 (mod 2097152): B = 2895254290 (mod 38654705664), clock 32, endpoint 29017964 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨2895254290, 38654705664⟩, 32, [], 32⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2895254290 38654705664 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 157165 (mod 2097152): B = 2896876306 (mod 38654705664), clock 32, endpoint 3226025 + 43046721 z. -/
def route698 : Chain :=
  ⟨⟨2896876306, 38654705664⟩, 32, [], 32⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2896876306 38654705664 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 157229 (mod 2097152): B = 2898055954 (mod 38654705664), clock 32, endpoint 29046044 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨2898055954, 38654705664⟩, 32, [], 32⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898055954 38654705664 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 157457 (mod 2097152): B = 2902258450 (mod 38654705664), clock 32, endpoint 29088164 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨2902258450, 38654705664⟩, 32, [], 32⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2902258450 38654705664 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 157680 (mod 2097152): B = 2906368786 (mod 38654705664), clock 32, endpoint 9709787 + 129140163 z. -/
def route701 : Chain :=
  ⟨⟨2906368786, 38654705664⟩, 32, [], 32⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2906368786 38654705664 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 157940 (mod 2097152): B = 2911161106 (mod 38654705664), clock 32, endpoint 9725798 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨2911161106, 38654705664⟩, 32, [], 32⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2911161106 38654705664 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 157993 (mod 2097152): B = 2912138002 (mod 38654705664), clock 32, endpoint 262684640 + 3486784401 z. -/
def route703 : Chain :=
  ⟨⟨2912138002, 38654705664⟩, 32, [], 32⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2912138002 38654705664 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 158023 (mod 2097152): B = 2912690962 (mod 38654705664), clock 32, endpoint 262734518 + 3486784401 z. -/
def route704 : Chain :=
  ⟨⟨2912690962, 38654705664⟩, 32, [], 32⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2912690962 38654705664 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 158068 (mod 2097152): B = 2913520402 (mod 38654705664), clock 32, endpoint 87603113 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨2913520402, 38654705664⟩, 32, [], 32⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2913520402 38654705664 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 158104 (mod 2097152): B = 2914183954 (mod 38654705664), clock 32, endpoint 87623066 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨2914183954, 38654705664⟩, 32, [], 32⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2914183954 38654705664 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 158145 (mod 2097152): B = 2914939666 (mod 38654705664), clock 32, endpoint 262937360 + 3486784401 z. -/
def route707 : Chain :=
  ⟨⟨2914939666, 38654705664⟩, 32, [], 32⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2914939666 38654705664 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 158174 (mod 2097152): B = 2915474194 (mod 38654705664), clock 32, endpoint 9740207 + 129140163 z. -/
def route708 : Chain :=
  ⟨⟨2915474194, 38654705664⟩, 32, [], 32⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2915474194 38654705664 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 158544 (mod 2097152): B = 2922294034 (mod 38654705664), clock 32, endpoint 263600750 + 3486784401 z. -/
def route709 : Chain :=
  ⟨⟨2922294034, 38654705664⟩, 32, [], 32⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2922294034 38654705664 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 158671 (mod 2097152): B = 2924634898 (mod 38654705664), clock 32, endpoint 87937301 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨2924634898, 38654705664⟩, 32, [], 32⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2924634898 38654705664 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 159286 (mod 2097152): B = 2935970578 (mod 38654705664), clock 32, endpoint 88278140 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨2935970578, 38654705664⟩, 32, [], 32⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2935970578 38654705664 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 160186 (mod 2097152): B = 2952559378 (mod 38654705664), clock 32, endpoint 3288035 + 43046721 z. -/
def route712 : Chain :=
  ⟨⟨2952559378, 38654705664⟩, 32, [], 32⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2952559378 38654705664 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 160653 (mod 2097152): B = 2961167122 (mod 38654705664), clock 32, endpoint 29678582 + 387420489 z. -/
def route713 : Chain :=
  ⟨⟨2961167122, 38654705664⟩, 32, [], 32⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2961167122 38654705664 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 161301 (mod 2097152): B = 2973111058 (mod 38654705664), clock 32, endpoint 29798291 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨2973111058, 38654705664⟩, 32, [], 32⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2973111058 38654705664 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 161396 (mod 2097152): B = 2974862098 (mod 38654705664), clock 32, endpoint 29815841 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨2974862098, 38654705664⟩, 32, [], 32⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2974862098 38654705664 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 161636 (mod 2097152): B = 2979285778 (mod 38654705664), clock 32, endpoint 3317798 + 43046721 z. -/
def route716 : Chain :=
  ⟨⟨2979285778, 38654705664⟩, 32, [], 32⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2979285778 38654705664 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 161798 (mod 2097152): B = 2982271762 (mod 38654705664), clock 32, endpoint 89670314 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨2982271762, 38654705664⟩, 32, [], 32⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982271762 38654705664 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 161980 (mod 2097152): B = 2985626386 (mod 38654705664), clock 32, endpoint 9974576 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨2985626386, 38654705664⟩, 32, [], 32⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2985626386 38654705664 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 163088 (mod 2097152): B = 3006049042 (mod 38654705664), clock 32, endpoint 90385247 + 1162261467 z. -/
def route719 : Chain :=
  ⟨⟨3006049042, 38654705664⟩, 32, [], 32⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006049042 38654705664 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 163289 (mod 2097152): B = 3009753874 (mod 38654705664), clock 32, endpoint 90496640 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨3009753874, 38654705664⟩, 32, [], 32⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3009753874 38654705664 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 163414 (mod 2097152): B = 3012057874 (mod 38654705664), clock 32, endpoint 30188639 + 387420489 z. -/
def route721 : Chain :=
  ⟨⟨3012057874, 38654705664⟩, 32, [], 32⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3012057874 38654705664 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 163832 (mod 2097152): B = 3019762450 (mod 38654705664), clock 32, endpoint 30265859 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨3019762450, 38654705664⟩, 32, [], 32⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3019762450 38654705664 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 164636 (mod 2097152): B = 3034581778 (mod 38654705664), clock 32, endpoint 91243160 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨3034581778, 38654705664⟩, 32, [], 32⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3034581778 38654705664 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 164652 (mod 2097152): B = 3034876690 (mod 38654705664), clock 32, endpoint 821268254 + 10460353203 z. -/
def route724 : Chain :=
  ⟨⟨3034876690, 38654705664⟩, 32, [], 32⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3034876690 38654705664 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 164668 (mod 2097152): B = 3035171602 (mod 38654705664), clock 32, endpoint 30420299 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨3035171602, 38654705664⟩, 32, [], 32⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3035171602 38654705664 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 164744 (mod 2097152): B = 3036572434 (mod 38654705664), clock 32, endpoint 30434339 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨3036572434, 38654705664⟩, 32, [], 32⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3036572434 38654705664 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 164798 (mod 2097152): B = 3037567762 (mod 38654705664), clock 32, endpoint 91332947 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨3037567762, 38654705664⟩, 32, [], 32⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3037567762 38654705664 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 164910 (mod 2097152): B = 3039632146 (mod 38654705664), clock 32, endpoint 3385001 + 43046721 z. -/
def route728 : Chain :=
  ⟨⟨3039632146, 38654705664⟩, 32, [], 32⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3039632146 38654705664 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 164955 (mod 2097152): B = 3040461586 (mod 38654705664), clock 32, endpoint 30473318 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨3040461586, 38654705664⟩, 32, [], 32⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040461586 38654705664 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 164993 (mod 2097152): B = 3041162002 (mod 38654705664), clock 32, endpoint 30480338 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨3041162002, 38654705664⟩, 32, [], 32⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3041162002 38654705664 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 165086 (mod 2097152): B = 3042876178 (mod 38654705664), clock 32, endpoint 30497519 + 387420489 z. -/
def route731 : Chain :=
  ⟨⟨3042876178, 38654705664⟩, 32, [], 32⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3042876178 38654705664 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 165238 (mod 2097152): B = 3045677842 (mod 38654705664), clock 32, endpoint 274730393 + 3486784401 z. -/
def route732 : Chain :=
  ⟨⟨3045677842, 38654705664⟩, 32, [], 32⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3045677842 38654705664 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 165805 (mod 2097152): B = 3056128786 (mod 38654705664), clock 32, endpoint 10210115 + 129140163 z. -/
def route733 : Chain :=
  ⟨⟨3056128786, 38654705664⟩, 32, [], 32⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3056128786 38654705664 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 165827 (mod 2097152): B = 3056534290 (mod 38654705664), clock 32, endpoint 827129009 + 10460353203 z. -/
def route734 : Chain :=
  ⟨⟨3056534290, 38654705664⟩, 32, [], 32⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3056534290 38654705664 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 165877 (mod 2097152): B = 3057455890 (mod 38654705664), clock 32, endpoint 91930934 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨3057455890, 38654705664⟩, 32, [], 32⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3057455890 38654705664 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 166029 (mod 2097152): B = 3060257554 (mod 38654705664), clock 32, endpoint 92015174 + 1162261467 z. -/
def route736 : Chain :=
  ⟨⟨3060257554, 38654705664⟩, 32, [], 32⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3060257554 38654705664 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 166068 (mod 2097152): B = 3060976402 (mod 38654705664), clock 32, endpoint 30678932 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨3060976402, 38654705664⟩, 32, [], 32⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3060976402 38654705664 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 166159 (mod 2097152): B = 3062653714 (mod 38654705664), clock 32, endpoint 30695741 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨3062653714, 38654705664⟩, 32, [], 32⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3062653714 38654705664 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 166363 (mod 2097152): B = 3066413842 (mod 38654705664), clock 32, endpoint 30733427 + 387420489 z. -/
def route739 : Chain :=
  ⟨⟨3066413842, 38654705664⟩, 32, [], 32⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3066413842 38654705664 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 166540 (mod 2097152): B = 3069676306 (mod 38654705664), clock 32, endpoint 10255376 + 129140163 z. -/
def route740 : Chain :=
  ⟨⟨3069676306, 38654705664⟩, 32, [], 32⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3069676306 38654705664 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 167228 (mod 2097152): B = 3082357522 (mod 38654705664), clock 32, endpoint 92679671 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨3082357522, 38654705664⟩, 32, [], 32⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3082357522 38654705664 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 167529 (mod 2097152): B = 3087905554 (mod 38654705664), clock 32, endpoint 278539463 + 3486784401 z. -/
def route742 : Chain :=
  ⟨⟨3087905554, 38654705664⟩, 32, [], 32⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3087905554 38654705664 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 167793 (mod 2097152): B = 3092771602 (mod 38654705664), clock 32, endpoint 836935193 + 10460353203 z. -/
def route743 : Chain :=
  ⟨⟨3092771602, 38654705664⟩, 32, [], 32⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3092771602 38654705664 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 167977 (mod 2097152): B = 3096163090 (mod 38654705664), clock 32, endpoint 279284321 + 3486784401 z. -/
def route744 : Chain :=
  ⟨⟨3096163090, 38654705664⟩, 32, [], 32⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3096163090 38654705664 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 168401 (mod 2097152): B = 3103978258 (mod 38654705664), clock 32, endpoint 93329759 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨3103978258, 38654705664⟩, 32, [], 32⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3103978258 38654705664 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 168412 (mod 2097152): B = 3104181010 (mod 38654705664), clock 32, endpoint 3456884 + 43046721 z. -/
def route746 : Chain :=
  ⟨⟨3104181010, 38654705664⟩, 32, [], 32⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3104181010 38654705664 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 168446 (mod 2097152): B = 3104807698 (mod 38654705664), clock 32, endpoint 10372745 + 129140163 z. -/
def route747 : Chain :=
  ⟨⟨3104807698, 38654705664⟩, 32, [], 32⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3104807698 38654705664 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 168565 (mod 2097152): B = 3107001106 (mod 38654705664), clock 32, endpoint 280261946 + 3486784401 z. -/
def route748 : Chain :=
  ⟨⟨3107001106, 38654705664⟩, 32, [], 32⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3107001106 38654705664 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 168687 (mod 2097152): B = 3109249810 (mod 38654705664), clock 32, endpoint 280464788 + 3486784401 z. -/
def route749 : Chain :=
  ⟨⟨3109249810, 38654705664⟩, 32, [], 32⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3109249810 38654705664 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 168761 (mod 2097152): B = 3110613778 (mod 38654705664), clock 32, endpoint 31176425 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨3110613778, 38654705664⟩, 32, [], 32⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3110613778 38654705664 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 169008 (mod 2097152): B = 3115166482 (mod 38654705664), clock 32, endpoint 31222055 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨3115166482, 38654705664⟩, 32, [], 32⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3115166482 38654705664 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 169039 (mod 2097152): B = 3115737874 (mod 38654705664), clock 32, endpoint 3469754 + 43046721 z. -/
def route752 : Chain :=
  ⟨⟨3115737874, 38654705664⟩, 32, [], 32⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3115737874 38654705664 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 169142 (mod 2097152): B = 3117636370 (mod 38654705664), clock 32, endpoint 93740429 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨3117636370, 38654705664⟩, 32, [], 32⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117636370 38654705664 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 169332 (mod 2097152): B = 3121138450 (mod 38654705664), clock 32, endpoint 93845729 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨3121138450, 38654705664⟩, 32, [], 32⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3121138450 38654705664 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 169820 (mod 2097152): B = 3130133266 (mod 38654705664), clock 32, endpoint 10457354 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨3130133266, 38654705664⟩, 32, [], 32⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3130133266 38654705664 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 169903 (mod 2097152): B = 3131663122 (mod 38654705664), clock 32, endpoint 10462466 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨3131663122, 38654705664⟩, 32, [], 32⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3131663122 38654705664 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 169911 (mod 2097152): B = 3131810578 (mod 38654705664), clock 32, endpoint 94166615 + 1162261467 z. -/
def route757 : Chain :=
  ⟨⟨3131810578, 38654705664⟩, 32, [], 32⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3131810578 38654705664 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 169973 (mod 2097152): B = 3132953362 (mod 38654705664), clock 32, endpoint 282602927 + 3486784401 z. -/
def route758 : Chain :=
  ⟨⟨3132953362, 38654705664⟩, 32, [], 32⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3132953362 38654705664 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 170048 (mod 2097152): B = 3134335762 (mod 38654705664), clock 32, endpoint 10471394 + 129140163 z. -/
def route759 : Chain :=
  ⟨⟨3134335762, 38654705664⟩, 32, [], 32⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134335762 38654705664 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 170193 (mod 2097152): B = 3137008402 (mod 38654705664), clock 32, endpoint 282968705 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨3137008402, 38654705664⟩, 32, [], 32⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137008402 38654705664 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 170209 (mod 2097152): B = 3137303314 (mod 38654705664), clock 32, endpoint 282995309 + 3486784401 z. -/
def route761 : Chain :=
  ⟨⟨3137303314, 38654705664⟩, 32, [], 32⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137303314 38654705664 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 170390 (mod 2097152): B = 3140639506 (mod 38654705664), clock 32, endpoint 10492454 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨3140639506, 38654705664⟩, 32, [], 32⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3140639506 38654705664 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 170532 (mod 2097152): B = 3143256850 (mod 38654705664), clock 32, endpoint 283532339 + 3486784401 z. -/
def route763 : Chain :=
  ⟨⟨3143256850, 38654705664⟩, 32, [], 32⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3143256850 38654705664 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 170578 (mod 2097152): B = 3144104722 (mod 38654705664), clock 32, endpoint 3501344 + 43046721 z. -/
def route764 : Chain :=
  ⟨⟨3144104722, 38654705664⟩, 32, [], 32⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3144104722 38654705664 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 170678 (mod 2097152): B = 3145947922 (mod 38654705664), clock 32, endpoint 31530566 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨3145947922, 38654705664⟩, 32, [], 32⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3145947922 38654705664 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 170761 (mod 2097152): B = 3147477778 (mod 38654705664), clock 32, endpoint 94637693 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨3147477778, 38654705664⟩, 32, [], 32⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147477778 38654705664 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 171091 (mod 2097152): B = 3153560338 (mod 38654705664), clock 32, endpoint 94820582 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨3153560338, 38654705664⟩, 32, [], 32⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3153560338 38654705664 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 171256 (mod 2097152): B = 3156601618 (mod 38654705664), clock 32, endpoint 284736080 + 3486784401 z. -/
def route768 : Chain :=
  ⟨⟨3156601618, 38654705664⟩, 32, [], 32⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3156601618 38654705664 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 171368 (mod 2097152): B = 3158666002 (mod 38654705664), clock 32, endpoint 31658033 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨3158666002, 38654705664⟩, 32, [], 32⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3158666002 38654705664 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 171524 (mod 2097152): B = 3161541394 (mod 38654705664), clock 32, endpoint 10562285 + 129140163 z. -/
def route770 : Chain :=
  ⟨⟨3161541394, 38654705664⟩, 32, [], 32⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3161541394 38654705664 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 171897 (mod 2097152): B = 3168416530 (mod 38654705664), clock 32, endpoint 285801824 + 3486784401 z. -/
def route771 : Chain :=
  ⟨⟨3168416530, 38654705664⟩, 32, [], 32⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3168416530 38654705664 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 171976 (mod 2097152): B = 3169872658 (mod 38654705664), clock 32, endpoint 31770353 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨3169872658, 38654705664⟩, 32, [], 32⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3169872658 38654705664 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 172795 (mod 2097152): B = 3184968466 (mod 38654705664), clock 32, endpoint 31921652 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨3184968466, 38654705664⟩, 32, [], 32⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3184968466 38654705664 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 172891 (mod 2097152): B = 3186737938 (mod 38654705664), clock 32, endpoint 95818160 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨3186737938, 38654705664⟩, 32, [], 32⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3186737938 38654705664 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 172947 (mod 2097152): B = 3187770130 (mod 38654705664), clock 32, endpoint 31949732 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨3187770130, 38654705664⟩, 32, [], 32⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3187770130 38654705664 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 172966 (mod 2097152): B = 3188120338 (mod 38654705664), clock 32, endpoint 31953242 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨3188120338, 38654705664⟩, 32, [], 32⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3188120338 38654705664 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 173080 (mod 2097152): B = 3190221586 (mod 38654705664), clock 32, endpoint 31974302 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨3190221586, 38654705664⟩, 32, [], 32⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3190221586 38654705664 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 173116 (mod 2097152): B = 3190885138 (mod 38654705664), clock 32, endpoint 31980953 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨3190885138, 38654705664⟩, 32, [], 32⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3190885138 38654705664 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 173119 (mod 2097152): B = 3190940434 (mod 38654705664), clock 32, endpoint 95944520 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨3190940434, 38654705664⟩, 32, [], 32⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3190940434 38654705664 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 173273 (mod 2097152): B = 3193778962 (mod 38654705664), clock 32, endpoint 96029867 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨3193778962, 38654705664⟩, 32, [], 32⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3193778962 38654705664 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 173305 (mod 2097152): B = 3194368786 (mod 38654705664), clock 32, endpoint 288142805 + 3486784401 z. -/
def route781 : Chain :=
  ⟨⟨3194368786, 38654705664⟩, 32, [], 32⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3194368786 38654705664 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 173772 (mod 2097152): B = 3202976530 (mod 38654705664), clock 32, endpoint 10700714 + 129140163 z. -/
def route782 : Chain :=
  ⟨⟨3202976530, 38654705664⟩, 32, [], 32⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3202976530 38654705664 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 173793 (mod 2097152): B = 3203363602 (mod 38654705664), clock 32, endpoint 96318056 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨3203363602, 38654705664⟩, 32, [], 32⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3203363602 38654705664 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 173952 (mod 2097152): B = 3206294290 (mod 38654705664), clock 32, endpoint 32135393 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨3206294290, 38654705664⟩, 32, [], 32⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3206294290 38654705664 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 173968 (mod 2097152): B = 3206589202 (mod 38654705664), clock 32, endpoint 10712783 + 129140163 z. -/
def route785 : Chain :=
  ⟨⟨3206589202, 38654705664⟩, 32, [], 32⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3206589202 38654705664 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 173975 (mod 2097152): B = 3206718226 (mod 38654705664), clock 32, endpoint 32139641 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨3206718226, 38654705664⟩, 32, [], 32⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3206718226 38654705664 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 174136 (mod 2097152): B = 3209685778 (mod 38654705664), clock 32, endpoint 289524449 + 3486784401 z. -/
def route787 : Chain :=
  ⟨⟨3209685778, 38654705664⟩, 32, [], 32⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209685778 38654705664 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 174224 (mod 2097152): B = 3211307794 (mod 38654705664), clock 32, endpoint 289670762 + 3486784401 z. -/
def route788 : Chain :=
  ⟨⟨3211307794, 38654705664⟩, 32, [], 32⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3211307794 38654705664 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 174337 (mod 2097152): B = 3213390610 (mod 38654705664), clock 32, endpoint 289858637 + 3486784401 z. -/
def route789 : Chain :=
  ⟨⟨3213390610, 38654705664⟩, 32, [], 32⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3213390610 38654705664 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 174348 (mod 2097152): B = 3213593362 (mod 38654705664), clock 32, endpoint 10736183 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨3213593362, 38654705664⟩, 32, [], 32⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3213593362 38654705664 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 174504 (mod 2097152): B = 3216468754 (mod 38654705664), clock 32, endpoint 290136296 + 3486784401 z. -/
def route791 : Chain :=
  ⟨⟨3216468754, 38654705664⟩, 32, [], 32⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3216468754 38654705664 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 174633 (mod 2097152): B = 3218846482 (mod 38654705664), clock 32, endpoint 290350775 + 3486784401 z. -/
def route792 : Chain :=
  ⟨⟨3218846482, 38654705664⟩, 32, [], 32⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218846482 38654705664 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 174864 (mod 2097152): B = 3223104274 (mod 38654705664), clock 32, endpoint 32303873 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨3223104274, 38654705664⟩, 32, [], 32⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3223104274 38654705664 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 175080 (mod 2097152): B = 3227085586 (mod 38654705664), clock 32, endpoint 97031324 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨3227085586, 38654705664⟩, 32, [], 32⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227085586 38654705664 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 175144 (mod 2097152): B = 3228265234 (mod 38654705664), clock 32, endpoint 97066793 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨3228265234, 38654705664⟩, 32, [], 32⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228265234 38654705664 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 175592 (mod 2097152): B = 3236522770 (mod 38654705664), clock 32, endpoint 32438360 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨3236522770, 38654705664⟩, 32, [], 32⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3236522770 38654705664 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 175817 (mod 2097152): B = 3240669970 (mod 38654705664), clock 32, endpoint 292319327 + 3486784401 z. -/
def route797 : Chain :=
  ⟨⟨3240669970, 38654705664⟩, 32, [], 32⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3240669970 38654705664 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 175937 (mod 2097152): B = 3242881810 (mod 38654705664), clock 32, endpoint 97506281 + 1162261467 z. -/
def route798 : Chain :=
  ⟨⟨3242881810, 38654705664⟩, 32, [], 32⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3242881810 38654705664 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 176271 (mod 2097152): B = 3249038098 (mod 38654705664), clock 32, endpoint 3618200 + 43046721 z. -/
def route799 : Chain :=
  ⟨⟨3249038098, 38654705664⟩, 32, [], 32⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3249038098 38654705664 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 176357 (mod 2097152): B = 3250623250 (mod 38654705664), clock 32, endpoint 293217146 + 3486784401 z. -/
def route800 : Chain :=
  ⟨⟨3250623250, 38654705664⟩, 32, [], 32⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3250623250 38654705664 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 176508 (mod 2097152): B = 3253406482 (mod 38654705664), clock 32, endpoint 293468204 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨3253406482, 38654705664⟩, 32, [], 32⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3253406482 38654705664 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 176567 (mod 2097152): B = 3254493970 (mod 38654705664), clock 32, endpoint 97855433 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨3254493970, 38654705664⟩, 32, [], 32⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3254493970 38654705664 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 176679 (mod 2097152): B = 3256558354 (mod 38654705664), clock 32, endpoint 293752514 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨3256558354, 38654705664⟩, 32, [], 32⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3256558354 38654705664 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 176704 (mod 2097152): B = 3257019154 (mod 38654705664), clock 32, endpoint 10881263 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨3257019154, 38654705664⟩, 32, [], 32⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257019154 38654705664 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 176732 (mod 2097152): B = 3257535250 (mod 38654705664), clock 32, endpoint 32648960 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨3257535250, 38654705664⟩, 32, [], 32⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257535250 38654705664 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 177079 (mod 2097152): B = 3263931154 (mod 38654705664), clock 32, endpoint 883252694 + 10460353203 z. -/
def route806 : Chain :=
  ⟨⟨3263931154, 38654705664⟩, 32, [], 32⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263931154 38654705664 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 177780 (mod 2097152): B = 3276851986 (mod 38654705664), clock 32, endpoint 98527691 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨3276851986, 38654705664⟩, 32, [], 32⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3276851986 38654705664 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 177793 (mod 2097152): B = 3277091602 (mod 38654705664), clock 32, endpoint 10948322 + 129140163 z. -/
def route808 : Chain :=
  ⟨⟨3277091602, 38654705664⟩, 32, [], 32⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277091602 38654705664 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 177964 (mod 2097152): B = 3280243474 (mod 38654705664), clock 32, endpoint 10958852 + 129140163 z. -/
def route809 : Chain :=
  ⟨⟨3280243474, 38654705664⟩, 32, [], 32⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3280243474 38654705664 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 177967 (mod 2097152): B = 3280298770 (mod 38654705664), clock 32, endpoint 32877110 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨3280298770, 38654705664⟩, 32, [], 32⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3280298770 38654705664 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 178037 (mod 2097152): B = 3281589010 (mod 38654705664), clock 32, endpoint 296010362 + 3486784401 z. -/
def route811 : Chain :=
  ⟨⟨3281589010, 38654705664⟩, 32, [], 32⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281589010 38654705664 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 178414 (mod 2097152): B = 3288537874 (mod 38654705664), clock 32, endpoint 10986563 + 129140163 z. -/
def route812 : Chain :=
  ⟨⟨3288537874, 38654705664⟩, 32, [], 32⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3288537874 38654705664 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 178505 (mod 2097152): B = 3290215186 (mod 38654705664), clock 32, endpoint 296788475 + 3486784401 z. -/
def route813 : Chain :=
  ⟨⟨3290215186, 38654705664⟩, 32, [], 32⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3290215186 38654705664 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 178648 (mod 2097152): B = 3292850962 (mod 38654705664), clock 32, endpoint 11000972 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨3292850962, 38654705664⟩, 32, [], 32⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292850962 38654705664 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 178705 (mod 2097152): B = 3293901586 (mod 38654705664), clock 32, endpoint 297120998 + 3486784401 z. -/
def route815 : Chain :=
  ⟨⟨3293901586, 38654705664⟩, 32, [], 32⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3293901586 38654705664 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 179228 (mod 2097152): B = 3303541522 (mod 38654705664), clock 32, endpoint 99330185 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨3303541522, 38654705664⟩, 32, [], 32⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3303541522 38654705664 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 179436 (mod 2097152): B = 3307375378 (mod 38654705664), clock 32, endpoint 33148487 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨3307375378, 38654705664⟩, 32, [], 32⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3307375378 38654705664 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 180044 (mod 2097152): B = 3318582034 (mod 38654705664), clock 32, endpoint 299347265 + 3486784401 z. -/
def route818 : Chain :=
  ⟨⟨3318582034, 38654705664⟩, 32, [], 32⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3318582034 38654705664 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 180386 (mod 2097152): B = 3324885778 (mod 38654705664), clock 32, endpoint 33323987 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨3324885778, 38654705664⟩, 32, [], 32⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3324885778 38654705664 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 180453 (mod 2097152): B = 3326120722 (mod 38654705664), clock 32, endpoint 100009091 + 1162261467 z. -/
def route820 : Chain :=
  ⟨⟨3326120722, 38654705664⟩, 32, [], 32⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3326120722 38654705664 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 180791 (mod 2097152): B = 3332350738 (mod 38654705664), clock 32, endpoint 100196414 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨3332350738, 38654705664⟩, 32, [], 32⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3332350738 38654705664 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 180918 (mod 2097152): B = 3334691602 (mod 38654705664), clock 32, endpoint 33422267 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨3334691602, 38654705664⟩, 32, [], 32⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3334691602 38654705664 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 181089 (mod 2097152): B = 3337843474 (mod 38654705664), clock 32, endpoint 33453857 + 387420489 z. -/
def route823 : Chain :=
  ⟨⟨3337843474, 38654705664⟩, 32, [], 32⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337843474 38654705664 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 181091 (mod 2097152): B = 3337880338 (mod 38654705664), clock 32, endpoint 33454226 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨3337880338, 38654705664⟩, 32, [], 32⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337880338 38654705664 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 181118 (mod 2097152): B = 3338378002 (mod 38654705664), clock 32, endpoint 11153072 + 129140163 z. -/
def route825 : Chain :=
  ⟨⟨3338378002, 38654705664⟩, 32, [], 32⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3338378002 38654705664 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 181205 (mod 2097152): B = 3339981586 (mod 38654705664), clock 32, endpoint 33475286 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨3339981586, 38654705664⟩, 32, [], 32⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3339981586 38654705664 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 181281 (mod 2097152): B = 3341382418 (mod 38654705664), clock 32, endpoint 33489326 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨3341382418, 38654705664⟩, 32, [], 32⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3341382418 38654705664 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 181502 (mod 2097152): B = 3345455890 (mod 38654705664), clock 32, endpoint 1241858 + 14348907 z. -/
def route828 : Chain :=
  ⟨⟨3345455890, 38654705664⟩, 32, [], 32⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3345455890 38654705664 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 181728 (mod 2097152): B = 3349621522 (mod 38654705664), clock 32, endpoint 100715708 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨3349621522, 38654705664⟩, 32, [], 32⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3349621522 38654705664 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 181751 (mod 2097152): B = 3350045458 (mod 38654705664), clock 32, endpoint 11192051 + 129140163 z. -/
def route830 : Chain :=
  ⟨⟨3350045458, 38654705664⟩, 32, [], 32⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350045458 38654705664 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 182452 (mod 2097152): B = 3362966290 (mod 38654705664), clock 32, endpoint 3745073 + 43046721 z. -/
def route831 : Chain :=
  ⟨⟨3362966290, 38654705664⟩, 32, [], 32⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3362966290 38654705664 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 182878 (mod 2097152): B = 3370818322 (mod 38654705664), clock 32, endpoint 101353052 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨3370818322, 38654705664⟩, 32, [], 32⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3370818322 38654705664 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 183015 (mod 2097152): B = 3373343506 (mod 38654705664), clock 32, endpoint 101428976 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨3373343506, 38654705664⟩, 32, [], 32⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3373343506 38654705664 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 183111 (mod 2097152): B = 3375112978 (mod 38654705664), clock 32, endpoint 304446539 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨3375112978, 38654705664⟩, 32, [], 32⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3375112978 38654705664 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 183136 (mod 2097152): B = 3375573778 (mod 38654705664), clock 32, endpoint 101496035 + 1162261467 z. -/
def route835 : Chain :=
  ⟨⟨3375573778, 38654705664⟩, 32, [], 32⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3375573778 38654705664 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 184544 (mod 2097152): B = 3401526034 (mod 38654705664), clock 32, endpoint 102276362 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨3401526034, 38654705664⟩, 32, [], 32⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3401526034 38654705664 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 184588 (mod 2097152): B = 3402337042 (mod 38654705664), clock 32, endpoint 102300752 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨3402337042, 38654705664⟩, 32, [], 32⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402337042 38654705664 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 184840 (mod 2097152): B = 3406981906 (mod 38654705664), clock 32, endpoint 34146803 + 387420489 z. -/
def route838 : Chain :=
  ⟨⟨3406981906, 38654705664⟩, 32, [], 32⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3406981906 38654705664 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 185939 (mod 2097152): B = 3427238674 (mod 38654705664), clock 32, endpoint 309148451 + 3486784401 z. -/
def route839 : Chain :=
  ⟨⟨3427238674, 38654705664⟩, 32, [], 32⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3427238674 38654705664 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 185967 (mod 2097152): B = 3427754770 (mod 38654705664), clock 32, endpoint 103065002 + 1162261467 z. -/
def route840 : Chain :=
  ⟨⟨3427754770, 38654705664⟩, 32, [], 32⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3427754770 38654705664 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 186041 (mod 2097152): B = 3429118738 (mod 38654705664), clock 32, endpoint 309318041 + 3486784401 z. -/
def route841 : Chain :=
  ⟨⟨3429118738, 38654705664⟩, 32, [], 32⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429118738 38654705664 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 186222 (mod 2097152): B = 3432454930 (mod 38654705664), clock 32, endpoint 11467370 + 129140163 z. -/
def route842 : Chain :=
  ⟨⟨3432454930, 38654705664⟩, 32, [], 32⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432454930 38654705664 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 186564 (mod 2097152): B = 3438758674 (mod 38654705664), clock 32, endpoint 11488430 + 129140163 z. -/
def route843 : Chain :=
  ⟨⟨3438758674, 38654705664⟩, 32, [], 32⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3438758674 38654705664 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 186993 (mod 2097152): B = 3446666002 (mod 38654705664), clock 32, endpoint 310900862 + 3486784401 z. -/
def route844 : Chain :=
  ⟨⟨3446666002, 38654705664⟩, 32, [], 32⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3446666002 38654705664 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 187011 (mod 2097152): B = 3446997778 (mod 38654705664), clock 32, endpoint 103643597 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨3446997778, 38654705664⟩, 32, [], 32⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3446997778 38654705664 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 187113 (mod 2097152): B = 3448877842 (mod 38654705664), clock 32, endpoint 103700126 + 1162261467 z. -/
def route846 : Chain :=
  ⟨⟨3448877842, 38654705664⟩, 32, [], 32⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448877842 38654705664 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 187560 (mod 2097152): B = 3457116946 (mod 38654705664), clock 32, endpoint 935530715 + 10460353203 z. -/
def route847 : Chain :=
  ⟨⟨3457116946, 38654705664⟩, 32, [], 32⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457116946 38654705664 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 187637 (mod 2097152): B = 3458536210 (mod 38654705664), clock 32, endpoint 34663511 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨3458536210, 38654705664⟩, 32, [], 32⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458536210 38654705664 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 187640 (mod 2097152): B = 3458591506 (mod 38654705664), clock 32, endpoint 935929748 + 10460353203 z. -/
def route849 : Chain :=
  ⟨⟨3458591506, 38654705664⟩, 32, [], 32⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458591506 38654705664 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 188540 (mod 2097152): B = 3475180306 (mod 38654705664), clock 32, endpoint 104490983 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨3475180306, 38654705664⟩, 32, [], 32⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475180306 38654705664 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 188707 (mod 2097152): B = 3478258450 (mod 38654705664), clock 32, endpoint 104583536 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨3478258450, 38654705664⟩, 32, [], 32⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3478258450 38654705664 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 188855 (mod 2097152): B = 3480986386 (mod 38654705664), clock 32, endpoint 34888520 + 387420489 z. -/
def route852 : Chain :=
  ⟨⟨3480986386, 38654705664⟩, 32, [], 32⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3480986386 38654705664 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 188856 (mod 2097152): B = 3481004818 (mod 38654705664), clock 32, endpoint 104666114 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨3481004818, 38654705664⟩, 32, [], 32⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3481004818 38654705664 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 188896 (mod 2097152): B = 3481742098 (mod 38654705664), clock 32, endpoint 942194531 + 10460353203 z. -/
def route854 : Chain :=
  ⟨⟨3481742098, 38654705664⟩, 32, [], 32⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3481742098 38654705664 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 189008 (mod 2097152): B = 3483806482 (mod 38654705664), clock 32, endpoint 104750354 + 1162261467 z. -/
def route855 : Chain :=
  ⟨⟨3483806482, 38654705664⟩, 32, [], 32⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483806482 38654705664 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 189121 (mod 2097152): B = 3485889298 (mod 38654705664), clock 32, endpoint 34937660 + 387420489 z. -/
def route856 : Chain :=
  ⟨⟨3485889298, 38654705664⟩, 32, [], 32⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485889298 38654705664 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 189351 (mod 2097152): B = 3490128658 (mod 38654705664), clock 32, endpoint 11660051 + 129140163 z. -/
def route857 : Chain :=
  ⟨⟨3490128658, 38654705664⟩, 32, [], 32⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3490128658 38654705664 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 189761 (mod 2097152): B = 3497685778 (mod 38654705664), clock 32, endpoint 946509050 + 10460353203 z. -/
def route858 : Chain :=
  ⟨⟨3497685778, 38654705664⟩, 32, [], 32⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3497685778 38654705664 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 189857 (mod 2097152): B = 3499455250 (mod 38654705664), clock 32, endpoint 11691209 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨3499455250, 38654705664⟩, 32, [], 32⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3499455250 38654705664 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 190206 (mod 2097152): B = 3505888018 (mod 38654705664), clock 32, endpoint 11712701 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨3505888018, 38654705664⟩, 32, [], 32⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3505888018 38654705664 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 190351 (mod 2097152): B = 3508560658 (mod 38654705664), clock 32, endpoint 11721629 + 129140163 z. -/
def route861 : Chain :=
  ⟨⟨3508560658, 38654705664⟩, 32, [], 32⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3508560658 38654705664 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 190469 (mod 2097152): B = 3510735634 (mod 38654705664), clock 32, endpoint 316680158 + 3486784401 z. -/
def route862 : Chain :=
  ⟨⟨3510735634, 38654705664⟩, 32, [], 32⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3510735634 38654705664 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 190665 (mod 2097152): B = 3514348306 (mod 38654705664), clock 32, endpoint 105668678 + 1162261467 z. -/
def route863 : Chain :=
  ⟨⟨3514348306, 38654705664⟩, 32, [], 32⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3514348306 38654705664 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 190760 (mod 2097152): B = 3516099346 (mod 38654705664), clock 32, endpoint 105721328 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨3516099346, 38654705664⟩, 32, [], 32⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3516099346 38654705664 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 190864 (mod 2097152): B = 3518016274 (mod 38654705664), clock 32, endpoint 11753219 + 129140163 z. -/
def route865 : Chain :=
  ⟨⟨3518016274, 38654705664⟩, 32, [], 32⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3518016274 38654705664 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 191320 (mod 2097152): B = 3526421266 (mod 38654705664), clock 32, endpoint 11781299 + 129140163 z. -/
def route866 : Chain :=
  ⟨⟨3526421266, 38654705664⟩, 32, [], 32⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3526421266 38654705664 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 191353 (mod 2097152): B = 3527029522 (mod 38654705664), clock 32, endpoint 318149921 + 3486784401 z. -/
def route867 : Chain :=
  ⟨⟨3527029522, 38654705664⟩, 32, [], 32⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3527029522 38654705664 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 191839 (mod 2097152): B = 3535987474 (mod 38654705664), clock 32, endpoint 3937754 + 43046721 z. -/
def route868 : Chain :=
  ⟨⟨3535987474, 38654705664⟩, 32, [], 32⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3535987474 38654705664 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 192437 (mod 2097152): B = 3547009810 (mod 38654705664), clock 32, endpoint 106650737 + 1162261467 z. -/
def route869 : Chain :=
  ⟨⟨3547009810, 38654705664⟩, 32, [], 32⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547009810 38654705664 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 192593 (mod 2097152): B = 3549885202 (mod 38654705664), clock 32, endpoint 106737194 + 1162261467 z. -/
def route870 : Chain :=
  ⟨⟨3549885202, 38654705664⟩, 32, [], 32⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3549885202 38654705664 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 192735 (mod 2097152): B = 3552502546 (mod 38654705664), clock 32, endpoint 35605298 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨3552502546, 38654705664⟩, 32, [], 32⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3552502546 38654705664 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 192813 (mod 2097152): B = 3553940242 (mod 38654705664), clock 32, endpoint 35619707 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨3553940242, 38654705664⟩, 32, [], 32⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3553940242 38654705664 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 192966 (mod 2097152): B = 3556760338 (mod 38654705664), clock 32, endpoint 106943915 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨3556760338, 38654705664⟩, 32, [], 32⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556760338 38654705664 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 193079 (mod 2097152): B = 3558843154 (mod 38654705664), clock 32, endpoint 35668847 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨3558843154, 38654705664⟩, 32, [], 32⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3558843154 38654705664 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 193220 (mod 2097152): B = 3561442066 (mod 38654705664), clock 32, endpoint 11898299 + 129140163 z. -/
def route875 : Chain :=
  ⟨⟨3561442066, 38654705664⟩, 32, [], 32⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561442066 38654705664 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 193250 (mod 2097152): B = 3561995026 (mod 38654705664), clock 32, endpoint 35700437 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨3561995026, 38654705664⟩, 32, [], 32⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561995026 38654705664 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 193261 (mod 2097152): B = 3562197778 (mod 38654705664), clock 32, endpoint 35702471 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨3562197778, 38654705664⟩, 32, [], 32⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562197778 38654705664 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 193300 (mod 2097152): B = 3562916626 (mod 38654705664), clock 32, endpoint 3967742 + 43046721 z. -/
def route878 : Chain :=
  ⟨⟨3562916626, 38654705664⟩, 32, [], 32⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562916626 38654705664 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 193625 (mod 2097152): B = 3568907026 (mod 38654705664), clock 32, endpoint 11923238 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨3568907026, 38654705664⟩, 32, [], 32⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3568907026 38654705664 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 193649 (mod 2097152): B = 3569349394 (mod 38654705664), clock 32, endpoint 321967316 + 3486784401 z. -/
def route880 : Chain :=
  ⟨⟨3569349394, 38654705664⟩, 32, [], 32⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3569349394 38654705664 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 193758 (mod 2097152): B = 3571358482 (mod 38654705664), clock 32, endpoint 11931428 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨3571358482, 38654705664⟩, 32, [], 32⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571358482 38654705664 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 193883 (mod 2097152): B = 3573662482 (mod 38654705664), clock 32, endpoint 107452124 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨3573662482, 38654705664⟩, 32, [], 32⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3573662482 38654705664 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 193905 (mod 2097152): B = 3574067986 (mod 38654705664), clock 32, endpoint 967178846 + 10460353203 z. -/
def route883 : Chain :=
  ⟨⟨3574067986, 38654705664⟩, 32, [], 32⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3574067986 38654705664 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 194081 (mod 2097152): B = 3577312018 (mod 38654705664), clock 32, endpoint 11951318 + 129140163 z. -/
def route884 : Chain :=
  ⟨⟨3577312018, 38654705664⟩, 32, [], 32⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3577312018 38654705664 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 194128 (mod 2097152): B = 3578178322 (mod 38654705664), clock 32, endpoint 322763717 + 3486784401 z. -/
def route885 : Chain :=
  ⟨⟨3578178322, 38654705664⟩, 32, [], 32⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3578178322 38654705664 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 194129 (mod 2097152): B = 3578196754 (mod 38654705664), clock 32, endpoint 968296133 + 10460353203 z. -/
def route886 : Chain :=
  ⟨⟨3578196754, 38654705664⟩, 32, [], 32⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3578196754 38654705664 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 194537 (mod 2097152): B = 3585717010 (mod 38654705664), clock 32, endpoint 323443730 + 3486784401 z. -/
def route887 : Chain :=
  ⟨⟨3585717010, 38654705664⟩, 32, [], 32⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585717010 38654705664 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 194900 (mod 2097152): B = 3592407826 (mod 38654705664), clock 32, endpoint 12001751 + 129140163 z. -/
def route888 : Chain :=
  ⟨⟨3592407826, 38654705664⟩, 32, [], 32⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3592407826 38654705664 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 194965 (mod 2097152): B = 3593605906 (mod 38654705664), clock 32, endpoint 108051779 + 1162261467 z. -/
def route889 : Chain :=
  ⟨⟨3593605906, 38654705664⟩, 32, [], 32⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593605906 38654705664 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 195048 (mod 2097152): B = 3595135762 (mod 38654705664), clock 32, endpoint 108097778 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨3595135762, 38654705664⟩, 32, [], 32⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3595135762 38654705664 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 195080 (mod 2097152): B = 3595725586 (mod 38654705664), clock 32, endpoint 324346538 + 3486784401 z. -/
def route891 : Chain :=
  ⟨⟨3595725586, 38654705664⟩, 32, [], 32⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3595725586 38654705664 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 195117 (mod 2097152): B = 3596407570 (mod 38654705664), clock 32, endpoint 108136019 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨3596407570, 38654705664⟩, 32, [], 32⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596407570 38654705664 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 195190 (mod 2097152): B = 3597753106 (mod 38654705664), clock 32, endpoint 12019610 + 129140163 z. -/
def route893 : Chain :=
  ⟨⟨3597753106, 38654705664⟩, 32, [], 32⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3597753106 38654705664 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 195816 (mod 2097152): B = 3609291538 (mod 38654705664), clock 32, endpoint 325570232 + 3486784401 z. -/
def route894 : Chain :=
  ⟨⟨3609291538, 38654705664⟩, 32, [], 32⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3609291538 38654705664 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 195974 (mod 2097152): B = 3612203794 (mod 38654705664), clock 32, endpoint 977498786 + 10460353203 z. -/
def route895 : Chain :=
  ⟨⟨3612203794, 38654705664⟩, 32, [], 32⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612203794 38654705664 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 196145 (mod 2097152): B = 3615355666 (mod 38654705664), clock 32, endpoint 978351716 + 10460353203 z. -/
def route896 : Chain :=
  ⟨⟨3615355666, 38654705664⟩, 32, [], 32⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3615355666 38654705664 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 196297 (mod 2097152): B = 3618157330 (mod 38654705664), clock 32, endpoint 108789986 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨3618157330, 38654705664⟩, 32, [], 32⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3618157330 38654705664 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 196355 (mod 2097152): B = 3619226386 (mod 38654705664), clock 32, endpoint 326466389 + 3486784401 z. -/
def route898 : Chain :=
  ⟨⟨3619226386, 38654705664⟩, 32, [], 32⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3619226386 38654705664 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 196408 (mod 2097152): B = 3620203282 (mod 38654705664), clock 32, endpoint 36283835 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨3620203282, 38654705664⟩, 32, [], 32⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3620203282 38654705664 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 196456 (mod 2097152): B = 3621088018 (mod 38654705664), clock 32, endpoint 108878105 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨3621088018, 38654705664⟩, 32, [], 32⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621088018 38654705664 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 196771 (mod 2097152): B = 3626894098 (mod 38654705664), clock 32, endpoint 36350894 + 387420489 z. -/
def route901 : Chain :=
  ⟨⟨3626894098, 38654705664⟩, 32, [], 32⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3626894098 38654705664 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 196805 (mod 2097152): B = 3627520786 (mod 38654705664), clock 32, endpoint 109071524 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨3627520786, 38654705664⟩, 32, [], 32⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3627520786 38654705664 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 196885 (mod 2097152): B = 3628995346 (mod 38654705664), clock 32, endpoint 36371954 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨3628995346, 38654705664⟩, 32, [], 32⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628995346 38654705664 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 197007 (mod 2097152): B = 3631244050 (mod 38654705664), clock 32, endpoint 12131498 + 129140163 z. -/
def route904 : Chain :=
  ⟨⟨3631244050, 38654705664⟩, 32, [], 32⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3631244050 38654705664 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 197982 (mod 2097152): B = 3649215250 (mod 38654705664), clock 32, endpoint 12191537 + 129140163 z. -/
def route905 : Chain :=
  ⟨⟨3649215250, 38654705664⟩, 32, [], 32⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3649215250 38654705664 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 198270 (mod 2097152): B = 3654523666 (mod 38654705664), clock 32, endpoint 36627815 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨3654523666, 38654705664⟩, 32, [], 32⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3654523666 38654705664 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 198324 (mod 2097152): B = 3655518994 (mod 38654705664), clock 32, endpoint 12212597 + 129140163 z. -/
def route907 : Chain :=
  ⟨⟨3655518994, 38654705664⟩, 32, [], 32⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3655518994 38654705664 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 198540 (mod 2097152): B = 3659500306 (mod 38654705664), clock 32, endpoint 36677693 + 387420489 z. -/
def route908 : Chain :=
  ⟨⟨3659500306, 38654705664⟩, 32, [], 32⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659500306 38654705664 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 198590 (mod 2097152): B = 3660421906 (mod 38654705664), clock 32, endpoint 12228977 + 129140163 z. -/
def route909 : Chain :=
  ⟨⟨3660421906, 38654705664⟩, 32, [], 32⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3660421906 38654705664 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 199207 (mod 2097152): B = 3671794450 (mod 38654705664), clock 32, endpoint 36800912 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨3671794450, 38654705664⟩, 32, [], 32⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3671794450 38654705664 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 199302 (mod 2097152): B = 3673545490 (mod 38654705664), clock 32, endpoint 36818462 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨3673545490, 38654705664⟩, 32, [], 32⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3673545490 38654705664 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 199945 (mod 2097152): B = 3685397266 (mod 38654705664), clock 32, endpoint 997305671 + 10460353203 z. -/
def route912 : Chain :=
  ⟨⟨3685397266, 38654705664⟩, 32, [], 32⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3685397266 38654705664 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 200126 (mod 2097152): B = 3688733458 (mod 38654705664), clock 32, endpoint 36970688 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨3688733458, 38654705664⟩, 32, [], 32⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3688733458 38654705664 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 200160 (mod 2097152): B = 3689360146 (mod 38654705664), clock 32, endpoint 110930897 + 1162261467 z. -/
def route914 : Chain :=
  ⟨⟨3689360146, 38654705664⟩, 32, [], 32⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3689360146 38654705664 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 200480 (mod 2097152): B = 3695258386 (mod 38654705664), clock 32, endpoint 37036082 + 387420489 z. -/
def route915 : Chain :=
  ⟨⟨3695258386, 38654705664⟩, 32, [], 32⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3695258386 38654705664 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 200501 (mod 2097152): B = 3695645458 (mod 38654705664), clock 32, endpoint 37039961 + 387420489 z. -/
def route916 : Chain :=
  ⟨⟨3695645458, 38654705664⟩, 32, [], 32⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3695645458 38654705664 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 200528 (mod 2097152): B = 3696143122 (mod 38654705664), clock 32, endpoint 111134846 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨3696143122, 38654705664⟩, 32, [], 32⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696143122 38654705664 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 200643 (mod 2097152): B = 3698262802 (mod 38654705664), clock 32, endpoint 333595739 + 3486784401 z. -/
def route918 : Chain :=
  ⟨⟨3698262802, 38654705664⟩, 32, [], 32⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3698262802 38654705664 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 200824 (mod 2097152): B = 3701598994 (mod 38654705664), clock 32, endpoint 37099631 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨3701598994, 38654705664⟩, 32, [], 32⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3701598994 38654705664 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 200993 (mod 2097152): B = 3704714002 (mod 38654705664), clock 32, endpoint 37130852 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨3704714002, 38654705664⟩, 32, [], 32⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704714002 38654705664 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 200995 (mod 2097152): B = 3704750866 (mod 38654705664), clock 32, endpoint 37131221 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨3704750866, 38654705664⟩, 32, [], 32⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704750866 38654705664 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 201508 (mod 2097152): B = 3714206482 (mod 38654705664), clock 32, endpoint 37225991 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨3714206482, 38654705664⟩, 32, [], 32⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714206482 38654705664 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 201606 (mod 2097152): B = 3716012818 (mod 38654705664), clock 32, endpoint 111732284 + 1162261467 z. -/
def route923 : Chain :=
  ⟨⟨3716012818, 38654705664⟩, 32, [], 32⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716012818 38654705664 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 201641 (mod 2097152): B = 3716657938 (mod 38654705664), clock 32, endpoint 335255042 + 3486784401 z. -/
def route924 : Chain :=
  ⟨⟨3716657938, 38654705664⟩, 32, [], 32⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716657938 38654705664 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 202025 (mod 2097152): B = 3723735826 (mod 38654705664), clock 32, endpoint 335893493 + 3486784401 z. -/
def route925 : Chain :=
  ⟨⟨3723735826, 38654705664⟩, 32, [], 32⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723735826 38654705664 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 202044 (mod 2097152): B = 3724086034 (mod 38654705664), clock 32, endpoint 335925083 + 3486784401 z. -/
def route926 : Chain :=
  ⟨⟨3724086034, 38654705664⟩, 32, [], 32⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3724086034 38654705664 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 202228 (mod 2097152): B = 3727477522 (mod 38654705664), clock 32, endpoint 37359002 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨3727477522, 38654705664⟩, 32, [], 32⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3727477522 38654705664 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 202691 (mod 2097152): B = 3736011538 (mod 38654705664), clock 32, endpoint 112333601 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨3736011538, 38654705664⟩, 32, [], 32⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3736011538 38654705664 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 202805 (mod 2097152): B = 3738112786 (mod 38654705664), clock 32, endpoint 112396781 + 1162261467 z. -/
def route929 : Chain :=
  ⟨⟨3738112786, 38654705664⟩, 32, [], 32⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3738112786 38654705664 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 202881 (mod 2097152): B = 3739513618 (mod 38654705664), clock 32, endpoint 112438901 + 1162261467 z. -/
def route930 : Chain :=
  ⟨⟨3739513618, 38654705664⟩, 32, [], 32⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3739513618 38654705664 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 202976 (mod 2097152): B = 3741264658 (mod 38654705664), clock 32, endpoint 112491551 + 1162261467 z. -/
def route931 : Chain :=
  ⟨⟨3741264658, 38654705664⟩, 32, [], 32⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3741264658 38654705664 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 203023 (mod 2097152): B = 3742130962 (mod 38654705664), clock 32, endpoint 12501956 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨3742130962, 38654705664⟩, 32, [], 32⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3742130962 38654705664 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 203128 (mod 2097152): B = 3744066322 (mod 38654705664), clock 32, endpoint 112575791 + 1162261467 z. -/
def route933 : Chain :=
  ⟨⟨3744066322, 38654705664⟩, 32, [], 32⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744066322 38654705664 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 203792 (mod 2097152): B = 3756305170 (mod 38654705664), clock 32, endpoint 338831363 + 3486784401 z. -/
def route934 : Chain :=
  ⟨⟨3756305170, 38654705664⟩, 32, [], 32⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3756305170 38654705664 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 204353 (mod 2097152): B = 3766645522 (mod 38654705664), clock 32, endpoint 113254697 + 1162261467 z. -/
def route935 : Chain :=
  ⟨⟨3766645522, 38654705664⟩, 32, [], 32⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3766645522 38654705664 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 204385 (mod 2097152): B = 3767235346 (mod 38654705664), clock 32, endpoint 339817295 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨3767235346, 38654705664⟩, 32, [], 32⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767235346 38654705664 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 204387 (mod 2097152): B = 3767272210 (mod 38654705664), clock 32, endpoint 113273540 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨3767272210, 38654705664⟩, 32, [], 32⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767272210 38654705664 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 204539 (mod 2097152): B = 3770073874 (mod 38654705664), clock 32, endpoint 113357780 + 1162261467 z. -/
def route938 : Chain :=
  ⟨⟨3770073874, 38654705664⟩, 32, [], 32⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3770073874 38654705664 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 204897 (mod 2097152): B = 3776672530 (mod 38654705664), clock 32, endpoint 113556188 + 1162261467 z. -/
def route939 : Chain :=
  ⟨⟨3776672530, 38654705664⟩, 32, [], 32⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3776672530 38654705664 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 205144 (mod 2097152): B = 3781225234 (mod 38654705664), clock 32, endpoint 113693078 + 1162261467 z. -/
def route940 : Chain :=
  ⟨⟨3781225234, 38654705664⟩, 32, [], 32⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3781225234 38654705664 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 205174 (mod 2097152): B = 3781778194 (mod 38654705664), clock 32, endpoint 4211471 + 43046721 z. -/
def route941 : Chain :=
  ⟨⟨3781778194, 38654705664⟩, 32, [], 32⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3781778194 38654705664 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 205613 (mod 2097152): B = 3789869842 (mod 38654705664), clock 32, endpoint 12661445 + 129140163 z. -/
def route942 : Chain :=
  ⟨⟨3789869842, 38654705664⟩, 32, [], 32⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3789869842 38654705664 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 205692 (mod 2097152): B = 3791325970 (mod 38654705664), clock 32, endpoint 1025971049 + 10460353203 z. -/
def route943 : Chain :=
  ⟨⟨3791325970, 38654705664⟩, 32, [], 32⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3791325970 38654705664 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 205784 (mod 2097152): B = 3793021714 (mod 38654705664), clock 32, endpoint 12671975 + 129140163 z. -/
def route944 : Chain :=
  ⟨⟨3793021714, 38654705664⟩, 32, [], 32⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3793021714 38654705664 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 206012 (mod 2097152): B = 3797224210 (mod 38654705664), clock 32, endpoint 12686015 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨3797224210, 38654705664⟩, 32, [], 32⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3797224210 38654705664 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 206316 (mod 2097152): B = 3802827538 (mod 38654705664), clock 32, endpoint 12704735 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨3802827538, 38654705664⟩, 32, [], 32⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3802827538 38654705664 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 207048 (mod 2097152): B = 3816319762 (mod 38654705664), clock 32, endpoint 114748292 + 1162261467 z. -/
def route947 : Chain :=
  ⟨⟨3816319762, 38654705664⟩, 32, [], 32⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3816319762 38654705664 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 207200 (mod 2097152): B = 3819121426 (mod 38654705664), clock 32, endpoint 114832532 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨3819121426, 38654705664⟩, 32, [], 32⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3819121426 38654705664 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 207313 (mod 2097152): B = 3821204242 (mod 38654705664), clock 32, endpoint 38298386 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨3821204242, 38654705664⟩, 32, [], 32⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821204242 38654705664 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 207484 (mod 2097152): B = 3824356114 (mod 38654705664), clock 32, endpoint 38329976 + 387420489 z. -/
def route950 : Chain :=
  ⟨⟨3824356114, 38654705664⟩, 32, [], 32⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3824356114 38654705664 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 207662 (mod 2097152): B = 3827637010 (mod 38654705664), clock 32, endpoint 38362859 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨3827637010, 38654705664⟩, 32, [], 32⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3827637010 38654705664 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 208211 (mod 2097152): B = 3837756178 (mod 38654705664), clock 32, endpoint 346178510 + 3486784401 z. -/
def route952 : Chain :=
  ⟨⟨3837756178, 38654705664⟩, 32, [], 32⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3837756178 38654705664 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 208425 (mod 2097152): B = 3841700626 (mod 38654705664), clock 32, endpoint 115511438 + 1162261467 z. -/
def route953 : Chain :=
  ⟨⟨3841700626, 38654705664⟩, 32, [], 32⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3841700626 38654705664 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 208444 (mod 2097152): B = 3842050834 (mod 38654705664), clock 32, endpoint 115521968 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨3842050834, 38654705664⟩, 32, [], 32⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3842050834 38654705664 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 208455 (mod 2097152): B = 3842253586 (mod 38654705664), clock 32, endpoint 38509355 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨3842253586, 38654705664⟩, 32, [], 32⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3842253586 38654705664 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 208569 (mod 2097152): B = 3844354834 (mod 38654705664), clock 32, endpoint 38530415 + 387420489 z. -/
def route956 : Chain :=
  ⟨⟨3844354834, 38654705664⟩, 32, [], 32⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3844354834 38654705664 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 208580 (mod 2097152): B = 3844557586 (mod 38654705664), clock 32, endpoint 38532449 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨3844557586, 38654705664⟩, 32, [], 32⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3844557586 38654705664 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 208641 (mod 2097152): B = 3845681938 (mod 38654705664), clock 32, endpoint 115631147 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨3845681938, 38654705664⟩, 32, [], 32⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3845681938 38654705664 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 208854 (mod 2097152): B = 3849607954 (mod 38654705664), clock 32, endpoint 38583065 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨3849607954, 38654705664⟩, 32, [], 32⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3849607954 38654705664 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 208968 (mod 2097152): B = 3851709202 (mod 38654705664), clock 32, endpoint 38604125 + 387420489 z. -/
def route960 : Chain :=
  ⟨⟨3851709202, 38654705664⟩, 32, [], 32⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3851709202 38654705664 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 209006 (mod 2097152): B = 3852409618 (mod 38654705664), clock 32, endpoint 38611145 + 387420489 z. -/
def route961 : Chain :=
  ⟨⟨3852409618, 38654705664⟩, 32, [], 32⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3852409618 38654705664 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 209009 (mod 2097152): B = 3852464914 (mod 38654705664), clock 32, endpoint 3127547585 + 31381059609 z. -/
def route962 : Chain :=
  ⟨⟨3852464914, 38654705664⟩, 32, [], 32⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3852464914 38654705664 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 209268 (mod 2097152): B = 3857238802 (mod 38654705664), clock 32, endpoint 115978637 + 1162261467 z. -/
def route963 : Chain :=
  ⟨⟨3857238802, 38654705664⟩, 32, [], 32⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3857238802 38654705664 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 209343 (mod 2097152): B = 3858621202 (mod 38654705664), clock 32, endpoint 12891134 + 129140163 z. -/
def route964 : Chain :=
  ⟨⟨3858621202, 38654705664⟩, 32, [], 32⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3858621202 38654705664 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 209571 (mod 2097152): B = 3862823698 (mod 38654705664), clock 32, endpoint 12905174 + 129140163 z. -/
def route965 : Chain :=
  ⟨⟨3862823698, 38654705664⟩, 32, [], 32⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862823698 38654705664 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 209590 (mod 2097152): B = 3863173906 (mod 38654705664), clock 32, endpoint 12906344 + 129140163 z. -/
def route966 : Chain :=
  ⟨⟨3863173906, 38654705664⟩, 32, [], 32⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3863173906 38654705664 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 209645 (mod 2097152): B = 3864187666 (mod 38654705664), clock 32, endpoint 4303244 + 43046721 z. -/
def route967 : Chain :=
  ⟨⟨3864187666, 38654705664⟩, 32, [], 32⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3864187666 38654705664 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 209719 (mod 2097152): B = 3865551634 (mod 38654705664), clock 32, endpoint 116228585 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨3865551634, 38654705664⟩, 32, [], 32⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3865551634 38654705664 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 209761 (mod 2097152): B = 3866325778 (mod 38654705664), clock 32, endpoint 12916874 + 129140163 z. -/
def route969 : Chain :=
  ⟨⟨3866325778, 38654705664⟩, 32, [], 32⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3866325778 38654705664 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 209960 (mod 2097152): B = 3869993746 (mod 38654705664), clock 32, endpoint 349086449 + 3486784401 z. -/
def route970 : Chain :=
  ⟨⟨3869993746, 38654705664⟩, 32, [], 32⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869993746 38654705664 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 210414 (mod 2097152): B = 3878361874 (mod 38654705664), clock 32, endpoint 38871254 + 387420489 z. -/
def route971 : Chain :=
  ⟨⟨3878361874, 38654705664⟩, 32, [], 32⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3878361874 38654705664 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 210759 (mod 2097152): B = 3884720914 (mod 38654705664), clock 32, endpoint 116804963 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨3884720914, 38654705664⟩, 32, [], 32⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3884720914 38654705664 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 210873 (mod 2097152): B = 3886822162 (mod 38654705664), clock 32, endpoint 116868143 + 1162261467 z. -/
def route973 : Chain :=
  ⟨⟨3886822162, 38654705664⟩, 32, [], 32⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3886822162 38654705664 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 210937 (mod 2097152): B = 3888001810 (mod 38654705664), clock 32, endpoint 116903612 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨3888001810, 38654705664⟩, 32, [], 32⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3888001810 38654705664 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 211257 (mod 2097152): B = 3893900050 (mod 38654705664), clock 32, endpoint 351242876 + 3486784401 z. -/
def route975 : Chain :=
  ⟨⟨3893900050, 38654705664⟩, 32, [], 32⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3893900050 38654705664 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 211385 (mod 2097152): B = 3896259346 (mod 38654705664), clock 32, endpoint 39050633 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨3896259346, 38654705664⟩, 32, [], 32⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3896259346 38654705664 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 212301 (mod 2097152): B = 3913143058 (mod 38654705664), clock 32, endpoint 352978661 + 3486784401 z. -/
def route977 : Chain :=
  ⟨⟨3913143058, 38654705664⟩, 32, [], 32⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3913143058 38654705664 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 212335 (mod 2097152): B = 3913769746 (mod 38654705664), clock 32, endpoint 39226133 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨3913769746, 38654705664⟩, 32, [], 32⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3913769746 38654705664 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 212497 (mod 2097152): B = 3916755730 (mod 38654705664), clock 32, endpoint 117768179 + 1162261467 z. -/
def route979 : Chain :=
  ⟨⟨3916755730, 38654705664⟩, 32, [], 32⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3916755730 38654705664 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 212525 (mod 2097152): B = 3917271826 (mod 38654705664), clock 32, endpoint 39261233 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨3917271826, 38654705664⟩, 32, [], 32⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3917271826 38654705664 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 212813 (mod 2097152): B = 3922580242 (mod 38654705664), clock 32, endpoint 117943310 + 1162261467 z. -/
def route981 : Chain :=
  ⟨⟨3922580242, 38654705664⟩, 32, [], 32⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3922580242 38654705664 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 212945 (mod 2097152): B = 3925013266 (mod 38654705664), clock 32, endpoint 39338822 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨3925013266, 38654705664⟩, 32, [], 32⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925013266 38654705664 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 212984 (mod 2097152): B = 3925732114 (mod 38654705664), clock 32, endpoint 118038080 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨3925732114, 38654705664⟩, 32, [], 32⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925732114 38654705664 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 213124 (mod 2097152): B = 3928312594 (mod 38654705664), clock 32, endpoint 13123964 + 129140163 z. -/
def route984 : Chain :=
  ⟨⟨3928312594, 38654705664⟩, 32, [], 32⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3928312594 38654705664 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 213380 (mod 2097152): B = 3933031186 (mod 38654705664), clock 32, endpoint 39419183 + 387420489 z. -/
def route985 : Chain :=
  ⟨⟨3933031186, 38654705664⟩, 32, [], 32⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3933031186 38654705664 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 214158 (mod 2097152): B = 3947371282 (mod 38654705664), clock 32, endpoint 356066162 + 3486784401 z. -/
def route986 : Chain :=
  ⟨⟨3947371282, 38654705664⟩, 32, [], 32⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3947371282 38654705664 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 214851 (mod 2097152): B = 3960144658 (mod 38654705664), clock 32, endpoint 357218363 + 3486784401 z. -/
def route987 : Chain :=
  ⟨⟨3960144658, 38654705664⟩, 32, [], 32⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960144658 38654705664 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 214888 (mod 2097152): B = 3960826642 (mod 38654705664), clock 32, endpoint 119093294 + 1162261467 z. -/
def route988 : Chain :=
  ⟨⟨3960826642, 38654705664⟩, 32, [], 32⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960826642 38654705664 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 214916 (mod 2097152): B = 3961342738 (mod 38654705664), clock 32, endpoint 13234313 + 129140163 z. -/
def route989 : Chain :=
  ⟨⟨3961342738, 38654705664⟩, 32, [], 32⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3961342738 38654705664 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 215248 (mod 2097152): B = 3967462162 (mod 38654705664), clock 32, endpoint 39764270 + 387420489 z. -/
def route990 : Chain :=
  ⟨⟨3967462162, 38654705664⟩, 32, [], 32⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3967462162 38654705664 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 215625 (mod 2097152): B = 3974411026 (mod 38654705664), clock 32, endpoint 358505237 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨3974411026, 38654705664⟩, 32, [], 32⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3974411026 38654705664 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 215720 (mod 2097152): B = 3976162066 (mod 38654705664), clock 32, endpoint 358663187 + 3486784401 z. -/
def route992 : Chain :=
  ⟨⟨3976162066, 38654705664⟩, 32, [], 32⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3976162066 38654705664 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 216483 (mod 2097152): B = 3990225682 (mod 38654705664), clock 32, endpoint 39992420 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨3990225682, 38654705664⟩, 32, [], 32⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990225682 38654705664 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 216510 (mod 2097152): B = 3990723346 (mod 38654705664), clock 32, endpoint 4444157 + 43046721 z. -/
def route994 : Chain :=
  ⟨⟨3990723346, 38654705664⟩, 32, [], 32⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3990723346 38654705664 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 217310 (mod 2097152): B = 4005468946 (mod 38654705664), clock 32, endpoint 13381733 + 129140163 z. -/
def route995 : Chain :=
  ⟨⟨4005468946, 38654705664⟩, 32, [], 32⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4005468946 38654705664 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 217392 (mod 2097152): B = 4006980370 (mod 38654705664), clock 32, endpoint 13386782 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨4006980370, 38654705664⟩, 32, [], 32⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4006980370 38654705664 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 217459 (mod 2097152): B = 4008215314 (mod 38654705664), clock 32, endpoint 361554497 + 3486784401 z. -/
def route997 : Chain :=
  ⟨⟨4008215314, 38654705664⟩, 32, [], 32⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4008215314 38654705664 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 217506 (mod 2097152): B = 4009081618 (mod 38654705664), clock 32, endpoint 13393802 + 129140163 z. -/
def route998 : Chain :=
  ⟨⟨4009081618, 38654705664⟩, 32, [], 32⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4009081618 38654705664 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 217635 (mod 2097152): B = 4011459346 (mod 38654705664), clock 32, endpoint 120615707 + 1162261467 z. -/
def route999 : Chain :=
  ⟨⟨4011459346, 38654705664⟩, 32, [], 32⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4011459346 38654705664 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 217845 (mod 2097152): B = 4015330066 (mod 38654705664), clock 32, endpoint 362196272 + 3486784401 z. -/
def route1000 : Chain :=
  ⟨⟨4015330066, 38654705664⟩, 32, [], 32⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015330066 38654705664 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 217873 (mod 2097152): B = 4015846162 (mod 38654705664), clock 32, endpoint 120747611 + 1162261467 z. -/
def route1001 : Chain :=
  ⟨⟨4015846162, 38654705664⟩, 32, [], 32⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4015846162 38654705664 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 217889 (mod 2097152): B = 4016141074 (mod 38654705664), clock 32, endpoint 40252160 + 387420489 z. -/
def route1002 : Chain :=
  ⟨⟨4016141074, 38654705664⟩, 32, [], 32⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016141074 38654705664 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 217905 (mod 2097152): B = 4016435986 (mod 38654705664), clock 32, endpoint 13418372 + 129140163 z. -/
def route1003 : Chain :=
  ⟨⟨4016435986, 38654705664⟩, 32, [], 32⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016435986 38654705664 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 217933 (mod 2097152): B = 4016952082 (mod 38654705664), clock 32, endpoint 362342585 + 3486784401 z. -/
def route1004 : Chain :=
  ⟨⟨4016952082, 38654705664⟩, 32, [], 32⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4016952082 38654705664 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 218484 (mod 2097152): B = 4027108114 (mod 38654705664), clock 32, endpoint 363258695 + 3486784401 z. -/
def route1005 : Chain :=
  ⟨⟨4027108114, 38654705664⟩, 32, [], 32⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027108114 38654705664 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 218675 (mod 2097152): B = 4030628626 (mod 38654705664), clock 32, endpoint 121192085 + 1162261467 z. -/
def route1006 : Chain :=
  ⟨⟨4030628626, 38654705664⟩, 32, [], 32⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4030628626 38654705664 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 219209 (mod 2097152): B = 4040471314 (mod 38654705664), clock 32, endpoint 9840530612 + 94143178827 z. -/
def route1007 : Chain :=
  ⟨⟨4040471314, 38654705664⟩, 32, [], 32⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4040471314 38654705664 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 220281 (mod 2097152): B = 4060230418 (mod 38654705664), clock 32, endpoint 3296217908 + 31381059609 z. -/
def route1008 : Chain :=
  ⟨⟨4060230418, 38654705664⟩, 32, [], 32⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4060230418 38654705664 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 221294 (mod 2097152): B = 4078902034 (mod 38654705664), clock 32, endpoint 122643560 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨4078902034, 38654705664⟩, 32, [], 32⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4078902034 38654705664 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 221407 (mod 2097152): B = 4080984850 (mod 38654705664), clock 32, endpoint 13634021 + 129140163 z. -/
def route1010 : Chain :=
  ⟨⟨4080984850, 38654705664⟩, 32, [], 32⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4080984850 38654705664 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 221517 (mod 2097152): B = 4083012370 (mod 38654705664), clock 32, endpoint 122767148 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨4083012370, 38654705664⟩, 32, [], 32⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083012370 38654705664 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 221616 (mod 2097152): B = 4084837138 (mod 38654705664), clock 32, endpoint 13646891 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨4084837138, 38654705664⟩, 32, [], 32⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4084837138 38654705664 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 221913 (mod 2097152): B = 4090311442 (mod 38654705664), clock 32, endpoint 368959844 + 3486784401 z. -/
def route1013 : Chain :=
  ⟨⟨4090311442, 38654705664⟩, 32, [], 32⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4090311442 38654705664 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 222300 (mod 2097152): B = 4097444626 (mod 38654705664), clock 32, endpoint 13689011 + 129140163 z. -/
def route1014 : Chain :=
  ⟨⟨4097444626, 38654705664⟩, 32, [], 32⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4097444626 38654705664 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 222303 (mod 2097152): B = 4097499922 (mod 38654705664), clock 32, endpoint 41067587 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨4097499922, 38654705664⟩, 32, [], 32⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4097499922 38654705664 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 222577 (mod 2097152): B = 4102550290 (mod 38654705664), clock 32, endpoint 3330574463 + 31381059609 z. -/
def route1016 : Chain :=
  ⟨⟨4102550290, 38654705664⟩, 32, [], 32⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4102550290 38654705664 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 222756 (mod 2097152): B = 4105849618 (mod 38654705664), clock 32, endpoint 370361441 + 3486784401 z. -/
def route1017 : Chain :=
  ⟨⟨4105849618, 38654705664⟩, 32, [], 32⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4105849618 38654705664 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 222959 (mod 2097152): B = 4109591314 (mod 38654705664), clock 32, endpoint 123566318 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨4109591314, 38654705664⟩, 32, [], 32⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4109591314 38654705664 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 223938 (mod 2097152): B = 4127636242 (mod 38654705664), clock 32, endpoint 4596626 + 43046721 z. -/
def route1019 : Chain :=
  ⟨⟨4127636242, 38654705664⟩, 32, [], 32⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127636242 38654705664 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 224209 (mod 2097152): B = 4132631314 (mod 38654705664), clock 32, endpoint 41419694 + 387420489 z. -/
def route1020 : Chain :=
  ⟨⟨4132631314, 38654705664⟩, 32, [], 32⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4132631314 38654705664 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 224656 (mod 2097152): B = 4140870418 (mod 38654705664), clock 32, endpoint 13834091 + 129140163 z. -/
def route1021 : Chain :=
  ⟨⟨4140870418, 38654705664⟩, 32, [], 32⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4140870418 38654705664 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 224884 (mod 2097152): B = 4145072914 (mod 38654705664), clock 32, endpoint 13848131 + 129140163 z. -/
def route1022 : Chain :=
  ⟨⟨4145072914, 38654705664⟩, 32, [], 32⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4145072914 38654705664 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 224964 (mod 2097152): B = 4146547474 (mod 38654705664), clock 32, endpoint 4617686 + 43046721 z. -/
def route1023 : Chain :=
  ⟨⟨4146547474, 38654705664⟩, 32, [], 32⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4146547474 38654705664 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 225140 (mod 2097152): B = 4149791506 (mod 38654705664), clock 32, endpoint 41591684 + 387420489 z. -/
def route1024 : Chain :=
  ⟨⟨4149791506, 38654705664⟩, 32, [], 32⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4149791506 38654705664 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 225395 (mod 2097152): B = 4154491666 (mod 38654705664), clock 32, endpoint 1124247347 + 10460353203 z. -/
def route1025 : Chain :=
  ⟨⟨4154491666, 38654705664⟩, 32, [], 32⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4154491666 38654705664 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 225534 (mod 2097152): B = 4157053714 (mod 38654705664), clock 32, endpoint 4629386 + 43046721 z. -/
def route1026 : Chain :=
  ⟨⟨4157053714, 38654705664⟩, 32, [], 32⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4157053714 38654705664 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 225836 (mod 2097152): B = 4162620178 (mod 38654705664), clock 32, endpoint 125160779 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨4162620178, 38654705664⟩, 32, [], 32⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4162620178 38654705664 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 225843 (mod 2097152): B = 4162749202 (mod 38654705664), clock 32, endpoint 125164658 + 1162261467 z. -/
def route1028 : Chain :=
  ⟨⟨4162749202, 38654705664⟩, 32, [], 32⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4162749202 38654705664 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 225910 (mod 2097152): B = 4163984146 (mod 38654705664), clock 32, endpoint 13911311 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨4163984146, 38654705664⟩, 32, [], 32⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4163984146 38654705664 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 226040 (mod 2097152): B = 4166380306 (mod 38654705664), clock 32, endpoint 1127464535 + 10460353203 z. -/
def route1030 : Chain :=
  ⟨⟨4166380306, 38654705664⟩, 32, [], 32⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4166380306 38654705664 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 226103 (mod 2097152): B = 4167541522 (mod 38654705664), clock 32, endpoint 375926258 + 3486784401 z. -/
def route1031 : Chain :=
  ⟨⟨4167541522, 38654705664⟩, 32, [], 32⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4167541522 38654705664 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 226657 (mod 2097152): B = 4177752850 (mod 38654705664), clock 32, endpoint 13957310 + 129140163 z. -/
def route1032 : Chain :=
  ⟨⟨4177752850, 38654705664⟩, 32, [], 32⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4177752850 38654705664 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 226743 (mod 2097152): B = 4179338002 (mod 38654705664), clock 32, endpoint 125663447 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨4179338002, 38654705664⟩, 32, [], 32⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4179338002 38654705664 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 226914 (mod 2097152): B = 4182489874 (mod 38654705664), clock 32, endpoint 125758217 + 1162261467 z. -/
def route1034 : Chain :=
  ⟨⟨4182489874, 38654705664⟩, 32, [], 32⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182489874 38654705664 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 227009 (mod 2097152): B = 4184240914 (mod 38654705664), clock 32, endpoint 125810867 + 1162261467 z. -/
def route1035 : Chain :=
  ⟨⟨4184240914, 38654705664⟩, 32, [], 32⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184240914 38654705664 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 227294 (mod 2097152): B = 4189494034 (mod 38654705664), clock 32, endpoint 125968817 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨4189494034, 38654705664⟩, 32, [], 32⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189494034 38654705664 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 227448 (mod 2097152): B = 4192332562 (mod 38654705664), clock 32, endpoint 1134487478 + 10460353203 z. -/
def route1037 : Chain :=
  ⟨⟨4192332562, 38654705664⟩, 32, [], 32⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4192332562 38654705664 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 228329 (mod 2097152): B = 4208571154 (mod 38654705664), clock 32, endpoint 126542423 + 1162261467 z. -/
def route1038 : Chain :=
  ⟨⟨4208571154, 38654705664⟩, 32, [], 32⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208571154 38654705664 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 228348 (mod 2097152): B = 4208921362 (mod 38654705664), clock 32, endpoint 126552953 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨4208921362, 38654705664⟩, 32, [], 32⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208921362 38654705664 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 228435 (mod 2097152): B = 4210524946 (mod 38654705664), clock 32, endpoint 42200390 + 387420489 z. -/
def route1040 : Chain :=
  ⟨⟨4210524946, 38654705664⟩, 32, [], 32⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4210524946 38654705664 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 228977 (mod 2097152): B = 4220515090 (mod 38654705664), clock 32, endpoint 1142113952 + 10460353203 z. -/
def route1041 : Chain :=
  ⟨⟨4220515090, 38654705664⟩, 32, [], 32⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4220515090 38654705664 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 229099 (mod 2097152): B = 4222763794 (mod 38654705664), clock 32, endpoint 126969164 + 1162261467 z. -/
def route1042 : Chain :=
  ⟨⟨4222763794, 38654705664⟩, 32, [], 32⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222763794 38654705664 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 229247 (mod 2097152): B = 4225491730 (mod 38654705664), clock 32, endpoint 14116799 + 129140163 z. -/
def route1043 : Chain :=
  ⟨⟨4225491730, 38654705664⟩, 32, [], 32⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4225491730 38654705664 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 229312 (mod 2097152): B = 4226689810 (mod 38654705664), clock 32, endpoint 127087211 + 1162261467 z. -/
def route1044 : Chain :=
  ⟨⟨4226689810, 38654705664⟩, 32, [], 32⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226689810 38654705664 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 229385 (mod 2097152): B = 4228035346 (mod 38654705664), clock 32, endpoint 381383003 + 3486784401 z. -/
def route1045 : Chain :=
  ⟨⟨4228035346, 38654705664⟩, 32, [], 32⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4228035346 38654705664 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 229459 (mod 2097152): B = 4229399314 (mod 38654705664), clock 32, endpoint 1144518113 + 10460353203 z. -/
def route1046 : Chain :=
  ⟨⟨4229399314, 38654705664⟩, 32, [], 32⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229399314 38654705664 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 229915 (mod 2097152): B = 4237804306 (mod 38654705664), clock 32, endpoint 127421399 + 1162261467 z. -/
def route1047 : Chain :=
  ⟨⟨4237804306, 38654705664⟩, 32, [], 32⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4237804306 38654705664 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 229945 (mod 2097152): B = 4238357266 (mod 38654705664), clock 32, endpoint 1146942224 + 10460353203 z. -/
def route1048 : Chain :=
  ⟨⟨4238357266, 38654705664⟩, 32, [], 32⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238357266 38654705664 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 230276 (mod 2097152): B = 4244458258 (mod 38654705664), clock 32, endpoint 42540491 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨4244458258, 38654705664⟩, 32, [], 32⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244458258 38654705664 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 230277 (mod 2097152): B = 4244476690 (mod 38654705664), clock 32, endpoint 382866068 + 3486784401 z. -/
def route1050 : Chain :=
  ⟨⟨4244476690, 38654705664⟩, 32, [], 32⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4244476690 38654705664 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 230390 (mod 2097152): B = 4246559506 (mod 38654705664), clock 32, endpoint 42561551 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨4246559506, 38654705664⟩, 32, [], 32⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4246559506 38654705664 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 230625 (mod 2097152): B = 4250891026 (mod 38654705664), clock 32, endpoint 127814888 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨4250891026, 38654705664⟩, 32, [], 32⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4250891026 38654705664 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 230758 (mod 2097152): B = 4253342482 (mod 38654705664), clock 32, endpoint 127888598 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨4253342482, 38654705664⟩, 32, [], 32⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253342482 38654705664 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 230777 (mod 2097152): B = 4253692690 (mod 38654705664), clock 32, endpoint 127899128 + 1162261467 z. -/
def route1054 : Chain :=
  ⟨⟨4253692690, 38654705664⟩, 32, [], 32⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253692690 38654705664 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 230841 (mod 2097152): B = 4254872338 (mod 38654705664), clock 32, endpoint 127934597 + 1162261467 z. -/
def route1055 : Chain :=
  ⟨⟨4254872338, 38654705664⟩, 32, [], 32⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4254872338 38654705664 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 230900 (mod 2097152): B = 4255959826 (mod 38654705664), clock 32, endpoint 14218589 + 129140163 z. -/
def route1056 : Chain :=
  ⟨⟨4255959826, 38654705664⟩, 32, [], 32⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4255959826 38654705664 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 230968 (mod 2097152): B = 4257213202 (mod 38654705664), clock 32, endpoint 384014945 + 3486784401 z. -/
def route1057 : Chain :=
  ⟨⟨4257213202, 38654705664⟩, 32, [], 32⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4257213202 38654705664 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 230993 (mod 2097152): B = 4257674002 (mod 38654705664), clock 32, endpoint 128018837 + 1162261467 z. -/
def route1058 : Chain :=
  ⟨⟨4257674002, 38654705664⟩, 32, [], 32⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4257674002 38654705664 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 231164 (mod 2097152): B = 4260825874 (mod 38654705664), clock 32, endpoint 128113607 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨4260825874, 38654705664⟩, 32, [], 32⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4260825874 38654705664 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 231289 (mod 2097152): B = 4263129874 (mod 38654705664), clock 32, endpoint 42727628 + 387420489 z. -/
def route1060 : Chain :=
  ⟨⟨4263129874, 38654705664⟩, 32, [], 32⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4263129874 38654705664 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 231609 (mod 2097152): B = 4269028114 (mod 38654705664), clock 32, endpoint 385080689 + 3486784401 z. -/
def route1061 : Chain :=
  ⟨⟨4269028114, 38654705664⟩, 32, [], 32⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4269028114 38654705664 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 232245 (mod 2097152): B = 4280750866 (mod 38654705664), clock 32, endpoint 128712707 + 1162261467 z. -/
def route1062 : Chain :=
  ⟨⟨4280750866, 38654705664⟩, 32, [], 32⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4280750866 38654705664 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 232375 (mod 2097152): B = 4283147026 (mod 38654705664), clock 32, endpoint 128784755 + 1162261467 z. -/
def route1063 : Chain :=
  ⟨⟨4283147026, 38654705664⟩, 32, [], 32⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283147026 38654705664 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 232429 (mod 2097152): B = 4284142354 (mod 38654705664), clock 32, endpoint 42938228 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨4284142354, 38654705664⟩, 32, [], 32⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4284142354 38654705664 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 232431 (mod 2097152): B = 4284179218 (mod 38654705664), clock 32, endpoint 42938597 + 387420489 z. -/
def route1065 : Chain :=
  ⟨⟨4284179218, 38654705664⟩, 32, [], 32⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4284179218 38654705664 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 232488 (mod 2097152): B = 4285229842 (mod 38654705664), clock 32, endpoint 42949127 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨4285229842, 38654705664⟩, 32, [], 32⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4285229842 38654705664 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 232888 (mod 2097152): B = 4292602642 (mod 38654705664), clock 32, endpoint 129069065 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨4292602642, 38654705664⟩, 32, [], 32⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4292602642 38654705664 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 233142 (mod 2097152): B = 4297284370 (mod 38654705664), clock 32, endpoint 14356649 + 129140163 z. -/
def route1068 : Chain :=
  ⟨⟨4297284370, 38654705664⟩, 32, [], 32⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4297284370 38654705664 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 233638 (mod 2097152): B = 4306426642 (mod 38654705664), clock 32, endpoint 129484721 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨4306426642, 38654705664⟩, 32, [], 32⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4306426642 38654705664 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 234006 (mod 2097152): B = 4313209618 (mod 38654705664), clock 32, endpoint 43229558 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨4313209618, 38654705664⟩, 32, [], 32⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4313209618 38654705664 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 234019 (mod 2097152): B = 4313449234 (mod 38654705664), clock 32, endpoint 389087624 + 3486784401 z. -/
def route1071 : Chain :=
  ⟨⟨4313449234, 38654705664⟩, 32, [], 32⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4313449234 38654705664 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 234216 (mod 2097152): B = 4317080338 (mod 38654705664), clock 32, endpoint 389415161 + 3486784401 z. -/
def route1072 : Chain :=
  ⟨⟨4317080338, 38654705664⟩, 32, [], 32⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317080338 38654705664 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 234220 (mod 2097152): B = 4317154066 (mod 38654705664), clock 32, endpoint 389421812 + 3486784401 z. -/
def route1073 : Chain :=
  ⟨⟨4317154066, 38654705664⟩, 32, [], 32⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317154066 38654705664 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 234516 (mod 2097152): B = 4322609938 (mod 38654705664), clock 32, endpoint 14441258 + 129140163 z. -/
def route1074 : Chain :=
  ⟨⟨4322609938, 38654705664⟩, 32, [], 32⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4322609938 38654705664 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 234932 (mod 2097152): B = 4330277650 (mod 38654705664), clock 32, endpoint 4822292 + 43046721 z. -/
def route1075 : Chain :=
  ⟨⟨4330277650, 38654705664⟩, 32, [], 32⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4330277650 38654705664 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 234981 (mod 2097152): B = 4331180818 (mod 38654705664), clock 32, endpoint 43409675 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨4331180818, 38654705664⟩, 32, [], 32⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4331180818 38654705664 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 235152 (mod 2097152): B = 4334332690 (mod 38654705664), clock 32, endpoint 43441265 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨4334332690, 38654705664⟩, 32, [], 32⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4334332690 38654705664 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 235888 (mod 2097152): B = 4347898642 (mod 38654705664), clock 32, endpoint 1613972 + 14348907 z. -/
def route1078 : Chain :=
  ⟨⟨4347898642, 38654705664⟩, 32, [], 32⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4347898642 38654705664 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 236069 (mod 2097152): B = 4351234834 (mod 38654705664), clock 32, endpoint 392496011 + 3486784401 z. -/
def route1079 : Chain :=
  ⟨⟨4351234834, 38654705664⟩, 32, [], 32⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4351234834 38654705664 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 236105 (mod 2097152): B = 4351898386 (mod 38654705664), clock 32, endpoint 130851956 + 1162261467 z. -/
def route1080 : Chain :=
  ⟨⟨4351898386, 38654705664⟩, 32, [], 32⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4351898386 38654705664 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 236501 (mod 2097152): B = 4359197458 (mod 38654705664), clock 32, endpoint 43690475 + 387420489 z. -/
def route1081 : Chain :=
  ⟨⟨4359197458, 38654705664⟩, 32, [], 32⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4359197458 38654705664 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 236636 (mod 2097152): B = 4361685778 (mod 38654705664), clock 32, endpoint 43715414 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨4361685778, 38654705664⟩, 32, [], 32⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4361685778 38654705664 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 236675 (mod 2097152): B = 4362404626 (mod 38654705664), clock 32, endpoint 131167856 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨4362404626, 38654705664⟩, 32, [], 32⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4362404626 38654705664 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 236732 (mod 2097152): B = 4363455250 (mod 38654705664), clock 32, endpoint 131199446 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨4363455250, 38654705664⟩, 32, [], 32⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4363455250 38654705664 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 236808 (mod 2097152): B = 4364856082 (mod 38654705664), clock 32, endpoint 131241566 + 1162261467 z. -/
def route1085 : Chain :=
  ⟨⟨4364856082, 38654705664⟩, 32, [], 32⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4364856082 38654705664 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 236845 (mod 2097152): B = 4365538066 (mod 38654705664), clock 32, endpoint 43754024 + 387420489 z. -/
def route1086 : Chain :=
  ⟨⟨4365538066, 38654705664⟩, 32, [], 32⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365538066 38654705664 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 236898 (mod 2097152): B = 4366514962 (mod 38654705664), clock 32, endpoint 131291444 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨4366514962, 38654705664⟩, 32, [], 32⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4366514962 38654705664 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 237449 (mod 2097152): B = 4376670994 (mod 38654705664), clock 32, endpoint 394790438 + 3486784401 z. -/
def route1088 : Chain :=
  ⟨⟨4376670994, 38654705664⟩, 32, [], 32⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4376670994 38654705664 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 237596 (mod 2097152): B = 4379380498 (mod 38654705664), clock 32, endpoint 131678282 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨4379380498, 38654705664⟩, 32, [], 32⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4379380498 38654705664 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 237710 (mod 2097152): B = 4381481746 (mod 38654705664), clock 32, endpoint 131741462 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨4381481746, 38654705664⟩, 32, [], 32⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4381481746 38654705664 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 237901 (mod 2097152): B = 4385002258 (mod 38654705664), clock 32, endpoint 395541947 + 3486784401 z. -/
def route1091 : Chain :=
  ⟨⟨4385002258, 38654705664⟩, 32, [], 32⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4385002258 38654705664 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 238160 (mod 2097152): B = 4389776146 (mod 38654705664), clock 32, endpoint 395972570 + 3486784401 z. -/
def route1092 : Chain :=
  ⟨⟨4389776146, 38654705664⟩, 32, [], 32⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4389776146 38654705664 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 238313 (mod 2097152): B = 4392596242 (mod 38654705664), clock 32, endpoint 132075650 + 1162261467 z. -/
def route1093 : Chain :=
  ⟨⟨4392596242, 38654705664⟩, 32, [], 32⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4392596242 38654705664 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 238388 (mod 2097152): B = 4393978642 (mod 38654705664), clock 32, endpoint 3567164852 + 31381059609 z. -/
def route1094 : Chain :=
  ⟨⟨4393978642, 38654705664⟩, 32, [], 32⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4393978642 38654705664 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 238617 (mod 2097152): B = 4398199570 (mod 38654705664), clock 32, endpoint 132244130 + 1162261467 z. -/
def route1095 : Chain :=
  ⟨⟨4398199570, 38654705664⟩, 32, [], 32⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4398199570 38654705664 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 238713 (mod 2097152): B = 4399969042 (mod 38654705664), clock 32, endpoint 396892001 + 3486784401 z. -/
def route1096 : Chain :=
  ⟨⟨4399969042, 38654705664⟩, 32, [], 32⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4399969042 38654705664 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 238842 (mod 2097152): B = 4402346770 (mod 38654705664), clock 32, endpoint 44122943 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨4402346770, 38654705664⟩, 32, [], 32⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4402346770 38654705664 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 238940 (mod 2097152): B = 4404153106 (mod 38654705664), clock 32, endpoint 132423140 + 1162261467 z. -/
def route1098 : Chain :=
  ⟨⟨4404153106, 38654705664⟩, 32, [], 32⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404153106 38654705664 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 238959 (mod 2097152): B = 4404503314 (mod 38654705664), clock 32, endpoint 132433670 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨4404503314, 38654705664⟩, 32, [], 32⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404503314 38654705664 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 239281 (mod 2097152): B = 4410438418 (mod 38654705664), clock 32, endpoint 44204042 + 387420489 z. -/
def route1100 : Chain :=
  ⟨⟨4410438418, 38654705664⟩, 32, [], 32⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4410438418 38654705664 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 239569 (mod 2097152): B = 4415746834 (mod 38654705664), clock 32, endpoint 1194945635 + 10460353203 z. -/
def route1101 : Chain :=
  ⟨⟨4415746834, 38654705664⟩, 32, [], 32⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4415746834 38654705664 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 240117 (mod 2097152): B = 4425847570 (mod 38654705664), clock 32, endpoint 44358482 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨4425847570, 38654705664⟩, 32, [], 32⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425847570 38654705664 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 240480 (mod 2097152): B = 4432538386 (mod 38654705664), clock 32, endpoint 44425541 + 387420489 z. -/
def route1103 : Chain :=
  ⟨⟨4432538386, 38654705664⟩, 32, [], 32⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4432538386 38654705664 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 240508 (mod 2097152): B = 4433054482 (mod 38654705664), clock 32, endpoint 399876419 + 3486784401 z. -/
def route1104 : Chain :=
  ⟨⟨4433054482, 38654705664⟩, 32, [], 32⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4433054482 38654705664 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 240630 (mod 2097152): B = 4435303186 (mod 38654705664), clock 32, endpoint 44453252 + 387420489 z. -/
def route1105 : Chain :=
  ⟨⟨4435303186, 38654705664⟩, 32, [], 32⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4435303186 38654705664 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 240801 (mod 2097152): B = 4438455058 (mod 38654705664), clock 32, endpoint 44484842 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨4438455058, 38654705664⟩, 32, [], 32⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438455058 38654705664 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 240803 (mod 2097152): B = 4438491922 (mod 38654705664), clock 32, endpoint 44485211 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨4438491922, 38654705664⟩, 32, [], 32⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4438491922 38654705664 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 240917 (mod 2097152): B = 4440593170 (mod 38654705664), clock 32, endpoint 44506271 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨4440593170, 38654705664⟩, 32, [], 32⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4440593170 38654705664 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 240993 (mod 2097152): B = 4441994002 (mod 38654705664), clock 32, endpoint 44520311 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨4441994002, 38654705664⟩, 32, [], 32⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4441994002 38654705664 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 241069 (mod 2097152): B = 4443394834 (mod 38654705664), clock 32, endpoint 44534351 + 387420489 z. -/
def route1110 : Chain :=
  ⟨⟨4443394834, 38654705664⟩, 32, [], 32⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4443394834 38654705664 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 241571 (mod 2097152): B = 4452647698 (mod 38654705664), clock 32, endpoint 14875697 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨4452647698, 38654705664⟩, 32, [], 32⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4452647698 38654705664 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 241592 (mod 2097152): B = 4453034770 (mod 38654705664), clock 32, endpoint 133892903 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨4453034770, 38654705664⟩, 32, [], 32⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4453034770 38654705664 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 241795 (mod 2097152): B = 4456776466 (mod 38654705664), clock 32, endpoint 402016223 + 3486784401 z. -/
def route1113 : Chain :=
  ⟨⟨4456776466, 38654705664⟩, 32, [], 32⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4456776466 38654705664 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 242118 (mod 2097152): B = 4462730002 (mod 38654705664), clock 32, endpoint 402553253 + 3486784401 z. -/
def route1114 : Chain :=
  ⟨⟨4462730002, 38654705664⟩, 32, [], 32⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4462730002 38654705664 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 242556 (mod 2097152): B = 4470803218 (mod 38654705664), clock 32, endpoint 134427161 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨4470803218, 38654705664⟩, 32, [], 32⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4470803218 38654705664 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 242686 (mod 2097152): B = 4473199378 (mod 38654705664), clock 32, endpoint 14944358 + 129140163 z. -/
def route1116 : Chain :=
  ⟨⟨4473199378, 38654705664⟩, 32, [], 32⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4473199378 38654705664 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 242784 (mod 2097152): B = 4475005714 (mod 38654705664), clock 32, endpoint 134553521 + 1162261467 z. -/
def route1117 : Chain :=
  ⟨⟨4475005714, 38654705664⟩, 32, [], 32⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475005714 38654705664 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 242948 (mod 2097152): B = 4478028562 (mod 38654705664), clock 32, endpoint 44881472 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨4478028562, 38654705664⟩, 32, [], 32⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4478028562 38654705664 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 243116 (mod 2097152): B = 4481125138 (mod 38654705664), clock 32, endpoint 14970836 + 129140163 z. -/
def route1119 : Chain :=
  ⟨⟨4481125138, 38654705664⟩, 32, [], 32⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4481125138 38654705664 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 244161 (mod 2097152): B = 4500386578 (mod 38654705664), clock 32, endpoint 135316667 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨4500386578, 38654705664⟩, 32, [], 32⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4500386578 38654705664 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 244303 (mod 2097152): B = 4503003922 (mod 38654705664), clock 32, endpoint 45131789 + 387420489 z. -/
def route1121 : Chain :=
  ⟨⟨4503003922, 38654705664⟩, 32, [], 32⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4503003922 38654705664 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 244360 (mod 2097152): B = 4504054546 (mod 38654705664), clock 32, endpoint 45142319 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨4504054546, 38654705664⟩, 32, [], 32⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504054546 38654705664 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 244533 (mod 2097152): B = 4507243282 (mod 38654705664), clock 32, endpoint 45174278 + 387420489 z. -/
def route1123 : Chain :=
  ⟨⟨4507243282, 38654705664⟩, 32, [], 32⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507243282 38654705664 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 244552 (mod 2097152): B = 4507593490 (mod 38654705664), clock 32, endpoint 45177788 + 387420489 z. -/
def route1124 : Chain :=
  ⟨⟨4507593490, 38654705664⟩, 32, [], 32⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4507593490 38654705664 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 244609 (mod 2097152): B = 4508644114 (mod 38654705664), clock 32, endpoint 45188318 + 387420489 z. -/
def route1125 : Chain :=
  ⟨⟨4508644114, 38654705664⟩, 32, [], 32⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4508644114 38654705664 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 244799 (mod 2097152): B = 4512146194 (mod 38654705664), clock 32, endpoint 45223418 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨4512146194, 38654705664⟩, 32, [], 32⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4512146194 38654705664 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 244856 (mod 2097152): B = 4513196818 (mod 38654705664), clock 32, endpoint 1221316580 + 10460353203 z. -/
def route1127 : Chain :=
  ⟨⟨4513196818, 38654705664⟩, 32, [], 32⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4513196818 38654705664 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 245688 (mod 2097152): B = 4528532242 (mod 38654705664), clock 32, endpoint 408488834 + 3486784401 z. -/
def route1128 : Chain :=
  ⟨⟨4528532242, 38654705664⟩, 32, [], 32⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4528532242 38654705664 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 245750 (mod 2097152): B = 4529675026 (mod 38654705664), clock 32, endpoint 136197308 + 1162261467 z. -/
def route1129 : Chain :=
  ⟨⟨4529675026, 38654705664⟩, 32, [], 32⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4529675026 38654705664 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 246179 (mod 2097152): B = 4537582354 (mod 38654705664), clock 32, endpoint 5053151 + 43046721 z. -/
def route1130 : Chain :=
  ⟨⟨4537582354, 38654705664⟩, 32, [], 32⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4537582354 38654705664 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 246238 (mod 2097152): B = 4538669842 (mod 38654705664), clock 32, endpoint 15163085 + 129140163 z. -/
def route1131 : Chain :=
  ⟨⟨4538669842, 38654705664⟩, 32, [], 32⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4538669842 38654705664 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 246276 (mod 2097152): B = 4539370258 (mod 38654705664), clock 32, endpoint 15165425 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨4539370258, 38654705664⟩, 32, [], 32⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539370258 38654705664 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 246692 (mod 2097152): B = 4547037970 (mod 38654705664), clock 32, endpoint 5063681 + 43046721 z. -/
def route1133 : Chain :=
  ⟨⟨4547037970, 38654705664⟩, 32, [], 32⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4547037970 38654705664 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 246857 (mod 2097152): B = 4550079250 (mod 38654705664), clock 32, endpoint 410432447 + 3486784401 z. -/
def route1134 : Chain :=
  ⟨⟨4550079250, 38654705664⟩, 32, [], 32⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550079250 38654705664 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 246920 (mod 2097152): B = 4551240466 (mod 38654705664), clock 32, endpoint 136845731 + 1162261467 z. -/
def route1135 : Chain :=
  ⟨⟨4551240466, 38654705664⟩, 32, [], 32⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4551240466 38654705664 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 246977 (mod 2097152): B = 4552291090 (mod 38654705664), clock 32, endpoint 136877321 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨4552291090, 38654705664⟩, 32, [], 32⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4552291090 38654705664 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 247352 (mod 2097152): B = 4559203090 (mod 38654705664), clock 32, endpoint 1233766343 + 10460353203 z. -/
def route1137 : Chain :=
  ⟨⟨4559203090, 38654705664⟩, 32, [], 32⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4559203090 38654705664 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 247688 (mod 2097152): B = 4565396242 (mod 38654705664), clock 32, endpoint 411814091 + 3486784401 z. -/
def route1138 : Chain :=
  ⟨⟨4565396242, 38654705664⟩, 32, [], 32⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4565396242 38654705664 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 248425 (mod 2097152): B = 4578980626 (mod 38654705664), clock 32, endpoint 413039447 + 3486784401 z. -/
def route1139 : Chain :=
  ⟨⟨4578980626, 38654705664⟩, 32, [], 32⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578980626 38654705664 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 248454 (mod 2097152): B = 4579515154 (mod 38654705664), clock 32, endpoint 137695889 + 1162261467 z. -/
def route1140 : Chain :=
  ⟨⟨4579515154, 38654705664⟩, 32, [], 32⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4579515154 38654705664 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 248546 (mod 2097152): B = 4581210898 (mod 38654705664), clock 32, endpoint 45915626 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨4581210898, 38654705664⟩, 32, [], 32⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4581210898 38654705664 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 248717 (mod 2097152): B = 4584362770 (mod 38654705664), clock 32, endpoint 45947216 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨4584362770, 38654705664⟩, 32, [], 32⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584362770 38654705664 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 248720 (mod 2097152): B = 4584418066 (mod 38654705664), clock 32, endpoint 137843309 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨4584418066, 38654705664⟩, 32, [], 32⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4584418066 38654705664 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 249151 (mod 2097152): B = 4592362258 (mod 38654705664), clock 32, endpoint 15342464 + 129140163 z. -/
def route1144 : Chain :=
  ⟨⟨4592362258, 38654705664⟩, 32, [], 32⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4592362258 38654705664 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 249216 (mod 2097152): B = 4593560338 (mod 38654705664), clock 32, endpoint 138118196 + 1162261467 z. -/
def route1145 : Chain :=
  ⟨⟨4593560338, 38654705664⟩, 32, [], 32⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4593560338 38654705664 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 249289 (mod 2097152): B = 4594905874 (mod 38654705664), clock 32, endpoint 414475958 + 3486784401 z. -/
def route1146 : Chain :=
  ⟨⟨4594905874, 38654705664⟩, 32, [], 32⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4594905874 38654705664 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 249299 (mod 2097152): B = 4595090194 (mod 38654705664), clock 32, endpoint 138164195 + 1162261467 z. -/
def route1147 : Chain :=
  ⟨⟨4595090194, 38654705664⟩, 32, [], 32⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595090194 38654705664 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 249740 (mod 2097152): B = 4603218706 (mod 38654705664), clock 32, endpoint 15378734 + 129140163 z. -/
def route1148 : Chain :=
  ⟨⟨4603218706, 38654705664⟩, 32, [], 32⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4603218706 38654705664 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 250681 (mod 2097152): B = 4620563218 (mod 38654705664), clock 32, endpoint 138930113 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨4620563218, 38654705664⟩, 32, [], 32⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4620563218 38654705664 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 250707 (mod 2097152): B = 4621042450 (mod 38654705664), clock 32, endpoint 138944522 + 1162261467 z. -/
def route1150 : Chain :=
  ⟨⟨4621042450, 38654705664⟩, 32, [], 32⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4621042450 38654705664 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 250745 (mod 2097152): B = 4621742866 (mod 38654705664), clock 32, endpoint 138965582 + 1162261467 z. -/
def route1151 : Chain :=
  ⟨⟨4621742866, 38654705664⟩, 32, [], 32⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4621742866 38654705664 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 251513 (mod 2097152): B = 4635898642 (mod 38654705664), clock 32, endpoint 418173644 + 3486784401 z. -/
def route1152 : Chain :=
  ⟨⟨4635898642, 38654705664⟩, 32, [], 32⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4635898642 38654705664 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 251913 (mod 2097152): B = 4643271442 (mod 38654705664), clock 32, endpoint 1256516084 + 10460353203 z. -/
def route1153 : Chain :=
  ⟨⟨4643271442, 38654705664⟩, 32, [], 32⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4643271442 38654705664 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 252257 (mod 2097152): B = 4649612050 (mod 38654705664), clock 32, endpoint 46601183 + 387420489 z. -/
def route1154 : Chain :=
  ⟨⟨4649612050, 38654705664⟩, 32, [], 32⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4649612050 38654705664 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 252430 (mod 2097152): B = 4652800786 (mod 38654705664), clock 32, endpoint 46633142 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨4652800786, 38654705664⟩, 32, [], 32⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4652800786 38654705664 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 252556 (mod 2097152): B = 4655123218 (mod 38654705664), clock 32, endpoint 5184047 + 43046721 z. -/
def route1156 : Chain :=
  ⟨⟨4655123218, 38654705664⟩, 32, [], 32⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4655123218 38654705664 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 252616 (mod 2097152): B = 4656229138 (mod 38654705664), clock 32, endpoint 140002508 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨4656229138, 38654705664⟩, 32, [], 32⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4656229138 38654705664 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 252696 (mod 2097152): B = 4657703698 (mod 38654705664), clock 32, endpoint 46682282 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨4657703698, 38654705664⟩, 32, [], 32⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657703698 38654705664 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 252753 (mod 2097152): B = 4658754322 (mod 38654705664), clock 32, endpoint 46692812 + 387420489 z. -/
def route1159 : Chain :=
  ⟨⟨4658754322, 38654705664⟩, 32, [], 32⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4658754322 38654705664 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 252889 (mod 2097152): B = 4661261074 (mod 38654705664), clock 32, endpoint 140153807 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨4661261074, 38654705664⟩, 32, [], 32⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4661261074 38654705664 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 253137 (mod 2097152): B = 4665832210 (mod 38654705664), clock 32, endpoint 3787863770 + 31381059609 z. -/
def route1161 : Chain :=
  ⟨⟨4665832210, 38654705664⟩, 32, [], 32⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665832210 38654705664 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 253188 (mod 2097152): B = 4666772242 (mod 38654705664), clock 32, endpoint 46773173 + 387420489 z. -/
def route1162 : Chain :=
  ⟨⟨4666772242, 38654705664⟩, 32, [], 32⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4666772242 38654705664 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 253495 (mod 2097152): B = 4672430866 (mod 38654705664), clock 32, endpoint 140489660 + 1162261467 z. -/
def route1163 : Chain :=
  ⟨⟨4672430866, 38654705664⟩, 32, [], 32⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4672430866 38654705664 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 253666 (mod 2097152): B = 4675582738 (mod 38654705664), clock 32, endpoint 140584430 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨4675582738, 38654705664⟩, 32, [], 32⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675582738 38654705664 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 253812 (mod 2097152): B = 4678273810 (mod 38654705664), clock 32, endpoint 15629483 + 129140163 z. -/
def route1165 : Chain :=
  ⟨⟨4678273810, 38654705664⟩, 32, [], 32⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4678273810 38654705664 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 253864 (mod 2097152): B = 4679232274 (mod 38654705664), clock 32, endpoint 1266247448 + 10460353203 z. -/
def route1166 : Chain :=
  ⟨⟨4679232274, 38654705664⟩, 32, [], 32⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4679232274 38654705664 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 254049 (mod 2097152): B = 4682642194 (mod 38654705664), clock 32, endpoint 422390072 + 3486784401 z. -/
def route1167 : Chain :=
  ⟨⟨4682642194, 38654705664⟩, 32, [], 32⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4682642194 38654705664 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 254120 (mod 2097152): B = 4683950866 (mod 38654705664), clock 32, endpoint 422508116 + 3486784401 z. -/
def route1168 : Chain :=
  ⟨⟨4683950866, 38654705664⟩, 32, [], 32⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4683950866 38654705664 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 254249 (mod 2097152): B = 4686328594 (mod 38654705664), clock 32, endpoint 422722595 + 3486784401 z. -/
def route1169 : Chain :=
  ⟨⟨4686328594, 38654705664⟩, 32, [], 32⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4686328594 38654705664 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 255000 (mod 2097152): B = 4700171026 (mod 38654705664), clock 32, endpoint 141323744 + 1162261467 z. -/
def route1170 : Chain :=
  ⟨⟨4700171026, 38654705664⟩, 32, [], 32⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4700171026 38654705664 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 255528 (mod 2097152): B = 4709903122 (mod 38654705664), clock 32, endpoint 424849097 + 3486784401 z. -/
def route1171 : Chain :=
  ⟨⟨4709903122, 38654705664⟩, 32, [], 32⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4709903122 38654705664 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 255949 (mod 2097152): B = 4717662994 (mod 38654705664), clock 32, endpoint 47283230 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨4717662994, 38654705664⟩, 32, [], 32⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4717662994 38654705664 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 256063 (mod 2097152): B = 4719764242 (mod 38654705664), clock 32, endpoint 47304290 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨4719764242, 38654705664⟩, 32, [], 32⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4719764242 38654705664 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 256120 (mod 2097152): B = 4720814866 (mod 38654705664), clock 32, endpoint 425833373 + 3486784401 z. -/
def route1174 : Chain :=
  ⟨⟨4720814866, 38654705664⟩, 32, [], 32⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4720814866 38654705664 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 256465 (mod 2097152): B = 4727173906 (mod 38654705664), clock 32, endpoint 142135661 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨4727173906, 38654705664⟩, 32, [], 32⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4727173906 38654705664 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 256483 (mod 2097152): B = 4727505682 (mod 38654705664), clock 32, endpoint 47381879 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨4727505682, 38654705664⟩, 32, [], 32⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4727505682 38654705664 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 256548 (mod 2097152): B = 4728703762 (mod 38654705664), clock 32, endpoint 142181660 + 1162261467 z. -/
def route1177 : Chain :=
  ⟨⟨4728703762, 38654705664⟩, 32, [], 32⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4728703762 38654705664 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 256557 (mod 2097152): B = 4728869650 (mod 38654705664), clock 32, endpoint 47395550 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨4728869650, 38654705664⟩, 32, [], 32⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4728869650 38654705664 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 256841 (mod 2097152): B = 4734104338 (mod 38654705664), clock 32, endpoint 427032128 + 3486784401 z. -/
def route1179 : Chain :=
  ⟨⟨4734104338, 38654705664⟩, 32, [], 32⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4734104338 38654705664 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 257087 (mod 2097152): B = 4738638610 (mod 38654705664), clock 32, endpoint 142480379 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨4738638610, 38654705664⟩, 32, [], 32⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4738638610 38654705664 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 257396 (mod 2097152): B = 4744334098 (mod 38654705664), clock 32, endpoint 142651631 + 1162261467 z. -/
def route1181 : Chain :=
  ⟨⟨4744334098, 38654705664⟩, 32, [], 32⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4744334098 38654705664 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 257453 (mod 2097152): B = 4745384722 (mod 38654705664), clock 32, endpoint 142683221 + 1162261467 z. -/
def route1182 : Chain :=
  ⟨⟨4745384722, 38654705664⟩, 32, [], 32⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4745384722 38654705664 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 257540 (mod 2097152): B = 4746988306 (mod 38654705664), clock 32, endpoint 5286350 + 43046721 z. -/
def route1183 : Chain :=
  ⟨⟨4746988306, 38654705664⟩, 32, [], 32⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4746988306 38654705664 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 257624 (mod 2097152): B = 4748536594 (mod 38654705664), clock 32, endpoint 142777991 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨4748536594, 38654705664⟩, 32, [], 32⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4748536594 38654705664 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 257767 (mod 2097152): B = 4751172370 (mod 38654705664), clock 32, endpoint 428571722 + 3486784401 z. -/
def route1185 : Chain :=
  ⟨⟨4751172370, 38654705664⟩, 32, [], 32⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4751172370 38654705664 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 257912 (mod 2097152): B = 4753845010 (mod 38654705664), clock 32, endpoint 428812805 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨4753845010, 38654705664⟩, 32, [], 32⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753845010 38654705664 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 258093 (mod 2097152): B = 4757181202 (mod 38654705664), clock 32, endpoint 15893102 + 129140163 z. -/
def route1187 : Chain :=
  ⟨⟨4757181202, 38654705664⟩, 32, [], 32⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4757181202 38654705664 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 258606 (mod 2097152): B = 4766636818 (mod 38654705664), clock 32, endpoint 15924692 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨4766636818, 38654705664⟩, 32, [], 32⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4766636818 38654705664 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 258673 (mod 2097152): B = 4767871762 (mod 38654705664), clock 32, endpoint 143359355 + 1162261467 z. -/
def route1189 : Chain :=
  ⟨⟨4767871762, 38654705664⟩, 32, [], 32⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4767871762 38654705664 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 258693 (mod 2097152): B = 4768240402 (mod 38654705664), clock 32, endpoint 430111316 + 3486784401 z. -/
def route1190 : Chain :=
  ⟨⟨4768240402, 38654705664⟩, 32, [], 32⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4768240402 38654705664 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 258948 (mod 2097152): B = 4772940562 (mod 38654705664), clock 32, endpoint 15945752 + 129140163 z. -/
def route1191 : Chain :=
  ⟨⟨4772940562, 38654705664⟩, 32, [], 32⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4772940562 38654705664 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 259052 (mod 2097152): B = 4774857490 (mod 38654705664), clock 32, endpoint 47856467 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨4774857490, 38654705664⟩, 32, [], 32⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4774857490 38654705664 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 260192 (mod 2097152): B = 4795869970 (mod 38654705664), clock 32, endpoint 48067067 + 387420489 z. -/
def route1193 : Chain :=
  ⟨⟨4795869970, 38654705664⟩, 32, [], 32⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795869970 38654705664 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 260384 (mod 2097152): B = 4799408914 (mod 38654705664), clock 32, endpoint 48102536 + 387420489 z. -/
def route1194 : Chain :=
  ⟨⟨4799408914, 38654705664⟩, 32, [], 32⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4799408914 38654705664 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 260460 (mod 2097152): B = 4800809746 (mod 38654705664), clock 32, endpoint 48116576 + 387420489 z. -/
def route1195 : Chain :=
  ⟨⟨4800809746, 38654705664⟩, 32, [], 32⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4800809746 38654705664 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 260990 (mod 2097152): B = 4810578706 (mod 38654705664), clock 32, endpoint 48214487 + 387420489 z. -/
def route1196 : Chain :=
  ⟨⟨4810578706, 38654705664⟩, 32, [], 32⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810578706 38654705664 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 261060 (mod 2097152): B = 4811868946 (mod 38654705664), clock 32, endpoint 48227420 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨4811868946, 38654705664⟩, 32, [], 32⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4811868946 38654705664 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 261306 (mod 2097152): B = 4816403218 (mod 38654705664), clock 32, endpoint 16090955 + 129140163 z. -/
def route1198 : Chain :=
  ⟨⟨4816403218, 38654705664⟩, 32, [], 32⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4816403218 38654705664 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 261411 (mod 2097152): B = 4818338578 (mod 38654705664), clock 32, endpoint 144876782 + 1162261467 z. -/
def route1199 : Chain :=
  ⟨⟨4818338578, 38654705664⟩, 32, [], 32⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4818338578 38654705664 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 261583 (mod 2097152): B = 4821508882 (mod 38654705664), clock 32, endpoint 48324035 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨4821508882, 38654705664⟩, 32, [], 32⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4821508882 38654705664 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 261614 (mod 2097152): B = 4822080274 (mod 38654705664), clock 32, endpoint 16109921 + 129140163 z. -/
def route1201 : Chain :=
  ⟨⟨4822080274, 38654705664⟩, 32, [], 32⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822080274 38654705664 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 261924 (mod 2097152): B = 4827794194 (mod 38654705664), clock 32, endpoint 145161092 + 1162261467 z. -/
def route1202 : Chain :=
  ⟨⟨4827794194, 38654705664⟩, 32, [], 32⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4827794194 38654705664 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 261937 (mod 2097152): B = 4828033810 (mod 38654705664), clock 32, endpoint 16129811 + 129140163 z. -/
def route1203 : Chain :=
  ⟨⟨4828033810, 38654705664⟩, 32, [], 32⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4828033810 38654705664 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 261965 (mod 2097152): B = 4828549906 (mod 38654705664), clock 32, endpoint 435551438 + 3486784401 z. -/
def route1204 : Chain :=
  ⟨⟨4828549906, 38654705664⟩, 32, [], 32⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4828549906 38654705664 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 262051 (mod 2097152): B = 4830135058 (mod 38654705664), clock 32, endpoint 16136831 + 129140163 z. -/
def route1205 : Chain :=
  ⟨⟨4830135058, 38654705664⟩, 32, [], 32⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4830135058 38654705664 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 262564 (mod 2097152): B = 4839590674 (mod 38654705664), clock 32, endpoint 16168421 + 129140163 z. -/
def route1206 : Chain :=
  ⟨⟨4839590674, 38654705664⟩, 32, [], 32⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4839590674 38654705664 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 262764 (mod 2097152): B = 4843277074 (mod 38654705664), clock 32, endpoint 145626626 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨4843277074, 38654705664⟩, 32, [], 32⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4843277074 38654705664 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 262906 (mod 2097152): B = 4845894418 (mod 38654705664), clock 32, endpoint 16189481 + 129140163 z. -/
def route1208 : Chain :=
  ⟨⟨4845894418, 38654705664⟩, 32, [], 32⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4845894418 38654705664 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 262915 (mod 2097152): B = 4846060306 (mod 38654705664), clock 32, endpoint 48570104 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨4846060306, 38654705664⟩, 32, [], 32⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4846060306 38654705664 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 262916 (mod 2097152): B = 4846078738 (mod 38654705664), clock 32, endpoint 145710866 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨4846078738, 38654705664⟩, 32, [], 32⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4846078738 38654705664 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 263064 (mod 2097152): B = 4848806674 (mod 38654705664), clock 32, endpoint 145792892 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨4848806674, 38654705664⟩, 32, [], 32⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4848806674 38654705664 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 263241 (mod 2097152): B = 4852069138 (mod 38654705664), clock 32, endpoint 1313018849 + 10460353203 z. -/
def route1212 : Chain :=
  ⟨⟨4852069138, 38654705664⟩, 32, [], 32⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4852069138 38654705664 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 263520 (mod 2097152): B = 4857211666 (mod 38654705664), clock 32, endpoint 438136823 + 3486784401 z. -/
def route1213 : Chain :=
  ⟨⟨4857211666, 38654705664⟩, 32, [], 32⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4857211666 38654705664 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 263550 (mod 2097152): B = 4857764626 (mod 38654705664), clock 32, endpoint 5409713 + 43046721 z. -/
def route1214 : Chain :=
  ⟨⟨4857764626, 38654705664⟩, 32, [], 32⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4857764626 38654705664 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 263979 (mod 2097152): B = 4865671954 (mod 38654705664), clock 32, endpoint 48766664 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨4865671954, 38654705664⟩, 32, [], 32⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4865671954 38654705664 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 264400 (mod 2097152): B = 4873431826 (mod 38654705664), clock 32, endpoint 146533313 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨4873431826, 38654705664⟩, 32, [], 32⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4873431826 38654705664 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 264418 (mod 2097152): B = 4873763602 (mod 38654705664), clock 32, endpoint 48847763 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨4873763602, 38654705664⟩, 32, [], 32⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4873763602 38654705664 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 264430 (mod 2097152): B = 4873984786 (mod 38654705664), clock 32, endpoint 5427776 + 43046721 z. -/
def route1218 : Chain :=
  ⟨⟨4873984786, 38654705664⟩, 32, [], 32⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4873984786 38654705664 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 264492 (mod 2097152): B = 4875127570 (mod 38654705664), clock 32, endpoint 48861434 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨4875127570, 38654705664⟩, 32, [], 32⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4875127570 38654705664 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 265214 (mod 2097152): B = 4888435474 (mod 38654705664), clock 32, endpoint 440953328 + 3486784401 z. -/
def route1220 : Chain :=
  ⟨⟨4888435474, 38654705664⟩, 32, [], 32⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4888435474 38654705664 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 265283 (mod 2097152): B = 4889707282 (mod 38654705664), clock 32, endpoint 147022679 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨4889707282, 38654705664⟩, 32, [], 32⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4889707282 38654705664 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 265670 (mod 2097152): B = 4896840466 (mod 38654705664), clock 32, endpoint 49079054 + 387420489 z. -/
def route1222 : Chain :=
  ⟨⟨4896840466, 38654705664⟩, 32, [], 32⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896840466 38654705664 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 265683 (mod 2097152): B = 4897080082 (mod 38654705664), clock 32, endpoint 441733088 + 3486784401 z. -/
def route1223 : Chain :=
  ⟨⟨4897080082, 38654705664⟩, 32, [], 32⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4897080082 38654705664 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 265857 (mod 2097152): B = 4900287250 (mod 38654705664), clock 32, endpoint 16371200 + 129140163 z. -/
def route1224 : Chain :=
  ⟨⟨4900287250, 38654705664⟩, 32, [], 32⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4900287250 38654705664 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 266089 (mod 2097152): B = 4904563474 (mod 38654705664), clock 32, endpoint 442408115 + 3486784401 z. -/
def route1225 : Chain :=
  ⟨⟨4904563474, 38654705664⟩, 32, [], 32⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4904563474 38654705664 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 266516 (mod 2097152): B = 4912433938 (mod 38654705664), clock 32, endpoint 16411781 + 129140163 z. -/
def route1226 : Chain :=
  ⟨⟨4912433938, 38654705664⟩, 32, [], 32⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4912433938 38654705664 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 266729 (mod 2097152): B = 4916359954 (mod 38654705664), clock 32, endpoint 147824066 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨4916359954, 38654705664⟩, 32, [], 32⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4916359954 38654705664 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 266760 (mod 2097152): B = 4916931346 (mod 38654705664), clock 32, endpoint 147841247 + 1162261467 z. -/
def route1228 : Chain :=
  ⟨⟨4916931346, 38654705664⟩, 32, [], 32⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4916931346 38654705664 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 267894 (mod 2097152): B = 4937833234 (mod 38654705664), clock 32, endpoint 1832960 + 14348907 z. -/
def route1229 : Chain :=
  ⟨⟨4937833234, 38654705664⟩, 32, [], 32⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4937833234 38654705664 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 268279 (mod 2097152): B = 4944929554 (mod 38654705664), clock 32, endpoint 49561031 + 387420489 z. -/
def route1230 : Chain :=
  ⟨⟨4944929554, 38654705664⟩, 32, [], 32⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4944929554 38654705664 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 268380 (mod 2097152): B = 4946791186 (mod 38654705664), clock 32, endpoint 148739066 + 1162261467 z. -/
def route1231 : Chain :=
  ⟨⟨4946791186, 38654705664⟩, 32, [], 32⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4946791186 38654705664 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 268471 (mod 2097152): B = 4948468498 (mod 38654705664), clock 32, endpoint 49596500 + 387420489 z. -/
def route1232 : Chain :=
  ⟨⟨4948468498, 38654705664⟩, 32, [], 32⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4948468498 38654705664 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 268707 (mod 2097152): B = 4952818450 (mod 38654705664), clock 32, endpoint 16546700 + 129140163 z. -/
def route1233 : Chain :=
  ⟨⟨4952818450, 38654705664⟩, 32, [], 32⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952818450 38654705664 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 268890 (mod 2097152): B = 4956191506 (mod 38654705664), clock 32, endpoint 149021714 + 1162261467 z. -/
def route1234 : Chain :=
  ⟨⟨4956191506, 38654705664⟩, 32, [], 32⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4956191506 38654705664 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 269112 (mod 2097152): B = 4960283410 (mod 38654705664), clock 32, endpoint 16571639 + 129140163 z. -/
def route1235 : Chain :=
  ⟨⟨4960283410, 38654705664⟩, 32, [], 32⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4960283410 38654705664 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 269220 (mod 2097152): B = 4962274066 (mod 38654705664), clock 32, endpoint 16578290 + 129140163 z. -/
def route1236 : Chain :=
  ⟨⟨4962274066, 38654705664⟩, 32, [], 32⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4962274066 38654705664 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 269302 (mod 2097152): B = 4963785490 (mod 38654705664), clock 32, endpoint 16583339 + 129140163 z. -/
def route1237 : Chain :=
  ⟨⟨4963785490, 38654705664⟩, 32, [], 32⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4963785490 38654705664 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 269473 (mod 2097152): B = 4966937362 (mod 38654705664), clock 32, endpoint 16593869 + 129140163 z. -/
def route1238 : Chain :=
  ⟨⟨4966937362, 38654705664⟩, 32, [], 32⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966937362 38654705664 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 269580 (mod 2097152): B = 4968909586 (mod 38654705664), clock 32, endpoint 49801373 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨4968909586, 38654705664⟩, 32, [], 32⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4968909586 38654705664 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 269815 (mod 2097152): B = 4973241106 (mod 38654705664), clock 32, endpoint 16614929 + 129140163 z. -/
def route1240 : Chain :=
  ⟨⟨4973241106, 38654705664⟩, 32, [], 32⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973241106 38654705664 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 270736 (mod 2097152): B = 4990216978 (mod 38654705664), clock 32, endpoint 450134354 + 3486784401 z. -/
def route1241 : Chain :=
  ⟨⟨4990216978, 38654705664⟩, 32, [], 32⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4990216978 38654705664 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 270810 (mod 2097152): B = 4991580946 (mod 38654705664), clock 32, endpoint 50028599 + 387420489 z. -/
def route1242 : Chain :=
  ⟨⟨4991580946, 38654705664⟩, 32, [], 32⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4991580946 38654705664 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 270833 (mod 2097152): B = 4992004882 (mod 38654705664), clock 32, endpoint 450295625 + 3486784401 z. -/
def route1243 : Chain :=
  ⟨⟨4992004882, 38654705664⟩, 32, [], 32⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4992004882 38654705664 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 270945 (mod 2097152): B = 4994069266 (mod 38654705664), clock 32, endpoint 50053538 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨4994069266, 38654705664⟩, 32, [], 32⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4994069266 38654705664 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 270980 (mod 2097152): B = 4994714386 (mod 38654705664), clock 32, endpoint 150180014 + 1162261467 z. -/
def route1245 : Chain :=
  ⟨⟨4994714386, 38654705664⟩, 32, [], 32⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4994714386 38654705664 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 271817 (mod 2097152): B = 5010141970 (mod 38654705664), clock 32, endpoint 1355794949 + 10460353203 z. -/
def route1246 : Chain :=
  ⟨⟨5010141970, 38654705664⟩, 32, [], 32⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5010141970 38654705664 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 272161 (mod 2097152): B = 5016482578 (mod 38654705664), clock 32, endpoint 50278178 + 387420489 z. -/
def route1247 : Chain :=
  ⟨⟨5016482578, 38654705664⟩, 32, [], 32⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5016482578 38654705664 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 272429 (mod 2097152): B = 5021422354 (mod 38654705664), clock 32, endpoint 50327687 + 387420489 z. -/
def route1248 : Chain :=
  ⟨⟨5021422354, 38654705664⟩, 32, [], 32⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5021422354 38654705664 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 272581 (mod 2097152): B = 5024224018 (mod 38654705664), clock 32, endpoint 50355767 + 387420489 z. -/
def route1249 : Chain :=
  ⟨⟨5024224018, 38654705664⟩, 32, [], 32⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5024224018 38654705664 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 272655 (mod 2097152): B = 5025587986 (mod 38654705664), clock 32, endpoint 50369438 + 387420489 z. -/
def route1250 : Chain :=
  ⟨⟨5025587986, 38654705664⟩, 32, [], 32⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5025587986 38654705664 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 272828 (mod 2097152): B = 5028776722 (mod 38654705664), clock 32, endpoint 50401397 + 387420489 z. -/
def route1251 : Chain :=
  ⟨⟨5028776722, 38654705664⟩, 32, [], 32⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5028776722 38654705664 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 273256 (mod 2097152): B = 5036665618 (mod 38654705664), clock 32, endpoint 151441391 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨5036665618, 38654705664⟩, 32, [], 32⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5036665618 38654705664 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 273472 (mod 2097152): B = 5040646930 (mod 38654705664), clock 32, endpoint 50520368 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨5040646930, 38654705664⟩, 32, [], 32⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040646930 38654705664 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 273656 (mod 2097152): B = 5044038418 (mod 38654705664), clock 32, endpoint 454989224 + 3486784401 z. -/
def route1254 : Chain :=
  ⟨⟨5044038418, 38654705664⟩, 32, [], 32⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5044038418 38654705664 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 273745 (mod 2097152): B = 5045678866 (mod 38654705664), clock 32, endpoint 1365411593 + 10460353203 z. -/
def route1255 : Chain :=
  ⟨⟨5045678866, 38654705664⟩, 32, [], 32⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5045678866 38654705664 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 274153 (mod 2097152): B = 5053199122 (mod 38654705664), clock 32, endpoint 455815550 + 3486784401 z. -/
def route1256 : Chain :=
  ⟨⟨5053199122, 38654705664⟩, 32, [], 32⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5053199122 38654705664 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 274286 (mod 2097152): B = 5055650578 (mod 38654705664), clock 32, endpoint 16890248 + 129140163 z. -/
def route1257 : Chain :=
  ⟨⟨5055650578, 38654705664⟩, 32, [], 32⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5055650578 38654705664 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 274677 (mod 2097152): B = 5062857490 (mod 38654705664), clock 32, endpoint 456686768 + 3486784401 z. -/
def route1258 : Chain :=
  ⟨⟨5062857490, 38654705664⟩, 32, [], 32⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5062857490 38654705664 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 274803 (mod 2097152): B = 5065179922 (mod 38654705664), clock 32, endpoint 456896258 + 3486784401 z. -/
def route1259 : Chain :=
  ⟨⟨5065179922, 38654705664⟩, 32, [], 32⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5065179922 38654705664 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 275112 (mod 2097152): B = 5070875410 (mod 38654705664), clock 32, endpoint 50823335 + 387420489 z. -/
def route1260 : Chain :=
  ⟨⟨5070875410, 38654705664⟩, 32, [], 32⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5070875410 38654705664 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 275305 (mod 2097152): B = 5074432786 (mod 38654705664), clock 32, endpoint 1373192696 + 10460353203 z. -/
def route1261 : Chain :=
  ⟨⟨5074432786, 38654705664⟩, 32, [], 32⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5074432786 38654705664 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 275337 (mod 2097152): B = 5075022610 (mod 38654705664), clock 32, endpoint 457784102 + 3486784401 z. -/
def route1262 : Chain :=
  ⟨⟨5075022610, 38654705664⟩, 32, [], 32⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5075022610 38654705664 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 275682 (mod 2097152): B = 5081381650 (mod 38654705664), clock 32, endpoint 50928635 + 387420489 z. -/
def route1263 : Chain :=
  ⟨⟨5081381650, 38654705664⟩, 32, [], 32⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5081381650 38654705664 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 275734 (mod 2097152): B = 5082340114 (mod 38654705664), clock 32, endpoint 5659805 + 43046721 z. -/
def route1264 : Chain :=
  ⟨⟨5082340114, 38654705664⟩, 32, [], 32⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5082340114 38654705664 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 276366 (mod 2097152): B = 5093989138 (mod 38654705664), clock 32, endpoint 51054995 + 387420489 z. -/
def route1265 : Chain :=
  ⟨⟨5093989138, 38654705664⟩, 32, [], 32⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5093989138 38654705664 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 276444 (mod 2097152): B = 5095426834 (mod 38654705664), clock 32, endpoint 51069404 + 387420489 z. -/
def route1266 : Chain :=
  ⟨⟨5095426834, 38654705664⟩, 32, [], 32⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5095426834 38654705664 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 276872 (mod 2097152): B = 5103315730 (mod 38654705664), clock 32, endpoint 1381008710 + 10460353203 z. -/
def route1267 : Chain :=
  ⟨⟨5103315730, 38654705664⟩, 32, [], 32⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5103315730 38654705664 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 276900 (mod 2097152): B = 5103831826 (mod 38654705664), clock 32, endpoint 51153644 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨5103831826, 38654705664⟩, 32, [], 32⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5103831826 38654705664 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 277157 (mod 2097152): B = 5108568850 (mod 38654705664), clock 32, endpoint 153603362 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨5108568850, 38654705664⟩, 32, [], 32⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5108568850 38654705664 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 277389 (mod 2097152): B = 5112845074 (mod 38654705664), clock 32, endpoint 17081327 + 129140163 z. -/
def route1270 : Chain :=
  ⟨⟨5112845074, 38654705664⟩, 32, [], 32⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5112845074 38654705664 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 277444 (mod 2097152): B = 5113858834 (mod 38654705664), clock 32, endpoint 5694905 + 43046721 z. -/
def route1271 : Chain :=
  ⟨⟨5113858834, 38654705664⟩, 32, [], 32⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5113858834 38654705664 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 277645 (mod 2097152): B = 5117563666 (mod 38654705664), clock 32, endpoint 461621450 + 3486784401 z. -/
def route1272 : Chain :=
  ⟨⟨5117563666, 38654705664⟩, 32, [], 32⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5117563666 38654705664 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 277902 (mod 2097152): B = 5122300690 (mod 38654705664), clock 32, endpoint 17112917 + 129140163 z. -/
def route1273 : Chain :=
  ⟨⟨5122300690, 38654705664⟩, 32, [], 32⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5122300690 38654705664 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 278121 (mod 2097152): B = 5126337298 (mod 38654705664), clock 32, endpoint 154137620 + 1162261467 z. -/
def route1274 : Chain :=
  ⟨⟨5126337298, 38654705664⟩, 32, [], 32⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5126337298 38654705664 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 278390 (mod 2097152): B = 5131295506 (mod 38654705664), clock 32, endpoint 17142968 + 129140163 z. -/
def route1275 : Chain :=
  ⟨⟨5131295506, 38654705664⟩, 32, [], 32⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5131295506 38654705664 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 278521 (mod 2097152): B = 5133710098 (mod 38654705664), clock 32, endpoint 463077911 + 3486784401 z. -/
def route1276 : Chain :=
  ⟨⟨5133710098, 38654705664⟩, 32, [], 32⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5133710098 38654705664 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 278565 (mod 2097152): B = 5134521106 (mod 38654705664), clock 32, endpoint 154383689 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨5134521106, 38654705664⟩, 32, [], 32⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5134521106 38654705664 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 278918 (mod 2097152): B = 5141027602 (mod 38654705664), clock 32, endpoint 51526442 + 387420489 z. -/
def route1278 : Chain :=
  ⟨⟨5141027602, 38654705664⟩, 32, [], 32⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5141027602 38654705664 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 279032 (mod 2097152): B = 5143128850 (mod 38654705664), clock 32, endpoint 51547502 + 387420489 z. -/
def route1279 : Chain :=
  ⟨⟨5143128850, 38654705664⟩, 32, [], 32⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5143128850 38654705664 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 279089 (mod 2097152): B = 5144179474 (mod 38654705664), clock 32, endpoint 51558032 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨5144179474, 38654705664⟩, 32, [], 32⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5144179474 38654705664 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 280144 (mod 2097152): B = 5163625234 (mod 38654705664), clock 32, endpoint 155258786 + 1162261467 z. -/
def route1281 : Chain :=
  ⟨⟨5163625234, 38654705664⟩, 32, [], 32⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5163625234 38654705664 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 280668 (mod 2097152): B = 5173283602 (mod 38654705664), clock 32, endpoint 51849731 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨5173283602, 38654705664⟩, 32, [], 32⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5173283602 38654705664 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 280785 (mod 2097152): B = 5175440146 (mod 38654705664), clock 32, endpoint 155614034 + 1162261467 z. -/
def route1283 : Chain :=
  ⟨⟨5175440146, 38654705664⟩, 32, [], 32⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5175440146 38654705664 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 281324 (mod 2097152): B = 5185374994 (mod 38654705664), clock 32, endpoint 155912753 + 1162261467 z. -/
def route1284 : Chain :=
  ⟨⟨5185374994, 38654705664⟩, 32, [], 32⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5185374994 38654705664 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 281860 (mod 2097152): B = 5195254546 (mod 38654705664), clock 32, endpoint 17356646 + 129140163 z. -/
def route1285 : Chain :=
  ⟨⟨5195254546, 38654705664⟩, 32, [], 32⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5195254546 38654705664 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 282040 (mod 2097152): B = 5198572306 (mod 38654705664), clock 32, endpoint 468928703 + 3486784401 z. -/
def route1286 : Chain :=
  ⟨⟨5198572306, 38654705664⟩, 32, [], 32⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5198572306 38654705664 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 282364 (mod 2097152): B = 5204544274 (mod 38654705664), clock 32, endpoint 156489131 + 1162261467 z. -/
def route1287 : Chain :=
  ⟨⟨5204544274, 38654705664⟩, 32, [], 32⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5204544274 38654705664 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 282639 (mod 2097152): B = 5209613074 (mod 38654705664), clock 32, endpoint 17404616 + 129140163 z. -/
def route1288 : Chain :=
  ⟨⟨5209613074, 38654705664⟩, 32, [], 32⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5209613074 38654705664 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 282744 (mod 2097152): B = 5211548434 (mod 38654705664), clock 32, endpoint 156699731 + 1162261467 z. -/
def route1289 : Chain :=
  ⟨⟨5211548434, 38654705664⟩, 32, [], 32⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5211548434 38654705664 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 282838 (mod 2097152): B = 5213281042 (mod 38654705664), clock 32, endpoint 52250609 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨5213281042, 38654705664⟩, 32, [], 32⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5213281042 38654705664 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 282857 (mod 2097152): B = 5213631250 (mod 38654705664), clock 32, endpoint 52254119 + 387420489 z. -/
def route1291 : Chain :=
  ⟨⟨5213631250, 38654705664⟩, 32, [], 32⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5213631250 38654705664 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 283313 (mod 2097152): B = 5222036242 (mod 38654705664), clock 32, endpoint 52338359 + 387420489 z. -/
def route1292 : Chain :=
  ⟨⟨5222036242, 38654705664⟩, 32, [], 32⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5222036242 38654705664 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 283753 (mod 2097152): B = 5230146322 (mod 38654705664), clock 32, endpoint 157258928 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨5230146322, 38654705664⟩, 32, [], 32⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5230146322 38654705664 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 284000 (mod 2097152): B = 5234699026 (mod 38654705664), clock 32, endpoint 157395818 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨5234699026, 38654705664⟩, 32, [], 32⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5234699026 38654705664 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 284360 (mod 2097152): B = 5241334546 (mod 38654705664), clock 32, endpoint 52531778 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨5241334546, 38654705664⟩, 32, [], 32⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5241334546 38654705664 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 284512 (mod 2097152): B = 5244136210 (mod 38654705664), clock 32, endpoint 52559858 + 387420489 z. -/
def route1296 : Chain :=
  ⟨⟨5244136210, 38654705664⟩, 32, [], 32⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5244136210 38654705664 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 285628 (mod 2097152): B = 5264706322 (mod 38654705664), clock 32, endpoint 17588675 + 129140163 z. -/
def route1297 : Chain :=
  ⟨⟨5264706322, 38654705664⟩, 32, [], 32⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5264706322 38654705664 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 285827 (mod 2097152): B = 5268374290 (mod 38654705664), clock 32, endpoint 475225076 + 3486784401 z. -/
def route1298 : Chain :=
  ⟨⟨5268374290, 38654705664⟩, 32, [], 32⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5268374290 38654705664 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 286065 (mod 2097152): B = 5272761106 (mod 38654705664), clock 32, endpoint 475620779 + 3486784401 z. -/
def route1299 : Chain :=
  ⟨⟨5272761106, 38654705664⟩, 32, [], 32⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5272761106 38654705664 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 286321 (mod 2097152): B = 5277479698 (mod 38654705664), clock 32, endpoint 1428139235 + 10460353203 z. -/
def route1300 : Chain :=
  ⟨⟨5277479698, 38654705664⟩, 32, [], 32⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5277479698 38654705664 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 286369 (mod 2097152): B = 5278364434 (mod 38654705664), clock 32, endpoint 17634305 + 129140163 z. -/
def route1301 : Chain :=
  ⟨⟨5278364434, 38654705664⟩, 32, [], 32⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5278364434 38654705664 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 286633 (mod 2097152): B = 5283230482 (mod 38654705664), clock 32, endpoint 158855051 + 1162261467 z. -/
def route1302 : Chain :=
  ⟨⟨5283230482, 38654705664⟩, 32, [], 32⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5283230482 38654705664 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 286728 (mod 2097152): B = 5284981522 (mod 38654705664), clock 32, endpoint 158907701 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨5284981522, 38654705664⟩, 32, [], 32⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5284981522 38654705664 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 286956 (mod 2097152): B = 5289184018 (mod 38654705664), clock 32, endpoint 159034061 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨5289184018, 38654705664⟩, 32, [], 32⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289184018 38654705664 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 287217 (mod 2097152): B = 5293994770 (mod 38654705664), clock 32, endpoint 1432608383 + 10460353203 z. -/
def route1305 : Chain :=
  ⟨⟨5293994770, 38654705664⟩, 32, [], 32⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5293994770 38654705664 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 287332 (mod 2097152): B = 5296114450 (mod 38654705664), clock 32, endpoint 17693606 + 129140163 z. -/
def route1306 : Chain :=
  ⟨⟨5296114450, 38654705664⟩, 32, [], 32⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5296114450 38654705664 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 287754 (mod 2097152): B = 5303892754 (mod 38654705664), clock 32, endpoint 5906531 + 43046721 z. -/
def route1307 : Chain :=
  ⟨⟨5303892754, 38654705664⟩, 32, [], 32⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5303892754 38654705664 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 288041 (mod 2097152): B = 5309182738 (mod 38654705664), clock 32, endpoint 159635378 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨5309182738, 38654705664⟩, 32, [], 32⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5309182738 38654705664 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 288060 (mod 2097152): B = 5309532946 (mod 38654705664), clock 32, endpoint 159645908 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨5309532946, 38654705664⟩, 32, [], 32⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5309532946 38654705664 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 288128 (mod 2097152): B = 5310786322 (mod 38654705664), clock 32, endpoint 53227865 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨5310786322, 38654705664⟩, 32, [], 32⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5310786322 38654705664 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 288352 (mod 2097152): B = 5314915090 (mod 38654705664), clock 32, endpoint 159807737 + 1162261467 z. -/
def route1311 : Chain :=
  ⟨⟨5314915090, 38654705664⟩, 32, [], 32⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5314915090 38654705664 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 288433 (mod 2097152): B = 5316408082 (mod 38654705664), clock 32, endpoint 159852629 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨5316408082, 38654705664⟩, 32, [], 32⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5316408082 38654705664 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 288734 (mod 2097152): B = 5321956114 (mod 38654705664), clock 32, endpoint 53339816 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨5321956114, 38654705664⟩, 32, [], 32⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5321956114 38654705664 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 288756 (mod 2097152): B = 5322361618 (mod 38654705664), clock 32, endpoint 160031639 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨5322361618, 38654705664⟩, 32, [], 32⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5322361618 38654705664 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 289244 (mod 2097152): B = 5331356434 (mod 38654705664), clock 32, endpoint 17811344 + 129140163 z. -/
def route1315 : Chain :=
  ⟨⟨5331356434, 38654705664⟩, 32, [], 32⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5331356434 38654705664 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 289388 (mod 2097152): B = 5334010642 (mod 38654705664), clock 32, endpoint 160381898 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨5334010642, 38654705664⟩, 32, [], 32⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5334010642 38654705664 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 289662 (mod 2097152): B = 5339061010 (mod 38654705664), clock 32, endpoint 17837084 + 129140163 z. -/
def route1317 : Chain :=
  ⟨⟨5339061010, 38654705664⟩, 32, [], 32⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5339061010 38654705664 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 289738 (mod 2097152): B = 5340461842 (mod 38654705664), clock 32, endpoint 17841764 + 129140163 z. -/
def route1318 : Chain :=
  ⟨⟨5340461842, 38654705664⟩, 32, [], 32⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5340461842 38654705664 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 289798 (mod 2097152): B = 5341567762 (mod 38654705664), clock 32, endpoint 160609124 + 1162261467 z. -/
def route1319 : Chain :=
  ⟨⟨5341567762, 38654705664⟩, 32, [], 32⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341567762 38654705664 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 289814 (mod 2097152): B = 5341862674 (mod 38654705664), clock 32, endpoint 17846444 + 129140163 z. -/
def route1320 : Chain :=
  ⟨⟨5341862674, 38654705664⟩, 32, [], 32⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5341862674 38654705664 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 289913 (mod 2097152): B = 5343687442 (mod 38654705664), clock 32, endpoint 482018573 + 3486784401 z. -/
def route1321 : Chain :=
  ⟨⟨5343687442, 38654705664⟩, 32, [], 32⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5343687442 38654705664 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 290036 (mod 2097152): B = 5345954578 (mod 38654705664), clock 32, endpoint 17860115 + 129140163 z. -/
def route1322 : Chain :=
  ⟨⟨5345954578, 38654705664⟩, 32, [], 32⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5345954578 38654705664 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 290270 (mod 2097152): B = 5350267666 (mod 38654705664), clock 32, endpoint 17874524 + 129140163 z. -/
def route1323 : Chain :=
  ⟨⟨5350267666, 38654705664⟩, 32, [], 32⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5350267666 38654705664 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 290280 (mod 2097152): B = 5350451986 (mod 38654705664), clock 32, endpoint 160876253 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨5350451986, 38654705664⟩, 32, [], 32⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5350451986 38654705664 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 290470 (mod 2097152): B = 5353954066 (mod 38654705664), clock 32, endpoint 160981553 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨5353954066, 38654705664⟩, 32, [], 32⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5353954066 38654705664 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 290489 (mod 2097152): B = 5354304274 (mod 38654705664), clock 32, endpoint 160992083 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨5354304274, 38654705664⟩, 32, [], 32⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5354304274 38654705664 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 290526 (mod 2097152): B = 5354986258 (mod 38654705664), clock 32, endpoint 483037769 + 3486784401 z. -/
def route1327 : Chain :=
  ⟨⟨5354986258, 38654705664⟩, 32, [], 32⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5354986258 38654705664 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 290529 (mod 2097152): B = 5355041554 (mod 38654705664), clock 32, endpoint 483042752 + 3486784401 z. -/
def route1328 : Chain :=
  ⟨⟨5355041554, 38654705664⟩, 32, [], 32⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5355041554 38654705664 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 290686 (mod 2097152): B = 5357935378 (mod 38654705664), clock 32, endpoint 5966714 + 43046721 z. -/
def route1329 : Chain :=
  ⟨⟨5357935378, 38654705664⟩, 32, [], 32⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5357935378 38654705664 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 290737 (mod 2097152): B = 5358875410 (mod 38654705664), clock 32, endpoint 483388580 + 3486784401 z. -/
def route1330 : Chain :=
  ⟨⟨5358875410, 38654705664⟩, 32, [], 32⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5358875410 38654705664 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 290876 (mod 2097152): B = 5361437458 (mod 38654705664), clock 32, endpoint 161206562 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨5361437458, 38654705664⟩, 32, [], 32⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5361437458 38654705664 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 290981 (mod 2097152): B = 5363372818 (mod 38654705664), clock 32, endpoint 1451382779 + 10460353203 z. -/
def route1332 : Chain :=
  ⟨⟨5363372818, 38654705664⟩, 32, [], 32⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5363372818 38654705664 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 291001 (mod 2097152): B = 5363741458 (mod 38654705664), clock 32, endpoint 53758613 + 387420489 z. -/
def route1333 : Chain :=
  ⟨⟨5363741458, 38654705664⟩, 32, [], 32⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5363741458 38654705664 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 291061 (mod 2097152): B = 5364847378 (mod 38654705664), clock 32, endpoint 1451781812 + 10460353203 z. -/
def route1334 : Chain :=
  ⟨⟨5364847378, 38654705664⟩, 32, [], 32⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5364847378 38654705664 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 291642 (mod 2097152): B = 5375556370 (mod 38654705664), clock 32, endpoint 1995446 + 14348907 z. -/
def route1335 : Chain :=
  ⟨⟨5375556370, 38654705664⟩, 32, [], 32⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5375556370 38654705664 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 291923 (mod 2097152): B = 5380735762 (mod 38654705664), clock 32, endpoint 161786819 + 1162261467 z. -/
def route1336 : Chain :=
  ⟨⟨5380735762, 38654705664⟩, 32, [], 32⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5380735762 38654705664 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 292128 (mod 2097152): B = 5384514322 (mod 38654705664), clock 32, endpoint 161900432 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨5384514322, 38654705664⟩, 32, [], 32⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5384514322 38654705664 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 292540 (mod 2097152): B = 5392108306 (mod 38654705664), clock 32, endpoint 54042923 + 387420489 z. -/
def route1338 : Chain :=
  ⟨⟨5392108306, 38654705664⟩, 32, [], 32⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5392108306 38654705664 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 293116 (mod 2097152): B = 5402725138 (mod 38654705664), clock 32, endpoint 4386095750 + 31381059609 z. -/
def route1339 : Chain :=
  ⟨⟨5402725138, 38654705664⟩, 32, [], 32⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402725138 38654705664 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 293772 (mod 2097152): B = 5414816530 (mod 38654705664), clock 32, endpoint 18090173 + 129140163 z. -/
def route1340 : Chain :=
  ⟨⟨5414816530, 38654705664⟩, 32, [], 32⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5414816530 38654705664 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 293943 (mod 2097152): B = 5417968402 (mod 38654705664), clock 32, endpoint 18100703 + 129140163 z. -/
def route1341 : Chain :=
  ⟨⟨5417968402, 38654705664⟩, 32, [], 32⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5417968402 38654705664 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 294285 (mod 2097152): B = 5424272146 (mod 38654705664), clock 32, endpoint 18121763 + 129140163 z. -/
def route1342 : Chain :=
  ⟨⟨5424272146, 38654705664⟩, 32, [], 32⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424272146 38654705664 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 294371 (mod 2097152): B = 5425857298 (mod 38654705664), clock 32, endpoint 163143524 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨5425857298, 38654705664⟩, 32, [], 32⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5425857298 38654705664 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 294428 (mod 2097152): B = 5426907922 (mod 38654705664), clock 32, endpoint 163175114 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨5426907922, 38654705664⟩, 32, [], 32⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5426907922 38654705664 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 294505 (mod 2097152): B = 5428327186 (mod 38654705664), clock 32, endpoint 489653363 + 3486784401 z. -/
def route1345 : Chain :=
  ⟨⟨5428327186, 38654705664⟩, 32, [], 32⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5428327186 38654705664 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 294644 (mod 2097152): B = 5430889234 (mod 38654705664), clock 32, endpoint 6047957 + 43046721 z. -/
def route1346 : Chain :=
  ⟨⟨5430889234, 38654705664⟩, 32, [], 32⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430889234 38654705664 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 294864 (mod 2097152): B = 5434944274 (mod 38654705664), clock 32, endpoint 54472250 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨5434944274, 38654705664⟩, 32, [], 32⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5434944274 38654705664 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 295166 (mod 2097152): B = 5440510738 (mod 38654705664), clock 32, endpoint 18176015 + 129140163 z. -/
def route1348 : Chain :=
  ⟨⟨5440510738, 38654705664⟩, 32, [], 32⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5440510738 38654705664 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 295608 (mod 2097152): B = 5448657682 (mod 38654705664), clock 32, endpoint 1474461731 + 10460353203 z. -/
def route1349 : Chain :=
  ⟨⟨5448657682, 38654705664⟩, 32, [], 32⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5448657682 38654705664 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 295932 (mod 2097152): B = 5454629650 (mod 38654705664), clock 32, endpoint 492025934 + 3486784401 z. -/
def route1350 : Chain :=
  ⟨⟨5454629650, 38654705664⟩, 32, [], 32⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5454629650 38654705664 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 296049 (mod 2097152): B = 5456786194 (mod 38654705664), clock 32, endpoint 4429984142 + 31381059609 z. -/
def route1351 : Chain :=
  ⟨⟨5456786194, 38654705664⟩, 32, [], 32⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5456786194 38654705664 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 296213 (mod 2097152): B = 5459809042 (mod 38654705664), clock 32, endpoint 54721460 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨5459809042, 38654705664⟩, 32, [], 32⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5459809042 38654705664 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 296444 (mod 2097152): B = 5464066834 (mod 38654705664), clock 32, endpoint 164292401 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨5464066834, 38654705664⟩, 32, [], 32⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464066834 38654705664 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 296470 (mod 2097152): B = 5464546066 (mod 38654705664), clock 32, endpoint 18256313 + 129140163 z. -/
def route1354 : Chain :=
  ⟨⟨5464546066, 38654705664⟩, 32, [], 32⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464546066 38654705664 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 296538 (mod 2097152): B = 5465799442 (mod 38654705664), clock 32, endpoint 54781499 + 387420489 z. -/
def route1355 : Chain :=
  ⟨⟨5465799442, 38654705664⟩, 32, [], 32⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5465799442 38654705664 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 296744 (mod 2097152): B = 5469596434 (mod 38654705664), clock 32, endpoint 493375988 + 3486784401 z. -/
def route1356 : Chain :=
  ⟨⟨5469596434, 38654705664⟩, 32, [], 32⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5469596434 38654705664 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 297169 (mod 2097152): B = 5477430034 (mod 38654705664), clock 32, endpoint 494082605 + 3486784401 z. -/
def route1357 : Chain :=
  ⟨⟨5477430034, 38654705664⟩, 32, [], 32⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5477430034 38654705664 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 297308 (mod 2097152): B = 5479992082 (mod 38654705664), clock 32, endpoint 164771237 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨5479992082, 38654705664⟩, 32, [], 32⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5479992082 38654705664 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 297872 (mod 2097152): B = 5490387730 (mod 38654705664), clock 32, endpoint 495251435 + 3486784401 z. -/
def route1359 : Chain :=
  ⟨⟨5490387730, 38654705664⟩, 32, [], 32⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5490387730 38654705664 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 299060 (mod 2097152): B = 5512284946 (mod 38654705664), clock 32, endpoint 18415802 + 129140163 z. -/
def route1360 : Chain :=
  ⟨⟨5512284946, 38654705664⟩, 32, [], 32⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5512284946 38654705664 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 299867 (mod 2097152): B = 5527159570 (mod 38654705664), clock 32, endpoint 55396487 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨5527159570, 38654705664⟩, 32, [], 32⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5527159570 38654705664 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 300060 (mod 2097152): B = 5530716946 (mod 38654705664), clock 32, endpoint 166296422 + 1162261467 z. -/
def route1362 : Chain :=
  ⟨⟨5530716946, 38654705664⟩, 32, [], 32⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5530716946 38654705664 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 300086 (mod 2097152): B = 5531196178 (mod 38654705664), clock 32, endpoint 18478982 + 129140163 z. -/
def route1363 : Chain :=
  ⟨⟨5531196178, 38654705664⟩, 32, [], 32⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531196178 38654705664 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 300228 (mod 2097152): B = 5533813522 (mod 38654705664), clock 32, endpoint 55463177 + 387420489 z. -/
def route1364 : Chain :=
  ⟨⟨5533813522, 38654705664⟩, 32, [], 32⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5533813522 38654705664 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 300439 (mod 2097152): B = 5537702674 (mod 38654705664), clock 32, endpoint 55502156 + 387420489 z. -/
def route1365 : Chain :=
  ⟨⟨5537702674, 38654705664⟩, 32, [], 32⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5537702674 38654705664 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 300934 (mod 2097152): B = 5546826514 (mod 38654705664), clock 32, endpoint 166780802 + 1162261467 z. -/
def route1366 : Chain :=
  ⟨⟨5546826514, 38654705664⟩, 32, [], 32⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5546826514 38654705664 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 301105 (mod 2097152): B = 5549978386 (mod 38654705664), clock 32, endpoint 166875572 + 1162261467 z. -/
def route1367 : Chain :=
  ⟨⟨5549978386, 38654705664⟩, 32, [], 32⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549978386 38654705664 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 301190 (mod 2097152): B = 5551545106 (mod 38654705664), clock 32, endpoint 166922678 + 1162261467 z. -/
def route1368 : Chain :=
  ⟨⟨5551545106, 38654705664⟩, 32, [], 32⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5551545106 38654705664 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 301790 (mod 2097152): B = 5562604306 (mod 38654705664), clock 32, endpoint 55751735 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨5562604306, 38654705664⟩, 32, [], 32⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5562604306 38654705664 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 301805 (mod 2097152): B = 5562880786 (mod 38654705664), clock 32, endpoint 55754507 + 387420489 z. -/
def route1370 : Chain :=
  ⟨⟨5562880786, 38654705664⟩, 32, [], 32⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5562880786 38654705664 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 302138 (mod 2097152): B = 5569018642 (mod 38654705664), clock 32, endpoint 18605342 + 129140163 z. -/
def route1371 : Chain :=
  ⟨⟨5569018642, 38654705664⟩, 32, [], 32⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5569018642 38654705664 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 302302 (mod 2097152): B = 5572041490 (mod 38654705664), clock 32, endpoint 167538962 + 1162261467 z. -/
def route1372 : Chain :=
  ⟨⟨5572041490, 38654705664⟩, 32, [], 32⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5572041490 38654705664 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 302417 (mod 2097152): B = 5574161170 (mod 38654705664), clock 32, endpoint 502808078 + 3486784401 z. -/
def route1373 : Chain :=
  ⟨⟨5574161170, 38654705664⟩, 32, [], 32⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5574161170 38654705664 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 302496 (mod 2097152): B = 5575617298 (mod 38654705664), clock 32, endpoint 167646476 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨5575617298, 38654705664⟩, 32, [], 32⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575617298 38654705664 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 302782 (mod 2097152): B = 5580888850 (mod 38654705664), clock 32, endpoint 2071667 + 14348907 z. -/
def route1375 : Chain :=
  ⟨⟨5580888850, 38654705664⟩, 32, [], 32⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5580888850 38654705664 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 303949 (mod 2097152): B = 5602398994 (mod 38654705664), clock 32, endpoint 168451742 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨5602398994, 38654705664⟩, 32, [], 32⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602398994 38654705664 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 303968 (mod 2097152): B = 5602749202 (mod 38654705664), clock 32, endpoint 168462272 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨5602749202, 38654705664⟩, 32, [], 32⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602749202 38654705664 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 304015 (mod 2097152): B = 5603615506 (mod 38654705664), clock 32, endpoint 56162774 + 387420489 z. -/
def route1378 : Chain :=
  ⟨⟨5603615506, 38654705664⟩, 32, [], 32⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5603615506 38654705664 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 304072 (mod 2097152): B = 5604666130 (mod 38654705664), clock 32, endpoint 56173304 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨5604666130, 38654705664⟩, 32, [], 32⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5604666130 38654705664 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 304173 (mod 2097152): B = 5606527762 (mod 38654705664), clock 32, endpoint 168575885 + 1162261467 z. -/
def route1380 : Chain :=
  ⟨⟨5606527762, 38654705664⟩, 32, [], 32⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5606527762 38654705664 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 305091 (mod 2097152): B = 5623448338 (mod 38654705664), clock 32, endpoint 169084649 + 1162261467 z. -/
def route1381 : Chain :=
  ⟨⟨5623448338, 38654705664⟩, 32, [], 32⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5623448338 38654705664 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 305150 (mod 2097152): B = 5624535826 (mod 38654705664), clock 32, endpoint 6263606 + 43046721 z. -/
def route1382 : Chain :=
  ⟨⟨5624535826, 38654705664⟩, 32, [], 32⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5624535826 38654705664 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 305224 (mod 2097152): B = 5625899794 (mod 38654705664), clock 32, endpoint 169158359 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨5625899794, 38654705664⟩, 32, [], 32⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5625899794 38654705664 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 305646 (mod 2097152): B = 5633678098 (mod 38654705664), clock 32, endpoint 18821360 + 129140163 z. -/
def route1384 : Chain :=
  ⟨⟨5633678098, 38654705664⟩, 32, [], 32⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5633678098 38654705664 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 306096 (mod 2097152): B = 5641972498 (mod 38654705664), clock 32, endpoint 18849071 + 129140163 z. -/
def route1385 : Chain :=
  ⟨⟨5641972498, 38654705664⟩, 32, [], 32⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5641972498 38654705664 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 306358 (mod 2097152): B = 5646801682 (mod 38654705664), clock 32, endpoint 509360501 + 3486784401 z. -/
def route1386 : Chain :=
  ⟨⟨5646801682, 38654705664⟩, 32, [], 32⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5646801682 38654705664 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 306444 (mod 2097152): B = 5648386834 (mod 38654705664), clock 32, endpoint 18870500 + 129140163 z. -/
def route1387 : Chain :=
  ⟨⟨5648386834, 38654705664⟩, 32, [], 32⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5648386834 38654705664 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 306662 (mod 2097152): B = 5652405010 (mod 38654705664), clock 32, endpoint 56651771 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨5652405010, 38654705664⟩, 32, [], 32⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5652405010 38654705664 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 307121 (mod 2097152): B = 5660865298 (mod 38654705664), clock 32, endpoint 1531887248 + 10460353203 z. -/
def route1389 : Chain :=
  ⟨⟨5660865298, 38654705664⟩, 32, [], 32⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5660865298 38654705664 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 308366 (mod 2097152): B = 5683813138 (mod 38654705664), clock 32, endpoint 170899685 + 1162261467 z. -/
def route1390 : Chain :=
  ⟨⟨5683813138, 38654705664⟩, 32, [], 32⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5683813138 38654705664 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 308600 (mod 2097152): B = 5688126226 (mod 38654705664), clock 32, endpoint 57009791 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨5688126226, 38654705664⟩, 32, [], 32⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5688126226 38654705664 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 308716 (mod 2097152): B = 5690264338 (mod 38654705664), clock 32, endpoint 57031220 + 387420489 z. -/
def route1392 : Chain :=
  ⟨⟨5690264338, 38654705664⟩, 32, [], 32⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5690264338 38654705664 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 308830 (mod 2097152): B = 5692365586 (mod 38654705664), clock 32, endpoint 57052280 + 387420489 z. -/
def route1393 : Chain :=
  ⟨⟨5692365586, 38654705664⟩, 32, [], 32⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5692365586 38654705664 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 308868 (mod 2097152): B = 5693066002 (mod 38654705664), clock 32, endpoint 57059300 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨5693066002, 38654705664⟩, 32, [], 32⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5693066002 38654705664 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 309049 (mod 2097152): B = 5696402194 (mod 38654705664), clock 32, endpoint 171278210 + 1162261467 z. -/
def route1395 : Chain :=
  ⟨⟨5696402194, 38654705664⟩, 32, [], 32⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5696402194 38654705664 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 309091 (mod 2097152): B = 5697176338 (mod 38654705664), clock 32, endpoint 19033499 + 129140163 z. -/
def route1396 : Chain :=
  ⟨⟨5697176338, 38654705664⟩, 32, [], 32⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5697176338 38654705664 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 309436 (mod 2097152): B = 5703535378 (mod 38654705664), clock 32, endpoint 57164231 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨5703535378, 38654705664⟩, 32, [], 32⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5703535378 38654705664 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 309593 (mod 2097152): B = 5706429202 (mod 38654705664), clock 32, endpoint 514739099 + 3486784401 z. -/
def route1398 : Chain :=
  ⟨⟨5706429202, 38654705664⟩, 32, [], 32⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5706429202 38654705664 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 309630 (mod 2097152): B = 5707111186 (mod 38654705664), clock 32, endpoint 19066691 + 129140163 z. -/
def route1399 : Chain :=
  ⟨⟨5707111186, 38654705664⟩, 32, [], 32⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5707111186 38654705664 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 309817 (mod 2097152): B = 5710557970 (mod 38654705664), clock 32, endpoint 515111528 + 3486784401 z. -/
def route1400 : Chain :=
  ⟨⟨5710557970, 38654705664⟩, 32, [], 32⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5710557970 38654705664 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 310060 (mod 2097152): B = 5715036946 (mod 38654705664), clock 32, endpoint 19093169 + 129140163 z. -/
def route1401 : Chain :=
  ⟨⟨5715036946, 38654705664⟩, 32, [], 32⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5715036946 38654705664 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 310355 (mod 2097152): B = 5720474386 (mod 38654705664), clock 32, endpoint 172002008 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨5720474386, 38654705664⟩, 32, [], 32⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5720474386 38654705664 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 310451 (mod 2097152): B = 5722243858 (mod 38654705664), clock 32, endpoint 516165635 + 3486784401 z. -/
def route1403 : Chain :=
  ⟨⟨5722243858, 38654705664⟩, 32, [], 32⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5722243858 38654705664 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 310677 (mod 2097152): B = 5726409490 (mod 38654705664), clock 32, endpoint 57393488 + 387420489 z. -/
def route1404 : Chain :=
  ⟨⟨5726409490, 38654705664⟩, 32, [], 32⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5726409490 38654705664 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 310753 (mod 2097152): B = 5727810322 (mod 38654705664), clock 32, endpoint 57407528 + 387420489 z. -/
def route1405 : Chain :=
  ⟨⟨5727810322, 38654705664⟩, 32, [], 32⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5727810322 38654705664 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 311440 (mod 2097152): B = 5740473106 (mod 38654705664), clock 32, endpoint 1553429927 + 10460353203 z. -/
def route1406 : Chain :=
  ⟨⟨5740473106, 38654705664⟩, 32, [], 32⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5740473106 38654705664 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 311830 (mod 2097152): B = 5747661586 (mod 38654705664), clock 32, endpoint 57606491 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨5747661586, 38654705664⟩, 32, [], 32⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5747661586 38654705664 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 311926 (mod 2097152): B = 5749431058 (mod 38654705664), clock 32, endpoint 6402692 + 43046721 z. -/
def route1408 : Chain :=
  ⟨⟨5749431058, 38654705664⟩, 32, [], 32⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5749431058 38654705664 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 312067 (mod 2097152): B = 5752029970 (mod 38654705664), clock 32, endpoint 172950815 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨5752029970, 38654705664⟩, 32, [], 32⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5752029970 38654705664 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 312408 (mod 2097152): B = 5758315282 (mod 38654705664), clock 32, endpoint 57713267 + 387420489 z. -/
def route1410 : Chain :=
  ⟨⟨5758315282, 38654705664⟩, 32, [], 32⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5758315282 38654705664 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 312561 (mod 2097152): B = 5761135378 (mod 38654705664), clock 32, endpoint 173224595 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨5761135378, 38654705664⟩, 32, [], 32⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5761135378 38654705664 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 312821 (mod 2097152): B = 5765927698 (mod 38654705664), clock 32, endpoint 19263188 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨5765927698, 38654705664⟩, 32, [], 32⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5765927698 38654705664 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 313064 (mod 2097152): B = 5770406674 (mod 38654705664), clock 32, endpoint 173503361 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨5770406674, 38654705664⟩, 32, [], 32⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5770406674 38654705664 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 313305 (mod 2097152): B = 5774848786 (mod 38654705664), clock 32, endpoint 520910777 + 3486784401 z. -/
def route1414 : Chain :=
  ⟨⟨5774848786, 38654705664⟩, 32, [], 32⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5774848786 38654705664 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 313692 (mod 2097152): B = 5781981970 (mod 38654705664), clock 32, endpoint 521554214 + 3486784401 z. -/
def route1415 : Chain :=
  ⟨⟨5781981970, 38654705664⟩, 32, [], 32⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5781981970 38654705664 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 313850 (mod 2097152): B = 5784894226 (mod 38654705664), clock 32, endpoint 57979658 + 387420489 z. -/
def route1416 : Chain :=
  ⟨⟨5784894226, 38654705664⟩, 32, [], 32⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5784894226 38654705664 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 314351 (mod 2097152): B = 5794128658 (mod 38654705664), clock 32, endpoint 174216629 + 1162261467 z. -/
def route1417 : Chain :=
  ⟨⟨5794128658, 38654705664⟩, 32, [], 32⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794128658 38654705664 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 314408 (mod 2097152): B = 5795179282 (mod 38654705664), clock 32, endpoint 174248219 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨5795179282, 38654705664⟩, 32, [], 32⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5795179282 38654705664 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 314920 (mod 2097152): B = 5804616466 (mod 38654705664), clock 32, endpoint 58177325 + 387420489 z. -/
def route1419 : Chain :=
  ⟨⟨5804616466, 38654705664⟩, 32, [], 32⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804616466 38654705664 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 315721 (mod 2097152): B = 5819380498 (mod 38654705664), clock 32, endpoint 174975896 + 1162261467 z. -/
def route1420 : Chain :=
  ⟨⟨5819380498, 38654705664⟩, 32, [], 32⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5819380498 38654705664 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 315756 (mod 2097152): B = 5820025618 (mod 38654705664), clock 32, endpoint 58331765 + 387420489 z. -/
def route1421 : Chain :=
  ⟨⟨5820025618, 38654705664⟩, 32, [], 32⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5820025618 38654705664 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 315832 (mod 2097152): B = 5821426450 (mod 38654705664), clock 32, endpoint 58345805 + 387420489 z. -/
def route1422 : Chain :=
  ⟨⟨5821426450, 38654705664⟩, 32, [], 32⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5821426450 38654705664 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 315990 (mod 2097152): B = 5824338706 (mod 38654705664), clock 32, endpoint 175124978 + 1162261467 z. -/
def route1423 : Chain :=
  ⟨⟨5824338706, 38654705664⟩, 32, [], 32⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824338706 38654705664 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 316461 (mod 2097152): B = 5833020178 (mod 38654705664), clock 32, endpoint 58462004 + 387420489 z. -/
def route1424 : Chain :=
  ⟨⟨5833020178, 38654705664⟩, 32, [], 32⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5833020178 38654705664 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 316823 (mod 2097152): B = 5839692562 (mod 38654705664), clock 32, endpoint 175586636 + 1162261467 z. -/
def route1425 : Chain :=
  ⟨⟨5839692562, 38654705664⟩, 32, [], 32⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5839692562 38654705664 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 317072 (mod 2097152): B = 5844282130 (mod 38654705664), clock 32, endpoint 175724633 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨5844282130, 38654705664⟩, 32, [], 32⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5844282130 38654705664 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 317574 (mod 2097152): B = 5853534994 (mod 38654705664), clock 32, endpoint 528008537 + 3486784401 z. -/
def route1427 : Chain :=
  ⟨⟨5853534994, 38654705664⟩, 32, [], 32⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5853534994 38654705664 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 317622 (mod 2097152): B = 5854419730 (mod 38654705664), clock 32, endpoint 58676483 + 387420489 z. -/
def route1428 : Chain :=
  ⟨⟨5854419730, 38654705664⟩, 32, [], 32⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5854419730 38654705664 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 317733 (mod 2097152): B = 5856465682 (mod 38654705664), clock 32, endpoint 528272894 + 3486784401 z. -/
def route1429 : Chain :=
  ⟨⟨5856465682, 38654705664⟩, 32, [], 32⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5856465682 38654705664 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 318134 (mod 2097152): B = 5863856914 (mod 38654705664), clock 32, endpoint 176313206 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨5863856914, 38654705664⟩, 32, [], 32⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5863856914 38654705664 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 318228 (mod 2097152): B = 5865589522 (mod 38654705664), clock 32, endpoint 6532049 + 43046721 z. -/
def route1431 : Chain :=
  ⟨⟨5865589522, 38654705664⟩, 32, [], 32⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5865589522 38654705664 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 318385 (mod 2097152): B = 5868483346 (mod 38654705664), clock 32, endpoint 176452310 + 1162261467 z. -/
def route1432 : Chain :=
  ⟨⟨5868483346, 38654705664⟩, 32, [], 32⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5868483346 38654705664 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 319076 (mod 2097152): B = 5881219858 (mod 38654705664), clock 32, endpoint 6549455 + 43046721 z. -/
def route1433 : Chain :=
  ⟨⟨5881219858, 38654705664⟩, 32, [], 32⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881219858 38654705664 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 319857 (mod 2097152): B = 5895615250 (mod 38654705664), clock 32, endpoint 177268106 + 1162261467 z. -/
def route1434 : Chain :=
  ⟨⟨5895615250, 38654705664⟩, 32, [], 32⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5895615250 38654705664 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 320056 (mod 2097152): B = 5899283218 (mod 38654705664), clock 32, endpoint 59126132 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨5899283218, 38654705664⟩, 32, [], 32⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5899283218 38654705664 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 320096 (mod 2097152): B = 5900020498 (mod 38654705664), clock 32, endpoint 59133521 + 387420489 z. -/
def route1436 : Chain :=
  ⟨⟨5900020498, 38654705664⟩, 32, [], 32⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5900020498 38654705664 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 320097 (mod 2097152): B = 5900038930 (mod 38654705664), clock 32, endpoint 177401117 + 1162261467 z. -/
def route1437 : Chain :=
  ⟨⟨5900038930, 38654705664⟩, 32, [], 32⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5900038930 38654705664 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 320161 (mod 2097152): B = 5901218578 (mod 38654705664), clock 32, endpoint 19715177 + 129140163 z. -/
def route1438 : Chain :=
  ⟨⟨5901218578, 38654705664⟩, 32, [], 32⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5901218578 38654705664 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 320646 (mod 2097152): B = 5910158098 (mod 38654705664), clock 32, endpoint 177705377 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨5910158098, 38654705664⟩, 32, [], 32⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5910158098 38654705664 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 320794 (mod 2097152): B = 5912886034 (mod 38654705664), clock 32, endpoint 19754156 + 129140163 z. -/
def route1440 : Chain :=
  ⟨⟨5912886034, 38654705664⟩, 32, [], 32⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5912886034 38654705664 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 320911 (mod 2097152): B = 5915042578 (mod 38654705664), clock 32, endpoint 59284082 + 387420489 z. -/
def route1441 : Chain :=
  ⟨⟨5915042578, 38654705664⟩, 32, [], 32⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5915042578 38654705664 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 320952 (mod 2097152): B = 5915798290 (mod 38654705664), clock 32, endpoint 177874967 + 1162261467 z. -/
def route1442 : Chain :=
  ⟨⟨5915798290, 38654705664⟩, 32, [], 32⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5915798290 38654705664 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 321079 (mod 2097152): B = 5918139154 (mod 38654705664), clock 32, endpoint 19771706 + 129140163 z. -/
def route1443 : Chain :=
  ⟨⟨5918139154, 38654705664⟩, 32, [], 32⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5918139154 38654705664 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 321238 (mod 2097152): B = 5921069842 (mod 38654705664), clock 32, endpoint 59344490 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨5921069842, 38654705664⟩, 32, [], 32⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5921069842 38654705664 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 321424 (mod 2097152): B = 5924498194 (mod 38654705664), clock 32, endpoint 59378852 + 387420489 z. -/
def route1445 : Chain :=
  ⟨⟨5924498194, 38654705664⟩, 32, [], 32⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5924498194 38654705664 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 322124 (mod 2097152): B = 5937400594 (mod 38654705664), clock 32, endpoint 19836056 + 129140163 z. -/
def route1446 : Chain :=
  ⟨⟨5937400594, 38654705664⟩, 32, [], 32⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5937400594 38654705664 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 322172 (mod 2097152): B = 5938285330 (mod 38654705664), clock 32, endpoint 178551101 + 1162261467 z. -/
def route1447 : Chain :=
  ⟨⟨5938285330, 38654705664⟩, 32, [], 32⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5938285330 38654705664 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 322400 (mod 2097152): B = 5942487826 (mod 38654705664), clock 32, endpoint 178677461 + 1162261467 z. -/
def route1448 : Chain :=
  ⟨⟨5942487826, 38654705664⟩, 32, [], 32⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5942487826 38654705664 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 322552 (mod 2097152): B = 5945289490 (mod 38654705664), clock 32, endpoint 178761701 + 1162261467 z. -/
def route1449 : Chain :=
  ⟨⟨5945289490, 38654705664⟩, 32, [], 32⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945289490 38654705664 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 322817 (mod 2097152): B = 5950173970 (mod 38654705664), clock 32, endpoint 59636189 + 387420489 z. -/
def route1450 : Chain :=
  ⟨⟨5950173970, 38654705664⟩, 32, [], 32⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5950173970 38654705664 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 323064 (mod 2097152): B = 5954726674 (mod 38654705664), clock 32, endpoint 59681819 + 387420489 z. -/
def route1451 : Chain :=
  ⟨⟨5954726674, 38654705664⟩, 32, [], 32⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954726674 38654705664 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 323763 (mod 2097152): B = 5967610642 (mod 38654705664), clock 32, endpoint 538298543 + 3486784401 z. -/
def route1452 : Chain :=
  ⟨⟨5967610642, 38654705664⟩, 32, [], 32⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5967610642 38654705664 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 323862 (mod 2097152): B = 5969435410 (mod 38654705664), clock 32, endpoint 59829239 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨5969435410, 38654705664⟩, 32, [], 32⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5969435410 38654705664 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 324150 (mod 2097152): B = 5974743826 (mod 38654705664), clock 32, endpoint 179647328 + 1162261467 z. -/
def route1454 : Chain :=
  ⟨⟨5974743826, 38654705664⟩, 32, [], 32⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5974743826 38654705664 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 324207 (mod 2097152): B = 5975794450 (mod 38654705664), clock 32, endpoint 179678918 + 1162261467 z. -/
def route1455 : Chain :=
  ⟨⟨5975794450, 38654705664⟩, 32, [], 32⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5975794450 38654705664 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 324225 (mod 2097152): B = 5976126226 (mod 38654705664), clock 32, endpoint 59896298 + 387420489 z. -/
def route1456 : Chain :=
  ⟨⟨5976126226, 38654705664⟩, 32, [], 32⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5976126226 38654705664 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 324461 (mod 2097152): B = 5980476178 (mod 38654705664), clock 32, endpoint 19979966 + 129140163 z. -/
def route1457 : Chain :=
  ⟨⟨5980476178, 38654705664⟩, 32, [], 32⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5980476178 38654705664 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 324885 (mod 2097152): B = 5988291346 (mod 38654705664), clock 32, endpoint 20006075 + 129140163 z. -/
def route1458 : Chain :=
  ⟨⟨5988291346, 38654705664⟩, 32, [], 32⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5988291346 38654705664 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 325037 (mod 2097152): B = 5991093010 (mod 38654705664), clock 32, endpoint 20015435 + 129140163 z. -/
def route1459 : Chain :=
  ⟨⟨5991093010, 38654705664⟩, 32, [], 32⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5991093010 38654705664 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 325208 (mod 2097152): B = 5994244882 (mod 38654705664), clock 32, endpoint 20025965 + 129140163 z. -/
def route1460 : Chain :=
  ⟨⟨5994244882, 38654705664⟩, 32, [], 32⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5994244882 38654705664 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 325252 (mod 2097152): B = 5995055890 (mod 38654705664), clock 32, endpoint 180258068 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨5995055890, 38654705664⟩, 32, [], 32⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995055890 38654705664 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 325353 (mod 2097152): B = 5996917522 (mod 38654705664), clock 32, endpoint 540942122 + 3486784401 z. -/
def route1462 : Chain :=
  ⟨⟨5996917522, 38654705664⟩, 32, [], 32⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5996917522 38654705664 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 325886 (mod 2097152): B = 6006741778 (mod 38654705664), clock 32, endpoint 20067716 + 129140163 z. -/
def route1463 : Chain :=
  ⟨⟨6006741778, 38654705664⟩, 32, [], 32⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006741778 38654705664 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 326073 (mod 2097152): B = 6010188562 (mod 38654705664), clock 32, endpoint 180713072 + 1162261467 z. -/
def route1464 : Chain :=
  ⟨⟨6010188562, 38654705664⟩, 32, [], 32⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6010188562 38654705664 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 326168 (mod 2097152): B = 6011939602 (mod 38654705664), clock 32, endpoint 180765722 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨6011939602, 38654705664⟩, 32, [], 32⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6011939602 38654705664 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 326472 (mod 2097152): B = 6017542930 (mod 38654705664), clock 32, endpoint 180934202 + 1162261467 z. -/
def route1466 : Chain :=
  ⟨⟨6017542930, 38654705664⟩, 32, [], 32⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6017542930 38654705664 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 326536 (mod 2097152): B = 6018722578 (mod 38654705664), clock 32, endpoint 180969671 + 1162261467 z. -/
def route1467 : Chain :=
  ⟨⟨6018722578, 38654705664⟩, 32, [], 32⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6018722578 38654705664 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 326737 (mod 2097152): B = 6022427410 (mod 38654705664), clock 32, endpoint 60360356 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨6022427410, 38654705664⟩, 32, [], 32⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6022427410 38654705664 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 326835 (mod 2097152): B = 6024233746 (mod 38654705664), clock 32, endpoint 1630218413 + 10460353203 z. -/
def route1469 : Chain :=
  ⟨⟨6024233746, 38654705664⟩, 32, [], 32⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6024233746 38654705664 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 326908 (mod 2097152): B = 6025579282 (mod 38654705664), clock 32, endpoint 60391946 + 387420489 z. -/
def route1470 : Chain :=
  ⟨⟨6025579282, 38654705664⟩, 32, [], 32⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6025579282 38654705664 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 327481 (mod 2097152): B = 6036140818 (mod 38654705664), clock 32, endpoint 181493399 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨6036140818, 38654705664⟩, 32, [], 32⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6036140818 38654705664 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 327811 (mod 2097152): B = 6042223378 (mod 38654705664), clock 32, endpoint 181676288 + 1162261467 z. -/
def route1472 : Chain :=
  ⟨⟨6042223378, 38654705664⟩, 32, [], 32⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6042223378 38654705664 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 327975 (mod 2097152): B = 6045246226 (mod 38654705664), clock 32, endpoint 181767179 + 1162261467 z. -/
def route1473 : Chain :=
  ⟨⟨6045246226, 38654705664⟩, 32, [], 32⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6045246226 38654705664 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 327989 (mod 2097152): B = 6045504274 (mod 38654705664), clock 32, endpoint 181774937 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨6045504274, 38654705664⟩, 32, [], 32⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6045504274 38654705664 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 327991 (mod 2097152): B = 6045541138 (mod 38654705664), clock 32, endpoint 60592016 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨6045541138, 38654705664⟩, 32, [], 32⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6045541138 38654705664 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 328070 (mod 2097152): B = 6046997266 (mod 38654705664), clock 32, endpoint 181819829 + 1162261467 z. -/
def route1476 : Chain :=
  ⟨⟨6046997266, 38654705664⟩, 32, [], 32⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6046997266 38654705664 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 328077 (mod 2097152): B = 6047126290 (mod 38654705664), clock 32, endpoint 20202635 + 129140163 z. -/
def route1477 : Chain :=
  ⟨⟨6047126290, 38654705664⟩, 32, [], 32⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6047126290 38654705664 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 328183 (mod 2097152): B = 6049080082 (mod 38654705664), clock 32, endpoint 60627485 + 387420489 z. -/
def route1478 : Chain :=
  ⟨⟨6049080082, 38654705664⟩, 32, [], 32⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049080082 38654705664 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 328184 (mod 2097152): B = 6049098514 (mod 38654705664), clock 32, endpoint 181883009 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨6049098514, 38654705664⟩, 32, [], 32⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049098514 38654705664 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 328214 (mod 2097152): B = 6049651474 (mod 38654705664), clock 32, endpoint 6737024 + 43046721 z. -/
def route1480 : Chain :=
  ⟨⟨6049651474, 38654705664⟩, 32, [], 32⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049651474 38654705664 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 328241 (mod 2097152): B = 6050149138 (mod 38654705664), clock 32, endpoint 181914599 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨6050149138, 38654705664⟩, 32, [], 32⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6050149138 38654705664 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 328392 (mod 2097152): B = 6052932370 (mod 38654705664), clock 32, endpoint 60666095 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨6052932370, 38654705664⟩, 32, [], 32⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6052932370 38654705664 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 328494 (mod 2097152): B = 6054812434 (mod 38654705664), clock 32, endpoint 60684938 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨6054812434, 38654705664⟩, 32, [], 32⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6054812434 38654705664 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 328564 (mod 2097152): B = 6056102674 (mod 38654705664), clock 32, endpoint 182093609 + 1162261467 z. -/
def route1484 : Chain :=
  ⟨⟨6056102674, 38654705664⟩, 32, [], 32⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6056102674 38654705664 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 328995 (mod 2097152): B = 6064046866 (mod 38654705664), clock 32, endpoint 20259164 + 129140163 z. -/
def route1485 : Chain :=
  ⟨⟨6064046866, 38654705664⟩, 32, [], 32⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6064046866 38654705664 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 329103 (mod 2097152): B = 6066037522 (mod 38654705664), clock 32, endpoint 20265815 + 129140163 z. -/
def route1486 : Chain :=
  ⟨⟨6066037522, 38654705664⟩, 32, [], 32⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6066037522 38654705664 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 329143 (mod 2097152): B = 6066774802 (mod 38654705664), clock 32, endpoint 182414495 + 1162261467 z. -/
def route1487 : Chain :=
  ⟨⟨6066774802, 38654705664⟩, 32, [], 32⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6066774802 38654705664 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 329527 (mod 2097152): B = 6073852690 (mod 38654705664), clock 32, endpoint 20291924 + 129140163 z. -/
def route1488 : Chain :=
  ⟨⟨6073852690, 38654705664⟩, 32, [], 32⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6073852690 38654705664 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 329721 (mod 2097152): B = 6077428498 (mod 38654705664), clock 32, endpoint 548204483 + 3486784401 z. -/
def route1489 : Chain :=
  ⟨⟨6077428498, 38654705664⟩, 32, [], 32⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6077428498 38654705664 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 330102 (mod 2097152): B = 6084451090 (mod 38654705664), clock 32, endpoint 6775778 + 43046721 z. -/
def route1490 : Chain :=
  ⟨⟨6084451090, 38654705664⟩, 32, [], 32⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6084451090 38654705664 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 330366 (mod 2097152): B = 6089317138 (mod 38654705664), clock 32, endpoint 61030766 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨6089317138, 38654705664⟩, 32, [], 32⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6089317138 38654705664 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 330488 (mod 2097152): B = 6091565842 (mod 38654705664), clock 32, endpoint 549479720 + 3486784401 z. -/
def route1492 : Chain :=
  ⟨⟨6091565842, 38654705664⟩, 32, [], 32⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6091565842 38654705664 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 331450 (mod 2097152): B = 6109297426 (mod 38654705664), clock 32, endpoint 755939 + 4782969 z. -/
def route1493 : Chain :=
  ⟨⟨6109297426, 38654705664⟩, 32, [], 32⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109297426 38654705664 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 331496 (mod 2097152): B = 6110145298 (mod 38654705664), clock 32, endpoint 183718550 + 1162261467 z. -/
def route1494 : Chain :=
  ⟨⟨6110145298, 38654705664⟩, 32, [], 32⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6110145298 38654705664 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 331531 (mod 2097152): B = 6110790418 (mod 38654705664), clock 32, endpoint 61245983 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨6110790418, 38654705664⟩, 32, [], 32⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6110790418 38654705664 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 331791 (mod 2097152): B = 6115582738 (mod 38654705664), clock 32, endpoint 61294016 + 387420489 z. -/
def route1496 : Chain :=
  ⟨⟨6115582738, 38654705664⟩, 32, [], 32⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6115582738 38654705664 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 331932 (mod 2097152): B = 6118181650 (mod 38654705664), clock 32, endpoint 61320062 + 387420489 z. -/
def route1497 : Chain :=
  ⟨⟨6118181650, 38654705664⟩, 32, [], 32⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6118181650 38654705664 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 332112 (mod 2097152): B = 6121499410 (mod 38654705664), clock 32, endpoint 552179828 + 3486784401 z. -/
def route1498 : Chain :=
  ⟨⟨6121499410, 38654705664⟩, 32, [], 32⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6121499410 38654705664 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 332408 (mod 2097152): B = 6126955282 (mod 38654705664), clock 32, endpoint 184223990 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨6126955282, 38654705664⟩, 32, [], 32⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6126955282 38654705664 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 332677 (mod 2097152): B = 6131913490 (mod 38654705664), clock 32, endpoint 4978072910 + 31381059609 z. -/
def route1500 : Chain :=
  ⟨⟨6131913490, 38654705664⟩, 32, [], 32⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6131913490 38654705664 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 333025 (mod 2097152): B = 6138327826 (mod 38654705664), clock 32, endpoint 184565936 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨6138327826, 38654705664⟩, 32, [], 32⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6138327826 38654705664 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 333200 (mod 2097152): B = 6141553426 (mod 38654705664), clock 32, endpoint 20518103 + 129140163 z. -/
def route1502 : Chain :=
  ⟨⟨6141553426, 38654705664⟩, 32, [], 32⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6141553426 38654705664 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 333694 (mod 2097152): B = 6150658834 (mod 38654705664), clock 32, endpoint 20548523 + 129140163 z. -/
def route1503 : Chain :=
  ⟨⟨6150658834, 38654705664⟩, 32, [], 32⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6150658834 38654705664 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 333882 (mod 2097152): B = 6154124050 (mod 38654705664), clock 32, endpoint 6853367 + 43046721 z. -/
def route1504 : Chain :=
  ⟨⟨6154124050, 38654705664⟩, 32, [], 32⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6154124050 38654705664 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 334281 (mod 2097152): B = 6161478418 (mod 38654705664), clock 32, endpoint 185262023 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨6161478418, 38654705664⟩, 32, [], 32⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6161478418 38654705664 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 334324 (mod 2097152): B = 6162270994 (mod 38654705664), clock 32, endpoint 61761953 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨6162270994, 38654705664⟩, 32, [], 32⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6162270994 38654705664 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 334672 (mod 2097152): B = 6168685330 (mod 38654705664), clock 32, endpoint 61826240 + 387420489 z. -/
def route1507 : Chain :=
  ⟨⟨6168685330, 38654705664⟩, 32, [], 32⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6168685330 38654705664 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 335144 (mod 2097152): B = 6177385234 (mod 38654705664), clock 32, endpoint 557220917 + 3486784401 z. -/
def route1508 : Chain :=
  ⟨⟨6177385234, 38654705664⟩, 32, [], 32⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177385234 38654705664 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 335689 (mod 2097152): B = 6187430674 (mod 38654705664), clock 32, endpoint 186042350 + 1162261467 z. -/
def route1509 : Chain :=
  ⟨⟨6187430674, 38654705664⟩, 32, [], 32⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6187430674 38654705664 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 335943 (mod 2097152): B = 6192112402 (mod 38654705664), clock 32, endpoint 186183119 + 1162261467 z. -/
def route1510 : Chain :=
  ⟨⟨6192112402, 38654705664⟩, 32, [], 32⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6192112402 38654705664 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 336156 (mod 2097152): B = 6196038418 (mod 38654705664), clock 32, endpoint 62100389 + 387420489 z. -/
def route1511 : Chain :=
  ⟨⟨6196038418, 38654705664⟩, 32, [], 32⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6196038418 38654705664 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 336916 (mod 2097152): B = 6210046738 (mod 38654705664), clock 32, endpoint 62240789 + 387420489 z. -/
def route1512 : Chain :=
  ⟨⟨6210046738, 38654705664⟩, 32, [], 32⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6210046738 38654705664 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 337076 (mod 2097152): B = 6212995858 (mod 38654705664), clock 32, endpoint 20756783 + 129140163 z. -/
def route1513 : Chain :=
  ⟨⟨6212995858, 38654705664⟩, 32, [], 32⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6212995858 38654705664 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 337224 (mod 2097152): B = 6215723794 (mod 38654705664), clock 32, endpoint 560679185 + 3486784401 z. -/
def route1514 : Chain :=
  ⟨⟨6215723794, 38654705664⟩, 32, [], 32⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215723794 38654705664 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 337240 (mod 2097152): B = 6216018706 (mod 38654705664), clock 32, endpoint 186901931 + 1162261467 z. -/
def route1515 : Chain :=
  ⟨⟨6216018706, 38654705664⟩, 32, [], 32⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216018706 38654705664 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 337272 (mod 2097152): B = 6216608530 (mod 38654705664), clock 32, endpoint 20768852 + 129140163 z. -/
def route1516 : Chain :=
  ⟨⟨6216608530, 38654705664⟩, 32, [], 32⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216608530 38654705664 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 337313 (mod 2097152): B = 6217364242 (mod 38654705664), clock 32, endpoint 62314130 + 387420489 z. -/
def route1517 : Chain :=
  ⟨⟨6217364242, 38654705664⟩, 32, [], 32⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6217364242 38654705664 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 337583 (mod 2097152): B = 6222340882 (mod 38654705664), clock 32, endpoint 62364008 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨6222340882, 38654705664⟩, 32, [], 32⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6222340882 38654705664 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 337652 (mod 2097152): B = 6223612690 (mod 38654705664), clock 32, endpoint 20792252 + 129140163 z. -/
def route1519 : Chain :=
  ⟨⟨6223612690, 38654705664⟩, 32, [], 32⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6223612690 38654705664 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 337840 (mod 2097152): B = 6227077906 (mod 38654705664), clock 32, endpoint 6934610 + 43046721 z. -/
def route1520 : Chain :=
  ⟨⟨6227077906, 38654705664⟩, 32, [], 32⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227077906 38654705664 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 338573 (mod 2097152): B = 6240588562 (mod 38654705664), clock 32, endpoint 62546897 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨6240588562, 38654705664⟩, 32, [], 32⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6240588562 38654705664 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 339064 (mod 2097152): B = 6249638674 (mod 38654705664), clock 32, endpoint 563738420 + 3486784401 z. -/
def route1522 : Chain :=
  ⟨⟨6249638674, 38654705664⟩, 32, [], 32⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6249638674 38654705664 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 339618 (mod 2097152): B = 6259850002 (mod 38654705664), clock 32, endpoint 62739947 + 387420489 z. -/
def route1523 : Chain :=
  ⟨⟨6259850002, 38654705664⟩, 32, [], 32⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6259850002 38654705664 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 340057 (mod 2097152): B = 6267941650 (mod 38654705664), clock 32, endpoint 62821046 + 387420489 z. -/
def route1524 : Chain :=
  ⟨⟨6267941650, 38654705664⟩, 32, [], 32⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6267941650 38654705664 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 340513 (mod 2097152): B = 6276346642 (mod 38654705664), clock 32, endpoint 62905286 + 387420489 z. -/
def route1525 : Chain :=
  ⟨⟨6276346642, 38654705664⟩, 32, [], 32⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6276346642 38654705664 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 340606 (mod 2097152): B = 6278060818 (mod 38654705664), clock 32, endpoint 62922467 + 387420489 z. -/
def route1526 : Chain :=
  ⟨⟨6278060818, 38654705664⟩, 32, [], 32⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6278060818 38654705664 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 341084 (mod 2097152): B = 6286871314 (mod 38654705664), clock 32, endpoint 189032312 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨6286871314, 38654705664⟩, 32, [], 32⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6286871314 38654705664 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 341125 (mod 2097152): B = 6287627026 (mod 38654705664), clock 32, endpoint 567165098 + 3486784401 z. -/
def route1528 : Chain :=
  ⟨⟨6287627026, 38654705664⟩, 32, [], 32⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6287627026 38654705664 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 341268 (mod 2097152): B = 6290262802 (mod 38654705664), clock 32, endpoint 21014921 + 129140163 z. -/
def route1529 : Chain :=
  ⟨⟨6290262802, 38654705664⟩, 32, [], 32⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290262802 38654705664 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 341728 (mod 2097152): B = 6298741522 (mod 38654705664), clock 32, endpoint 568167662 + 3486784401 z. -/
def route1530 : Chain :=
  ⟨⟨6298741522, 38654705664⟩, 32, [], 32⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6298741522 38654705664 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 342076 (mod 2097152): B = 6305155858 (mod 38654705664), clock 32, endpoint 189582086 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨6305155858, 38654705664⟩, 32, [], 32⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6305155858 38654705664 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 342248 (mod 2097152): B = 6308326162 (mod 38654705664), clock 32, endpoint 569032229 + 3486784401 z. -/
def route1532 : Chain :=
  ⟨⟨6308326162, 38654705664⟩, 32, [], 32⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6308326162 38654705664 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 342380 (mod 2097152): B = 6310759186 (mod 38654705664), clock 32, endpoint 189750566 + 1162261467 z. -/
def route1533 : Chain :=
  ⟨⟨6310759186, 38654705664⟩, 32, [], 32⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6310759186 38654705664 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 342552 (mod 2097152): B = 6313929490 (mod 38654705664), clock 32, endpoint 569537669 + 3486784401 z. -/
def route1534 : Chain :=
  ⟨⟨6313929490, 38654705664⟩, 32, [], 32⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6313929490 38654705664 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 343092 (mod 2097152): B = 6323882770 (mod 38654705664), clock 32, endpoint 21127241 + 129140163 z. -/
def route1535 : Chain :=
  ⟨⟨6323882770, 38654705664⟩, 32, [], 32⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6323882770 38654705664 :=
  path (face J) hinv route1535 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow5Depth21A
