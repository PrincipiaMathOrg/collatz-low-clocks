import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 23 Z: 1124 of 43624 merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 22 merged classes were formalized separately
(UnifiedMergedRow4Depth22 n-915f185485 and earlier batches);
these are the minimal equal-clock merged classes at depth 23,
excluding largest subclasses:
n = 8171718, 8171785, 8171808, 8171909, 8172163, 8172165, 8172921, 8173114, 8173484, 8173653, 8173995, 8174369, 8175406, 8175924, 8176389, 8176467, 8176657, 8176666, 8176791, 8177198, 8177450, 8177651, 8177692, 8177986, 8178465, 8178746, 8178844, 8178889, 8178898, 8178961, 8179066, 8179340, 8179365, 8179378, 8179501, 8179530, 8179581, 8179796, 8179805, 8180019, 8180058, 8180209, 8180308, 8180486, 8180574, 8180992, 8181186, 8181196, 8181234, 8181443, 8181918, 8182075, 8182184, 8182417, 8182426, 8182717, 8182799, 8183162, 8183183, 8183785, 8183993, 8184286, 8184298, 8184554, 8184580, 8185204, 8185261, 8185314, 8185769, 8185986, 8186426, 8186634, 8186715, 8187351, 8187551, 8187579, 8187588, 8187617, 8187664, 8187741, 8187745, 8187845, 8187883, 8187993, 8188357, 8188596, 8188661, 8188840, 8189573, 8189599, 8189630, 8189652, 8189725, 8189834, 8190010, 8190048, 8190331, 8190361, 8190381, 8190423, 8190960, 8191192, 8191466, 8191686, 8191832, 8192388, 8192507, 8192943, 8193006, 8193234, 8193249, 8193515, 8193703, 8193704, 8194407, 8194475, 8194855, 8195307, 8195438, 8195486, 8195552, 8195680, 8195700, 8195714, 8195849, 8195868, 8195970, 8195986, 8196029, 8196528, 8196653, 8196922, 8196946, 8197050, 8197056, 8197263, 8197625, 8197969, 8198103, 8198121, 8198342, 8198365, 8198631, 8198952, 8199389, 8199602, 8200016, 8200341, 8200690, 8200710, 8200851, 8200857, 8201028, 8201177, 8201188, 8201245, 8201787, 8202755, 8202880, 8202985, 8203079, 8203117, 8203425, 8203449, 8203577, 8203586, 8203610, 8203673, 8203677, 8203762, 8204122, 8204242, 8204664, 8204691, 8204709, 8204843, 8204953, 8205052, 8205317, 8205438, 8205671, 8205861, 8205880, 8206317, 8206331, 8206356, 8206398, 8206546, 8206896, 8207081, 8207134, 8207377, 8207711, 8208132, 8208531, 8208792, 8209012, 8209028, 8209256, 8209342, 8209570, 8209594, 8210089, 8210189, 8210447, 8210549, 8210628, 8210873, 8211270, 8211491, 8212101, 8212215, 8212802, 8212906, 8213095, 8213574, 8213772, 8214062, 8214212, 8214250, 8214394, 8214418, 8214653, 8215031, 8215221, 8215236, 8215335, 8215466, 8215664, 8215814, 8215962, 8216064, 8216472, 8216741, 8216857, 8216963, 8216964, 8216978, 8217619, 8218120, 8218192, 8218415, 8218649, 8218721, 8218987, 8219091, 8219410, 8219433, 8219532, 8219682, 8219941, 8220174, 8220371, 8220431, 8220693, 8220754, 8220803, 8221185, 8221208, 8221816, 8221912, 8222011, 8222315, 8222353, 8222505, 8222581, 8223096, 8223130, 8223464, 8223521, 8223578, 8224607, 8224647, 8224694, 8224723, 8224770, 8224911, 8224949, 8224951, 8225065, 8225119, 8225221, 8225358, 8225405, 8225451, 8225607, 8225793, 8225851, 8226279, 8226656, 8226758, 8226960, 8227216, 8227449, 8227458, 8227676, 8229995, 8230126, 8230150, 8230234, 8230772, 8231001, 8231053, 8231205, 8231469, 8231499, 8231555, 8232261, 8232450, 8232833, 8232882, 8233261, 8233489, 8233710, 8233797, 8234781, 8234807, 8234895, 8234899, 8235426, 8235754, 8235785, 8235807, 8235830, 8235835, 8236031, 8236111, 8236525, 8236735, 8237278, 8237417, 8237843, 8237968, 8238213, 8238313, 8238937, 8239193, 8239258, 8239632, 8239767, 8239907, 8240185, 8240381, 8240383, 8240852, 8240897, 8240928, 8240973, 8241065, 8241120, 8241310, 8241428, 8241943, 8242088, 8242149, 8242453, 8242552, 8242602, 8242792, 8242807, 8243200, 8243361, 8243487, 8243565, 8243573, 8243666, 8244270, 8244350, 8244684, 8244802, 8244828, 8245182, 8245183, 8245391, 8245573, 8245607, 8245865, 8245996, 8246477, 8246771, 8246935, 8246957, 8247011, 8247090, 8247706, 8247744, 8247793, 8247930, 8248110, 8248224, 8248309, 8248499, 8248528, 8248749, 8248825, 8248863, 8248977, 8249294, 8249816, 8249978, 8250575, 8250656, 8250807, 8251135, 8251221, 8251258, 8251477, 8251614, 8251639, 8251791, 8251943, 8252175, 8252916, 8253138, 8253269, 8253281, 8253471, 8253561, 8253713, 8253839, 8254354, 8254425, 8254630, 8254724, 8255054, 8255780, 8256177, 8256575, 8257256, 8257267, 8257370, 8257450, 8257559, 8257764, 8257792, 8258141, 8258286, 8260494, 8260782, 8261565, 8261762, 8261791, 8262603, 8262622, 8262645, 8263211, 8263287, 8263609, 8263686, 8264674, 8264711, 8264863, 8265151, 8265153, 8265488, 8265786, 8266255, 8266436, 8266677, 8266722, 8266939, 8267053, 8267243, 8267323, 8267361, 8267576, 8267589, 8267716, 8267813, 8268189, 8268356, 8268410, 8269101, 8269113, 8269192, 8269518, 8269778, 8269985, 8270001, 8270216, 8270762, 8270778, 8271128, 8271188, 8271226, 8271849, 8271886, 8272067, 8272114, 8272538, 8272554, 8272698, 8272874, 8273044, 8273319, 8274015, 8274315, 8274336, 8274558, 8274801, 8275054, 8275106, 8275177, 8275330, 8275410, 8275586, 8276148, 8276224, 8276269, 8276334, 8276634, 8276879, 8277074, 8277092, 8277317, 8277585, 8277637, 8277719, 8277751, 8278541, 8278601, 8278812, 8278815, 8278838, 8278891, 8279000, 8279465, 8279792, 8279810, 8279936, 8280000, 8280268, 8280467, 8280648, 8280861, 8281023, 8281110, 8281403, 8281408, 8281707, 8282048, 8282087, 8282420, 8282496, 8282770, 8282922, 8283003, 8283027, 8283080, 8283141, 8283240, 8283634, 8283706, 8284121, 8284345, 8284569, 8284717, 8284819, 8284872, 8285305, 8285313, 8285400, 8285505, 8285616, 8286010, 8286541, 8287134, 8287300, 8287681, 8288011, 8288682, 8288733, 8289121, 8289124, 8289338, 8289562, 8289577, 8289619, 8289678, 8290189, 8290261, 8290375, 8290405, 8290544, 8290886, 8290983, 8291014, 8291107, 8291166, 8291266, 8291778, 8291868, 8292462, 8292628, 8292889, 8292994, 8293051, 8293399, 8293471, 8293502, 8293768, 8293802, 8294034, 8294077, 8294647, 8295085, 8295145, 8295604, 8295680, 8296442, 8296549, 8296777, 8297552, 8297880, 8298179, 8298290, 8298328, 8298337, 8298401, 8298859, 8298935, 8299148, 8299186, 8299253, 8299424, 8299439, 8299477, 8299987, 8300074, 8300419, 8301000, 8301366, 8301562, 8301627, 8301665, 8301888, 8301969, 8302670, 8303122, 8303580, 8303656, 8304131, 8304343, 8304527, 8304529, 8304552, 8304974, 8305056, 8305865, 8306200, 8306260, 8306406, 8306576, 8306668, 8306846, 8307119, 8307136, 8307157, 8307297, 8307425, 8307511, 8307777, 8307879, 8308112, 8308161, 8308256, 8308316, 8308498, 8308510, 8308738, 8309095, 8309106, 8309524, 8309562, 8309850, 8309942, 8310087, 8310309, 8310317, 8311171, 8312075, 8312317, 8312426, 8312533, 8312685, 8312763, 8313257, 8313440, 8313610, 8313709, 8313778, 8313990, 8314522, 8314549, 8314663, 8314705, 8314729, 8314805, 8314881, 8314967, 8315071, 8315080, 8315109, 8315422, 8315446, 8315522, 8315660, 8315762, 8316103, 8316305, 8316954, 8317033, 8317374, 8317497, 8317509, 8317711, 8317715, 8317785, 8317825, 8318532, 8318798, 8319068, 8319240, 8319550, 8319903, 8320029, 8320189, 8320247, 8320346, 8320361, 8320397, 8320446, 8320701, 8320926, 8321040, 8321279, 8321471, 8321690, 8321813, 8321925, 8322039, 8322335, 8322639, 8322664, 8322750, 8322792, 8322977, 8323189, 8323257, 8323265, 8323397, 8323419, 8323746, 8323962, 8324014, 8324430, 8324563, 8324781, 8324889, 8325135, 8325727, 8325761, 8325888, 8326491, 8326697, 8326729, 8326885, 8327246, 8327322, 8327470, 8327838, 8327840, 8327934, 8328281, 8328365, 8328477, 8328479, 8328486, 8328512, 8328517, 8328591, 8328642, 8329012, 8329304, 8329391, 8329534, 8329541, 8329886, 8329887, 8330001, 8330115, 8330157, 8330354, 8330402, 8330423, 8330599, 8330609, 8330689, 8330764, 8330950, 8331093, 8331102, 8331103, 8331129, 8331141, 8331154, 8331200, 8331316, 8331745, 8331833, 8332417, 8332532, 8332574, 8332579, 8332824, 8332880, 8332897, 8332914, 8333090, 8333125, 8333156, 8333253, 8333416, 8334308, 8334367, 8334702, 8334890, 8335519, 8335565, 8335682, 8335735, 8335825, 8336132, 8336269, 8336452, 8336507, 8336528, 8336682, 8337028, 8337207, 8337218, 8337643, 8337956, 8337989, 8338686, 8338821, 8339113, 8339241, 8339794, 8339946, 8340110, 8340228, 8340873, 8340946, 8340967, 8341112, 8341181, 8341255, 8341309, 8341551, 8341634, 8341644, 8341658, 8341897, 8342489, 8342755, 8343054, 8343513, 8343521, 8343597, 8343967, 8344327, 8344501, 8344579, 8344767, 8345460, 8346276, 8346583, 8346592, 8346711, 8346820, 8346849, 8346939, 8346994, 8347205, 8347589, 8347828, 8347881, 8348313, 8348994, 8349126, 8349242, 8349252, 8349286, 8349563, 8349717, 8349828, 8350378, 8350470, 8350880, 8351418, 8351600, 8351645, 8351714, 8351730, 8351949, 8352025, 8352110, 8352170, 8352177, 8352427, 8352481, 8352512, 8352519, 8352621, 8352660, 8352702, 8352753, 8353156, 8353383, 8353729, 8353844, 8354152, 8354349, 8354642, 8354670, 8354945, 8354974, 8355081, 8355608, 8355664, 8355801, 8355885, 8356116, 8356168, 8356316, 8356690, 8356702, 8357009, 8357141, 8357384, 8357562, 8357711, 8357771, 8358545, 8358568, 8358625, 8358891, 8359913, 8360211, 8360226, 8360463, 8360872, 8360974, 8361012, 8361262, 8361368, 8362012, 8362577, 8362605, 8362643, 8362657, 8362728, 8362842, 8363092, 8363125, 8363130, 8363206, 8363587, 8363744, 8363923, 8364075, 8364435, 8364494, 8364670, 8364754, 8364789, 8365400, 8365465, 8365549, 8365737, 8365753, 8365852, 8366416, 8366457, 8366866, 8366936, 8367073, 8367895, 8367985, 8368070, 8368208, 8368268, 8368335, 8368453, 8368693, 8368889, 8368965, 8369307, 8369309, 8369428, 8369946, 8369991, 8370033, 8370350, 8370447, 8370474, 8370497, 8370630, 8370777, 8371010, 8371143, 8371234, 8371496, 8371516, 8371592, 8371610, 8371782, 8372168, 8372222, 8372248, 8372505, 8372522, 8372616, 8372814, 8372895, 8373047, 8373147, 8373308, 8373313, 8373415, 8374027, 8374040, 8374493, 8374567, 8375036, 8375046, 8375182, 8375367, 8375519, 8375564, 8375628, 8375640, 8375973, 8376195, 8376295, 8376385, 8376634, 8376671, 8377079, 8377486, 8377868, 8377881, 8377953, 8378017, 8378323, 8378375, 8378394, 8378475, 8378513, 8378527, 8378551, 8378717, 8378962, 8379038, 8379148, 8379349, 8379659, 8379690, 8379720, 8379826, 8380217, 8380267, 8380381, 8380495, 8380738, 8381058, 8381395, 8381458, 8381502, 8381580, 8381618, 8381962, 8382259, 8382394, 8382696, 8382738, 8382810, 8383272, 8383439, 8383585, 8383915, 8383917, 8383948, 8384016, 8384295, 8384320, 8384330, 8384596, 8384634, 8384961, 8385010, 8385055, 8385083, 8385128, 8385550, 8385823, 8385914, 8385967, 8386431, 8386448, 8386462, 8386562, 8386647, 8386714, 8386842, 8386889, 8387343, 8387406, 8387766, 8388114, 8388126, 8388138, 8388475 (mod 8388608).
Arms `B` and `9B-1` meet at equal clock 40, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 43624/8388608 of row parameter,
pairwise disjoint, disjoint from depth <= 22 classes and from mali's
largest paid row-4 class `n = 239 (mod 256)` (excluded largest
subclasses: 52975, 103663, 104687, 155375, 224495, 256751, 261871, 336367, 348399, 371439, 372463, 387567, 394735, 647663, 713199, 767215, 798447, 884207, 889583, 895215, 938735, 1087983, 1100015, 1111279, 1150703, 1276143, 1367535, 1512687, 1513199, 1526511, 1558255, 1592047, 1674223, 1689839, 1717999, 1754863, 1780463, 1781487, 1804527, 1860079, 1896175, 1910511, 2035951, 2041071, 2059503, 2123759, 2164207, 2195183, 2218223, 2231535, 2272495, 2322671, 2367727, 2371823, 2391791, 2414063, 2485999, 2497007, 2547439, 2623983, 2652911, 2808047, 2845423, 2942703, 2959599, 2970863, 3022063, 3025135, 3067375, 3085039, 3123695, 3186927, 3213551, 3264239, 3274991, 3299055, 3340527, 3425775, 3484911, 3534319, 3550447, 3579631, 3641583, 3662319, 3664623, 3744239, 3869167, 3919087, 3999215, 4040431, 4089071, 4142319, 4167407, 4168943, 4171247, 4230383, 4278511, 4295919, 4381167, 4397295, 4487407, 4517359, 4518127, 4588783, 4677359, 4728559, 4740847, 4791535, 4855535, 4935919, 5080815, 5084399, 5097711, 5171695, 5211375, 5312239, 5346031, 5352175, 5365487, 5393135, 5442799, 5450223, 5490415, 5507823, 5626095, 5674223, 5711599, 5717743, 5893871, 5941999, 5968111, 6068719, 6127343, 6141167, 6206703, 6289647, 6318575, 6348527, 6369007, 6412015, 6457071, 6499567, 6626543, 6633711, 6654959, 6739695, 6779119, 6785263, 6826223, 6843631, 6861295, 6940911, 6941167, 6951663, 7035119, 7037423, 7046383, 7093999, 7218415, 7219695, 7245039, 7263471, 7285231, 7326959, 7327983, 7353583, 7373039, 7375087, 7382511, 7399151, 7418351, 7577839, 7674351, 7685871, 7753967, 7812847, 7844335, 7850735, 7907055, 8013551, 8036079, 8055535, 8163567, 8167663, 8316143, 8322799, 8384751). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth23Z
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 8171718 (mod 8388608): B = 75310559506 (mod 77309411328), clock 33, endpoint 3396632825 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨75310559506, 77309411328⟩, 33, [], 33⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75310559506 77309411328 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 8171785 (mod 8388608): B = 75311176978 (mod 77309411328), clock 33, endpoint 1132220225 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨75311176978, 77309411328⟩, 33, [], 33⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75311176978 77309411328 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 8171808 (mod 8388608): B = 75311388946 (mod 77309411328), clock 33, endpoint 10190010701 + 10460353203 z. -/
def route2 : Chain :=
  ⟨⟨75311388946, 77309411328⟩, 33, [], 33⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75311388946 77309411328 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 8171909 (mod 8388608): B = 75312319762 (mod 77309411328), clock 33, endpoint 1132237406 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨75312319762, 77309411328⟩, 33, [], 33⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75312319762 77309411328 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 8172163 (mod 8388608): B = 75314660626 (mod 77309411328), clock 33, endpoint 10190453375 + 10460353203 z. -/
def route4 : Chain :=
  ⟨⟨75314660626, 77309411328⟩, 33, [], 33⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75314660626 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 8172165 (mod 8388608): B = 75314679058 (mod 77309411328), clock 33, endpoint 1132272875 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨75314679058, 77309411328⟩, 33, [], 33⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75314679058 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 8172921 (mod 8388608): B = 75321646354 (mod 77309411328), clock 33, endpoint 10191398579 + 10460353203 z. -/
def route6 : Chain :=
  ⟨⟨75321646354, 77309411328⟩, 33, [], 33⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75321646354 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 8173114 (mod 8388608): B = 75323425042 (mod 77309411328), clock 33, endpoint 30574917740 + 31381059609 z. -/
def route7 : Chain :=
  ⟨⟨75323425042, 77309411328⟩, 33, [], 33⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75323425042 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 8173484 (mod 8388608): B = 75326834962 (mod 77309411328), clock 33, endpoint 10192100624 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨75326834962, 77309411328⟩, 33, [], 33⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75326834962 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 8173653 (mod 8388608): B = 75328392466 (mod 77309411328), clock 33, endpoint 377493014 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨75328392466, 77309411328⟩, 33, [], 33⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75328392466 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 8173995 (mod 8388608): B = 75331544338 (mod 77309411328), clock 33, endpoint 377508809 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨75331544338, 77309411328⟩, 33, [], 33⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75331544338 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 8174369 (mod 8388608): B = 75334991122 (mod 77309411328), clock 33, endpoint 30579612581 + 31381059609 z. -/
def route11 : Chain :=
  ⟨⟨75334991122, 77309411328⟩, 33, [], 33⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75334991122 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 8175406 (mod 8388608): B = 75344548114 (mod 77309411328), clock 33, endpoint 3398165768 + 3486784401 z. -/
def route12 : Chain :=
  ⟨⟨75344548114, 77309411328⟩, 33, [], 33⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75344548114 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 8175924 (mod 8388608): B = 75349322002 (mod 77309411328), clock 33, endpoint 30585429701 + 31381059609 z. -/
def route13 : Chain :=
  ⟨⟨75349322002, 77309411328⟩, 33, [], 33⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75349322002 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 8176389 (mod 8388608): B = 75353607442 (mod 77309411328), clock 33, endpoint 3398574359 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨75353607442, 77309411328⟩, 33, [], 33⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75353607442 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 8176467 (mod 8388608): B = 75354326290 (mod 77309411328), clock 33, endpoint 1132868927 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨75354326290, 77309411328⟩, 33, [], 33⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75354326290 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 8176657 (mod 8388608): B = 75356077330 (mod 77309411328), clock 33, endpoint 1132895252 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨75356077330, 77309411328⟩, 33, [], 33⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75356077330 77309411328 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 8176666 (mod 8388608): B = 75356160274 (mod 77309411328), clock 33, endpoint 3398689496 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨75356160274, 77309411328⟩, 33, [], 33⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75356160274 77309411328 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 8176791 (mod 8388608): B = 75357312274 (mod 77309411328), clock 33, endpoint 3398741453 + 3486784401 z. -/
def route18 : Chain :=
  ⟨⟨75357312274, 77309411328⟩, 33, [], 33⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75357312274 77309411328 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 8177198 (mod 8388608): B = 75361063186 (mod 77309411328), clock 33, endpoint 3398910626 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨75361063186, 77309411328⟩, 33, [], 33⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75361063186 77309411328 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 8177450 (mod 8388608): B = 75363385618 (mod 77309411328), clock 33, endpoint 1133005124 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨75363385618, 77309411328⟩, 33, [], 33⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75363385618 77309411328 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 8177651 (mod 8388608): B = 75365238034 (mod 77309411328), clock 33, endpoint 377677658 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨75365238034, 77309411328⟩, 33, [], 33⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75365238034 77309411328 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 8177692 (mod 8388608): B = 75365615890 (mod 77309411328), clock 33, endpoint 10197347879 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨75365615890, 77309411328⟩, 33, [], 33⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75365615890 77309411328 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 8177986 (mod 8388608): B = 75368325394 (mod 77309411328), clock 33, endpoint 30593143469 + 31381059609 z. -/
def route23 : Chain :=
  ⟨⟨75368325394, 77309411328⟩, 33, [], 33⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75368325394 77309411328 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 8178465 (mod 8388608): B = 75372739858 (mod 77309411328), clock 33, endpoint 10198311788 + 10460353203 z. -/
def route24 : Chain :=
  ⟨⟨75372739858, 77309411328⟩, 33, [], 33⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75372739858 77309411328 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 8178746 (mod 8388608): B = 75375329554 (mod 77309411328), clock 33, endpoint 3399554063 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨75375329554, 77309411328⟩, 33, [], 33⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75375329554 77309411328 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 8178844 (mod 8388608): B = 75376232722 (mod 77309411328), clock 33, endpoint 3399594797 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨75376232722, 77309411328⟩, 33, [], 33⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75376232722 77309411328 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 8178889 (mod 8388608): B = 75376647442 (mod 77309411328), clock 33, endpoint 1133204501 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨75376647442, 77309411328⟩, 33, [], 33⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75376647442 77309411328 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 8178898 (mod 8388608): B = 75376730386 (mod 77309411328), clock 33, endpoint 3399617243 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨75376730386, 77309411328⟩, 33, [], 33⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75376730386 77309411328 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 8178961 (mod 8388608): B = 75377310994 (mod 77309411328), clock 33, endpoint 10198930286 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨75377310994, 77309411328⟩, 33, [], 33⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75377310994 77309411328 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 8179066 (mod 8388608): B = 75378278674 (mod 77309411328), clock 33, endpoint 10199061218 + 10460353203 z. -/
def route30 : Chain :=
  ⟨⟨75378278674, 77309411328⟩, 33, [], 33⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75378278674 77309411328 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 8179340 (mod 8388608): B = 75380803858 (mod 77309411328), clock 33, endpoint 1133266988 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨75380803858, 77309411328⟩, 33, [], 33⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75380803858 77309411328 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 8179365 (mod 8388608): B = 75381034258 (mod 77309411328), clock 33, endpoint 1133270453 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨75381034258, 77309411328⟩, 33, [], 33⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75381034258 77309411328 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8179378 (mod 8388608): B = 75381154066 (mod 77309411328), clock 33, endpoint 1133272253 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨75381154066, 77309411328⟩, 33, [], 33⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75381154066 77309411328 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8179501 (mod 8388608): B = 75382287634 (mod 77309411328), clock 33, endpoint 3399867884 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨75382287634, 77309411328⟩, 33, [], 33⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75382287634 77309411328 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8179530 (mod 8388608): B = 75382554898 (mod 77309411328), clock 33, endpoint 1133293313 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨75382554898, 77309411328⟩, 33, [], 33⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75382554898 77309411328 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8179581 (mod 8388608): B = 75383024914 (mod 77309411328), clock 33, endpoint 377766794 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨75383024914, 77309411328⟩, 33, [], 33⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75383024914 77309411328 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8179796 (mod 8388608): B = 75385006354 (mod 77309411328), clock 33, endpoint 1133330168 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨75385006354, 77309411328⟩, 33, [], 33⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75385006354 77309411328 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8179805 (mod 8388608): B = 75385089298 (mod 77309411328), clock 33, endpoint 3399994244 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨75385089298, 77309411328⟩, 33, [], 33⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75385089298 77309411328 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8180019 (mod 8388608): B = 75387061522 (mod 77309411328), clock 33, endpoint 1133361065 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨75387061522, 77309411328⟩, 33, [], 33⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75387061522 77309411328 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8180058 (mod 8388608): B = 75387420946 (mod 77309411328), clock 33, endpoint 10200298214 + 10460353203 z. -/
def route40 : Chain :=
  ⟨⟨75387420946, 77309411328⟩, 33, [], 33⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75387420946 77309411328 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 8180209 (mod 8388608): B = 75388812562 (mod 77309411328), clock 33, endpoint 1133387390 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨75388812562, 77309411328⟩, 33, [], 33⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75388812562 77309411328 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 8180308 (mod 8388608): B = 75389724946 (mod 77309411328), clock 33, endpoint 91805489606 + 94143178827 z. -/
def route42 : Chain :=
  ⟨⟨75389724946, 77309411328⟩, 33, [], 33⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75389724946 77309411328 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 8180486 (mod 8388608): B = 75391365394 (mod 77309411328), clock 33, endpoint 377808590 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨75391365394, 77309411328⟩, 33, [], 33⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75391365394 77309411328 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 8180574 (mod 8388608): B = 75392176402 (mod 77309411328), clock 33, endpoint 91808474861 + 94143178827 z. -/
def route44 : Chain :=
  ⟨⟨75392176402, 77309411328⟩, 33, [], 33⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75392176402 77309411328 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 8180992 (mod 8388608): B = 75396028690 (mod 77309411328), clock 33, endpoint 10201462886 + 10460353203 z. -/
def route45 : Chain :=
  ⟨⟨75396028690, 77309411328⟩, 33, [], 33⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75396028690 77309411328 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 8181186 (mod 8388608): B = 75397816594 (mod 77309411328), clock 33, endpoint 10201704797 + 10460353203 z. -/
def route46 : Chain :=
  ⟨⟨75397816594, 77309411328⟩, 33, [], 33⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75397816594 77309411328 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 8181196 (mod 8388608): B = 75397908754 (mod 77309411328), clock 33, endpoint 30605151800 + 31381059609 z. -/
def route47 : Chain :=
  ⟨⟨75397908754, 77309411328⟩, 33, [], 33⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75397908754 77309411328 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 8181234 (mod 8388608): B = 75398258962 (mod 77309411328), clock 33, endpoint 30605293955 + 31381059609 z. -/
def route48 : Chain :=
  ⟨⟨75398258962, 77309411328⟩, 33, [], 33⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75398258962 77309411328 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 8181443 (mod 8388608): B = 75400185106 (mod 77309411328), clock 33, endpoint 10202025269 + 10460353203 z. -/
def route49 : Chain :=
  ⟨⟨75400185106, 77309411328⟩, 33, [], 33⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75400185106 77309411328 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 8181918 (mod 8388608): B = 75404562706 (mod 77309411328), clock 33, endpoint 3400872527 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨75404562706, 77309411328⟩, 33, [], 33⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75404562706 77309411328 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 8182075 (mod 8388608): B = 75406009618 (mod 77309411328), clock 33, endpoint 3400937786 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨75406009618, 77309411328⟩, 33, [], 33⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75406009618 77309411328 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 8182184 (mod 8388608): B = 75407014162 (mod 77309411328), clock 33, endpoint 3400983092 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨75407014162, 77309411328⟩, 33, [], 33⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75407014162 77309411328 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8182417 (mod 8388608): B = 75409161490 (mod 77309411328), clock 33, endpoint 3401079941 + 3486784401 z. -/
def route53 : Chain :=
  ⟨⟨75409161490, 77309411328⟩, 33, [], 33⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75409161490 77309411328 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8182426 (mod 8388608): B = 75409244434 (mod 77309411328), clock 33, endpoint 10203251042 + 10460353203 z. -/
def route54 : Chain :=
  ⟨⟨75409244434, 77309411328⟩, 33, [], 33⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75409244434 77309411328 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8182717 (mod 8388608): B = 75411926290 (mod 77309411328), clock 33, endpoint 1133734880 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨75411926290, 77309411328⟩, 33, [], 33⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75411926290 77309411328 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 8182799 (mod 8388608): B = 75412682002 (mod 77309411328), clock 33, endpoint 125971805 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨75412682002, 77309411328⟩, 33, [], 33⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75412682002 77309411328 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 8183162 (mod 8388608): B = 75416027410 (mod 77309411328), clock 33, endpoint 30612506438 + 31381059609 z. -/
def route57 : Chain :=
  ⟨⟨75416027410, 77309411328⟩, 33, [], 33⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75416027410 77309411328 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 8183183 (mod 8388608): B = 75416220946 (mod 77309411328), clock 33, endpoint 3401398334 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨75416220946, 77309411328⟩, 33, [], 33⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75416220946 77309411328 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 8183785 (mod 8388608): B = 75421768978 (mod 77309411328), clock 33, endpoint 3401648561 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨75421768978, 77309411328⟩, 33, [], 33⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75421768978 77309411328 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 8183993 (mod 8388608): B = 75423685906 (mod 77309411328), clock 33, endpoint 30615615137 + 31381059609 z. -/
def route60 : Chain :=
  ⟨⟨75423685906, 77309411328⟩, 33, [], 33⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75423685906 77309411328 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8184286 (mod 8388608): B = 75426386194 (mod 77309411328), clock 33, endpoint 3401856803 + 3486784401 z. -/
def route61 : Chain :=
  ⟨⟨75426386194, 77309411328⟩, 33, [], 33⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75426386194 77309411328 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 8184298 (mod 8388608): B = 75426496786 (mod 77309411328), clock 33, endpoint 1133953931 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨75426496786, 77309411328⟩, 33, [], 33⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75426496786 77309411328 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 8184554 (mod 8388608): B = 75428856082 (mod 77309411328), clock 33, endpoint 1133989400 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨75428856082, 77309411328⟩, 33, [], 33⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75428856082 77309411328 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 8184580 (mod 8388608): B = 75429095698 (mod 77309411328), clock 33, endpoint 10205937017 + 10460353203 z. -/
def route64 : Chain :=
  ⟨⟨75429095698, 77309411328⟩, 33, [], 33⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75429095698 77309411328 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 8185204 (mod 8388608): B = 75434846482 (mod 77309411328), clock 33, endpoint 3402238376 + 3486784401 z. -/
def route65 : Chain :=
  ⟨⟨75434846482, 77309411328⟩, 33, [], 33⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75434846482 77309411328 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 8185261 (mod 8388608): B = 75435371794 (mod 77309411328), clock 33, endpoint 10206786206 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨75435371794, 77309411328⟩, 33, [], 33⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75435371794 77309411328 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 8185314 (mod 8388608): B = 75435860242 (mod 77309411328), clock 33, endpoint 1134094700 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨75435860242, 77309411328⟩, 33, [], 33⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75435860242 77309411328 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 8185769 (mod 8388608): B = 75440053522 (mod 77309411328), clock 33, endpoint 30622259000 + 31381059609 z. -/
def route68 : Chain :=
  ⟨⟨75440053522, 77309411328⟩, 33, [], 33⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75440053522 77309411328 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 8185986 (mod 8388608): B = 75442053394 (mod 77309411328), clock 33, endpoint 3402563420 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨75442053394, 77309411328⟩, 33, [], 33⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75442053394 77309411328 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 8186426 (mod 8388608): B = 75446108434 (mod 77309411328), clock 33, endpoint 1134248771 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨75446108434, 77309411328⟩, 33, [], 33⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75446108434 77309411328 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 8186634 (mod 8388608): B = 75448025362 (mod 77309411328), clock 33, endpoint 1134277589 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨75448025362, 77309411328⟩, 33, [], 33⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75448025362 77309411328 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 8186715 (mod 8388608): B = 75448771858 (mod 77309411328), clock 33, endpoint 1134288812 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨75448771858, 77309411328⟩, 33, [], 33⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75448771858 77309411328 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 8187351 (mod 8388608): B = 75454633234 (mod 77309411328), clock 33, endpoint 1134376931 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨75454633234, 77309411328⟩, 33, [], 33⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75454633234 77309411328 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 8187551 (mod 8388608): B = 75456476434 (mod 77309411328), clock 33, endpoint 1134404642 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨75456476434, 77309411328⟩, 33, [], 33⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75456476434 77309411328 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 8187579 (mod 8388608): B = 75456734482 (mod 77309411328), clock 33, endpoint 1134408521 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨75456734482, 77309411328⟩, 33, [], 33⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75456734482 77309411328 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 8187588 (mod 8388608): B = 75456817426 (mod 77309411328), clock 33, endpoint 3403229303 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨75456817426, 77309411328⟩, 33, [], 33⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75456817426 77309411328 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 8187617 (mod 8388608): B = 75457084690 (mod 77309411328), clock 33, endpoint 1134413786 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨75457084690, 77309411328⟩, 33, [], 33⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75457084690 77309411328 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 8187664 (mod 8388608): B = 75457517842 (mod 77309411328), clock 33, endpoint 3403260893 + 3486784401 z. -/
def route78 : Chain :=
  ⟨⟨75457517842, 77309411328⟩, 33, [], 33⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75457517842 77309411328 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 8187741 (mod 8388608): B = 75458227474 (mod 77309411328), clock 33, endpoint 1134430967 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨75458227474, 77309411328⟩, 33, [], 33⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75458227474 77309411328 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 8187745 (mod 8388608): B = 75458264338 (mod 77309411328), clock 33, endpoint 3403294562 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨75458264338, 77309411328⟩, 33, [], 33⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75458264338 77309411328 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 8187845 (mod 8388608): B = 75459185938 (mod 77309411328), clock 33, endpoint 1134445376 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨75459185938, 77309411328⟩, 33, [], 33⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75459185938 77309411328 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 8187883 (mod 8388608): B = 75459536146 (mod 77309411328), clock 33, endpoint 1134450641 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨75459536146, 77309411328⟩, 33, [], 33⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75459536146 77309411328 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 8187993 (mod 8388608): B = 75460549906 (mod 77309411328), clock 33, endpoint 10210192931 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨75460549906, 77309411328⟩, 33, [], 33⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75460549906 77309411328 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 8188357 (mod 8388608): B = 75463904530 (mod 77309411328), clock 33, endpoint 91895821454 + 94143178827 z. -/
def route84 : Chain :=
  ⟨⟨75463904530, 77309411328⟩, 33, [], 33⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75463904530 77309411328 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 8188596 (mod 8388608): B = 75466107154 (mod 77309411328), clock 33, endpoint 10210944854 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨75466107154, 77309411328⟩, 33, [], 33⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75466107154 77309411328 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 8188661 (mod 8388608): B = 75466706194 (mod 77309411328), clock 33, endpoint 91899233174 + 94143178827 z. -/
def route86 : Chain :=
  ⟨⟨75466706194, 77309411328⟩, 33, [], 33⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75466706194 77309411328 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 8188840 (mod 8388608): B = 75468355858 (mod 77309411328), clock 33, endpoint 30633747344 + 31381059609 z. -/
def route87 : Chain :=
  ⟨⟨75468355858, 77309411328⟩, 33, [], 33⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75468355858 77309411328 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 8189573 (mod 8388608): B = 75475111186 (mod 77309411328), clock 33, endpoint 10212163148 + 10460353203 z. -/
def route88 : Chain :=
  ⟨⟨75475111186, 77309411328⟩, 33, [], 33⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75475111186 77309411328 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 8189599 (mod 8388608): B = 75475350802 (mod 77309411328), clock 33, endpoint 378229466 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨75475350802, 77309411328⟩, 33, [], 33⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75475350802 77309411328 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 8189630 (mod 8388608): B = 75475636498 (mod 77309411328), clock 33, endpoint 30636702677 + 31381059609 z. -/
def route90 : Chain :=
  ⟨⟨75475636498, 77309411328⟩, 33, [], 33⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75475636498 77309411328 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 8189652 (mod 8388608): B = 75475839250 (mod 77309411328), clock 33, endpoint 3404087219 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨75475839250, 77309411328⟩, 33, [], 33⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75475839250 77309411328 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 8189725 (mod 8388608): B = 75476512018 (mod 77309411328), clock 33, endpoint 10212352688 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨75476512018, 77309411328⟩, 33, [], 33⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75476512018 77309411328 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 8189834 (mod 8388608): B = 75477516562 (mod 77309411328), clock 33, endpoint 10212488606 + 10460353203 z. -/
def route93 : Chain :=
  ⟨⟨75477516562, 77309411328⟩, 33, [], 33⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75477516562 77309411328 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 8190010 (mod 8388608): B = 75479138578 (mod 77309411328), clock 33, endpoint 3404236025 + 3486784401 z. -/
def route94 : Chain :=
  ⟨⟨75479138578, 77309411328⟩, 33, [], 33⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75479138578 77309411328 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 8190048 (mod 8388608): B = 75479488786 (mod 77309411328), clock 33, endpoint 3404251820 + 3486784401 z. -/
def route95 : Chain :=
  ⟨⟨75479488786, 77309411328⟩, 33, [], 33⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75479488786 77309411328 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 8190331 (mod 8388608): B = 75482096914 (mod 77309411328), clock 33, endpoint 3404369450 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨75482096914, 77309411328⟩, 33, [], 33⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75482096914 77309411328 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 8190361 (mod 8388608): B = 75482373394 (mod 77309411328), clock 33, endpoint 10213145759 + 10460353203 z. -/
def route97 : Chain :=
  ⟨⟨75482373394, 77309411328⟩, 33, [], 33⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75482373394 77309411328 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 8190381 (mod 8388608): B = 75482557714 (mod 77309411328), clock 33, endpoint 10213170698 + 10460353203 z. -/
def route98 : Chain :=
  ⟨⟨75482557714, 77309411328⟩, 33, [], 33⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75482557714 77309411328 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 8190423 (mod 8388608): B = 75482944786 (mod 77309411328), clock 33, endpoint 3404407691 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨75482944786, 77309411328⟩, 33, [], 33⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75482944786 77309411328 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 8190960 (mod 8388608): B = 75487893778 (mod 77309411328), clock 33, endpoint 3404630900 + 3486784401 z. -/
def route100 : Chain :=
  ⟨⟨75487893778, 77309411328⟩, 33, [], 33⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75487893778 77309411328 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 8191192 (mod 8388608): B = 75490031890 (mod 77309411328), clock 33, endpoint 10214181992 + 10460353203 z. -/
def route101 : Chain :=
  ⟨⟨75490031890, 77309411328⟩, 33, [], 33⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75490031890 77309411328 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 8191466 (mod 8388608): B = 75492557074 (mod 77309411328), clock 33, endpoint 3404841221 + 3486784401 z. -/
def route102 : Chain :=
  ⟨⟨75492557074, 77309411328⟩, 33, [], 33⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75492557074 77309411328 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 8191686 (mod 8388608): B = 75494584594 (mod 77309411328), clock 33, endpoint 10214797997 + 10460353203 z. -/
def route103 : Chain :=
  ⟨⟨75494584594, 77309411328⟩, 33, [], 33⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75494584594 77309411328 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 8191832 (mod 8388608): B = 75495930130 (mod 77309411328), clock 33, endpoint 30644940158 + 31381059609 z. -/
def route104 : Chain :=
  ⟨⟨75495930130, 77309411328⟩, 33, [], 33⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75495930130 77309411328 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 8192388 (mod 8388608): B = 75501054226 (mod 77309411328), clock 33, endpoint 30647020106 + 31381059609 z. -/
def route105 : Chain :=
  ⟨⟨75501054226, 77309411328⟩, 33, [], 33⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75501054226 77309411328 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 8192507 (mod 8388608): B = 75502150930 (mod 77309411328), clock 33, endpoint 3405273920 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨75502150930, 77309411328⟩, 33, [], 33⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75502150930 77309411328 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 8192943 (mod 8388608): B = 75506169106 (mod 77309411328), clock 33, endpoint 378383906 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨75506169106, 77309411328⟩, 33, [], 33⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75506169106 77309411328 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 8193006 (mod 8388608): B = 75506749714 (mod 77309411328), clock 33, endpoint 10216443998 + 10460353203 z. -/
def route108 : Chain :=
  ⟨⟨75506749714, 77309411328⟩, 33, [], 33⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75506749714 77309411328 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 8193234 (mod 8388608): B = 75508850962 (mod 77309411328), clock 33, endpoint 10216728308 + 10460353203 z. -/
def route109 : Chain :=
  ⟨⟨75508850962, 77309411328⟩, 33, [], 33⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75508850962 77309411328 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 8193249 (mod 8388608): B = 75508989202 (mod 77309411328), clock 33, endpoint 1135194113 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨75508989202, 77309411328⟩, 33, [], 33⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75508989202 77309411328 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 8193515 (mod 8388608): B = 75511440658 (mod 77309411328), clock 33, endpoint 1135230968 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨75511440658, 77309411328⟩, 33, [], 33⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75511440658 77309411328 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 8193703 (mod 8388608): B = 75513173266 (mod 77309411328), clock 33, endpoint 378419006 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨75513173266, 77309411328⟩, 33, [], 33⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75513173266 77309411328 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 8193704 (mod 8388608): B = 75513182482 (mod 77309411328), clock 33, endpoint 30651943151 + 31381059609 z. -/
def route113 : Chain :=
  ⟨⟨75513182482, 77309411328⟩, 33, [], 33⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75513182482 77309411328 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 8194407 (mod 8388608): B = 75519661330 (mod 77309411328), clock 33, endpoint 10218191006 + 10460353203 z. -/
def route114 : Chain :=
  ⟨⟨75519661330, 77309411328⟩, 33, [], 33⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75519661330 77309411328 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 8194475 (mod 8388608): B = 75520288018 (mod 77309411328), clock 33, endpoint 1135363979 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨75520288018, 77309411328⟩, 33, [], 33⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75520288018 77309411328 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 8194855 (mod 8388608): B = 75523790098 (mod 77309411328), clock 33, endpoint 1135416629 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨75523790098, 77309411328⟩, 33, [], 33⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75523790098 77309411328 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 8195307 (mod 8388608): B = 75527955730 (mod 77309411328), clock 33, endpoint 378493085 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨75527955730, 77309411328⟩, 33, [], 33⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75527955730 77309411328 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 8195438 (mod 8388608): B = 75529163026 (mod 77309411328), clock 33, endpoint 1135497404 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨75529163026, 77309411328⟩, 33, [], 33⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75529163026 77309411328 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 8195486 (mod 8388608): B = 75529605394 (mod 77309411328), clock 33, endpoint 1135504055 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨75529605394, 77309411328⟩, 33, [], 33⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75529605394 77309411328 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 8195552 (mod 8388608): B = 75530213650 (mod 77309411328), clock 33, endpoint 1135513199 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨75530213650, 77309411328⟩, 33, [], 33⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75530213650 77309411328 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 8195680 (mod 8388608): B = 75531393298 (mod 77309411328), clock 33, endpoint 3406592801 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨75531393298, 77309411328⟩, 33, [], 33⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75531393298 77309411328 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 8195700 (mod 8388608): B = 75531577618 (mod 77309411328), clock 33, endpoint 10219803338 + 10460353203 z. -/
def route122 : Chain :=
  ⟨⟨75531577618, 77309411328⟩, 33, [], 33⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75531577618 77309411328 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 8195714 (mod 8388608): B = 75531706642 (mod 77309411328), clock 33, endpoint 1135535645 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨75531706642, 77309411328⟩, 33, [], 33⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75531706642 77309411328 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 8195849 (mod 8388608): B = 75532950802 (mod 77309411328), clock 33, endpoint 3406663046 + 3486784401 z. -/
def route124 : Chain :=
  ⟨⟨75532950802, 77309411328⟩, 33, [], 33⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75532950802 77309411328 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 8195868 (mod 8388608): B = 75533125906 (mod 77309411328), clock 33, endpoint 30660038486 + 31381059609 z. -/
def route125 : Chain :=
  ⟨⟨75533125906, 77309411328⟩, 33, [], 33⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75533125906 77309411328 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 8195970 (mod 8388608): B = 75534065938 (mod 77309411328), clock 33, endpoint 1135571114 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨75534065938, 77309411328⟩, 33, [], 33⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75534065938 77309411328 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 8195986 (mod 8388608): B = 75534213394 (mod 77309411328), clock 33, endpoint 10220159972 + 10460353203 z. -/
def route127 : Chain :=
  ⟨⟨75534213394, 77309411328⟩, 33, [], 33⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75534213394 77309411328 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 8196029 (mod 8388608): B = 75534609682 (mod 77309411328), clock 33, endpoint 378526430 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨75534609682, 77309411328⟩, 33, [], 33⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75534609682 77309411328 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 8196528 (mod 8388608): B = 75539208466 (mod 77309411328), clock 33, endpoint 3406945277 + 3486784401 z. -/
def route129 : Chain :=
  ⟨⟨75539208466, 77309411328⟩, 33, [], 33⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75539208466 77309411328 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 8196653 (mod 8388608): B = 75540360466 (mod 77309411328), clock 33, endpoint 30662975108 + 31381059609 z. -/
def route130 : Chain :=
  ⟨⟨75540360466, 77309411328⟩, 33, [], 33⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75540360466 77309411328 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 8196922 (mod 8388608): B = 75542839570 (mod 77309411328), clock 33, endpoint 10221327137 + 10460353203 z. -/
def route131 : Chain :=
  ⟨⟨75542839570, 77309411328⟩, 33, [], 33⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75542839570 77309411328 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 8196946 (mod 8388608): B = 75543060754 (mod 77309411328), clock 33, endpoint 3407119022 + 3486784401 z. -/
def route132 : Chain :=
  ⟨⟨75543060754, 77309411328⟩, 33, [], 33⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75543060754 77309411328 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 8197050 (mod 8388608): B = 75544019218 (mod 77309411328), clock 33, endpoint 10221486749 + 10460353203 z. -/
def route133 : Chain :=
  ⟨⟨75544019218, 77309411328⟩, 33, [], 33⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75544019218 77309411328 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 8197056 (mod 8388608): B = 75544074514 (mod 77309411328), clock 33, endpoint 10221494231 + 10460353203 z. -/
def route134 : Chain :=
  ⟨⟨75544074514, 77309411328⟩, 33, [], 33⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75544074514 77309411328 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 8197263 (mod 8388608): B = 75545982226 (mod 77309411328), clock 33, endpoint 126194474 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨75545982226, 77309411328⟩, 33, [], 33⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75545982226 77309411328 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 8197625 (mod 8388608): B = 75549318418 (mod 77309411328), clock 33, endpoint 3407401253 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨75549318418, 77309411328⟩, 33, [], 33⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75549318418 77309411328 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 8197969 (mod 8388608): B = 75552488722 (mod 77309411328), clock 33, endpoint 1135848080 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨75552488722, 77309411328⟩, 33, [], 33⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75552488722 77309411328 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 8198103 (mod 8388608): B = 75553723666 (mod 77309411328), clock 33, endpoint 3407599937 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨75553723666, 77309411328⟩, 33, [], 33⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75553723666 77309411328 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 8198121 (mod 8388608): B = 75553889554 (mod 77309411328), clock 33, endpoint 1135869140 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨75553889554, 77309411328⟩, 33, [], 33⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75553889554 77309411328 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 8198342 (mod 8388608): B = 75555926290 (mod 77309411328), clock 33, endpoint 3407699279 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨75555926290, 77309411328⟩, 33, [], 33⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75555926290 77309411328 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 8198365 (mod 8388608): B = 75556138258 (mod 77309411328), clock 33, endpoint 126211439 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨75556138258, 77309411328⟩, 33, [], 33⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75556138258 77309411328 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 8198631 (mod 8388608): B = 75558589714 (mod 77309411328), clock 33, endpoint 126215534 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨75558589714, 77309411328⟩, 33, [], 33⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75558589714 77309411328 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 8198952 (mod 8388608): B = 75561548050 (mod 77309411328), clock 33, endpoint 1135984277 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨75561548050, 77309411328⟩, 33, [], 33⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75561548050 77309411328 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 8199389 (mod 8388608): B = 75565575442 (mod 77309411328), clock 33, endpoint 3408134474 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨75565575442, 77309411328⟩, 33, [], 33⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75565575442 77309411328 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 8199602 (mod 8388608): B = 75567538450 (mod 77309411328), clock 33, endpoint 3408223007 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨75567538450, 77309411328⟩, 33, [], 33⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75567538450 77309411328 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 8200016 (mod 8388608): B = 75571353874 (mod 77309411328), clock 33, endpoint 1136131697 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨75571353874, 77309411328⟩, 33, [], 33⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75571353874 77309411328 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 8200341 (mod 8388608): B = 75574349074 (mod 77309411328), clock 33, endpoint 126241859 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨75574349074, 77309411328⟩, 33, [], 33⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75574349074 77309411328 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 8200690 (mod 8388608): B = 75577565458 (mod 77309411328), clock 33, endpoint 1136225081 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨75577565458, 77309411328⟩, 33, [], 33⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75577565458 77309411328 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 8200710 (mod 8388608): B = 75577749778 (mod 77309411328), clock 33, endpoint 3408683555 + 3486784401 z. -/
def route149 : Chain :=
  ⟨⟨75577749778, 77309411328⟩, 33, [], 33⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75577749778 77309411328 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 8200851 (mod 8388608): B = 75579049234 (mod 77309411328), clock 33, endpoint 3408742163 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨75579049234, 77309411328⟩, 33, [], 33⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75579049234 77309411328 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 8200857 (mod 8388608): B = 75579104530 (mod 77309411328), clock 33, endpoint 30678701906 + 31381059609 z. -/
def route151 : Chain :=
  ⟨⟨75579104530, 77309411328⟩, 33, [], 33⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75579104530 77309411328 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 8201028 (mod 8388608): B = 75580680466 (mod 77309411328), clock 33, endpoint 10226447201 + 10460353203 z. -/
def route152 : Chain :=
  ⟨⟨75580680466, 77309411328⟩, 33, [], 33⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75580680466 77309411328 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 8201177 (mod 8388608): B = 75582053650 (mod 77309411328), clock 33, endpoint 3408877667 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨75582053650, 77309411328⟩, 33, [], 33⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75582053650 77309411328 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 8201188 (mod 8388608): B = 75582155026 (mod 77309411328), clock 33, endpoint 3408882239 + 3486784401 z. -/
def route154 : Chain :=
  ⟨⟨75582155026, 77309411328⟩, 33, [], 33⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75582155026 77309411328 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 8201245 (mod 8388608): B = 75582680338 (mod 77309411328), clock 33, endpoint 10226717795 + 10460353203 z. -/
def route155 : Chain :=
  ⟨⟨75582680338, 77309411328⟩, 33, [], 33⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75582680338 77309411328 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 8201787 (mod 8388608): B = 75587675410 (mod 77309411328), clock 33, endpoint 1136377073 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨75587675410, 77309411328⟩, 33, [], 33⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75587675410 77309411328 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 8202755 (mod 8388608): B = 75596596498 (mod 77309411328), clock 33, endpoint 10228600721 + 10460353203 z. -/
def route157 : Chain :=
  ⟨⟨75596596498, 77309411328⟩, 33, [], 33⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75596596498 77309411328 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 8202880 (mod 8388608): B = 75597748498 (mod 77309411328), clock 33, endpoint 10228756592 + 10460353203 z. -/
def route158 : Chain :=
  ⟨⟨75597748498, 77309411328⟩, 33, [], 33⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75597748498 77309411328 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 8202985 (mod 8388608): B = 75598716178 (mod 77309411328), clock 33, endpoint 10228887524 + 10460353203 z. -/
def route159 : Chain :=
  ⟨⟨75598716178, 77309411328⟩, 33, [], 33⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75598716178 77309411328 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 8203079 (mod 8388608): B = 75599582482 (mod 77309411328), clock 33, endpoint 1136556083 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨75599582482, 77309411328⟩, 33, [], 33⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75599582482 77309411328 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 8203117 (mod 8388608): B = 75599932690 (mod 77309411328), clock 33, endpoint 1136561348 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨75599932690, 77309411328⟩, 33, [], 33⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75599932690 77309411328 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 8203425 (mod 8388608): B = 75602771218 (mod 77309411328), clock 33, endpoint 3409812065 + 3486784401 z. -/
def route162 : Chain :=
  ⟨⟨75602771218, 77309411328⟩, 33, [], 33⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75602771218 77309411328 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 8203449 (mod 8388608): B = 75602992402 (mod 77309411328), clock 33, endpoint 1136607347 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨75602992402, 77309411328⟩, 33, [], 33⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75602992402 77309411328 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 8203577 (mod 8388608): B = 75604172050 (mod 77309411328), clock 33, endpoint 3409875245 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨75604172050, 77309411328⟩, 33, [], 33⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75604172050 77309411328 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 8203586 (mod 8388608): B = 75604254994 (mod 77309411328), clock 33, endpoint 10229636954 + 10460353203 z. -/
def route165 : Chain :=
  ⟨⟨75604254994, 77309411328⟩, 33, [], 33⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75604254994 77309411328 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 8203610 (mod 8388608): B = 75604476178 (mod 77309411328), clock 33, endpoint 3409888961 + 3486784401 z. -/
def route166 : Chain :=
  ⟨⟨75604476178, 77309411328⟩, 33, [], 33⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75604476178 77309411328 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 8203673 (mod 8388608): B = 75605056786 (mod 77309411328), clock 33, endpoint 10229745440 + 10460353203 z. -/
def route167 : Chain :=
  ⟨⟨75605056786, 77309411328⟩, 33, [], 33⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75605056786 77309411328 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 8203677 (mod 8388608): B = 75605093650 (mod 77309411328), clock 33, endpoint 1136638937 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨75605093650, 77309411328⟩, 33, [], 33⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75605093650 77309411328 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 8203762 (mod 8388608): B = 75605877010 (mod 77309411328), clock 33, endpoint 3409952141 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨75605877010, 77309411328⟩, 33, [], 33⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75605877010 77309411328 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 8204122 (mod 8388608): B = 75609194770 (mod 77309411328), clock 33, endpoint 10230305330 + 10460353203 z. -/
def route170 : Chain :=
  ⟨⟨75609194770, 77309411328⟩, 33, [], 33⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75609194770 77309411328 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 8204242 (mod 8388608): B = 75610300690 (mod 77309411328), clock 33, endpoint 1136717219 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨75610300690, 77309411328⟩, 33, [], 33⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75610300690 77309411328 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 8204664 (mod 8388608): B = 75614189842 (mod 77309411328), clock 33, endpoint 3410327063 + 3486784401 z. -/
def route172 : Chain :=
  ⟨⟨75614189842, 77309411328⟩, 33, [], 33⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75614189842 77309411328 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 8204691 (mod 8388608): B = 75614438674 (mod 77309411328), clock 33, endpoint 3410338286 + 3486784401 z. -/
def route173 : Chain :=
  ⟨⟨75614438674, 77309411328⟩, 33, [], 33⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75614438674 77309411328 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 8204709 (mod 8388608): B = 75614604562 (mod 77309411328), clock 33, endpoint 378927308 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨75614604562, 77309411328⟩, 33, [], 33⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75614604562 77309411328 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 8204843 (mod 8388608): B = 75615839506 (mod 77309411328), clock 33, endpoint 3410401466 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨75615839506, 77309411328⟩, 33, [], 33⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75615839506 77309411328 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 8204953 (mod 8388608): B = 75616853266 (mod 77309411328), clock 33, endpoint 10231341563 + 10460353203 z. -/
def route176 : Chain :=
  ⟨⟨75616853266, 77309411328⟩, 33, [], 33⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75616853266 77309411328 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 8205052 (mod 8388608): B = 75617765650 (mod 77309411328), clock 33, endpoint 10231465013 + 10460353203 z. -/
def route177 : Chain :=
  ⟨⟨75617765650, 77309411328⟩, 33, [], 33⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75617765650 77309411328 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 8205317 (mod 8388608): B = 75620207890 (mod 77309411328), clock 33, endpoint 378955388 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨75620207890, 77309411328⟩, 33, [], 33⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75620207890 77309411328 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 8205438 (mod 8388608): B = 75621323026 (mod 77309411328), clock 33, endpoint 10231946345 + 10460353203 z. -/
def route179 : Chain :=
  ⟨⟨75621323026, 77309411328⟩, 33, [], 33⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75621323026 77309411328 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 8205671 (mod 8388608): B = 75623470354 (mod 77309411328), clock 33, endpoint 10232236892 + 10460353203 z. -/
def route180 : Chain :=
  ⟨⟨75623470354, 77309411328⟩, 33, [], 33⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75623470354 77309411328 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 8205861 (mod 8388608): B = 75625221394 (mod 77309411328), clock 33, endpoint 10232473817 + 10460353203 z. -/
def route181 : Chain :=
  ⟨⟨75625221394, 77309411328⟩, 33, [], 33⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75625221394 77309411328 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 8205880 (mod 8388608): B = 75625396498 (mod 77309411328), clock 33, endpoint 3410832503 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨75625396498, 77309411328⟩, 33, [], 33⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75625396498 77309411328 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 8206317 (mod 8388608): B = 75629423890 (mod 77309411328), clock 33, endpoint 10233042437 + 10460353203 z. -/
def route183 : Chain :=
  ⟨⟨75629423890, 77309411328⟩, 33, [], 33⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75629423890 77309411328 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 8206331 (mod 8388608): B = 75629552914 (mod 77309411328), clock 33, endpoint 3411019964 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨75629552914, 77309411328⟩, 33, [], 33⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75629552914 77309411328 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 8206356 (mod 8388608): B = 75629783314 (mod 77309411328), clock 33, endpoint 10233091064 + 10460353203 z. -/
def route185 : Chain :=
  ⟨⟨75629783314, 77309411328⟩, 33, [], 33⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75629783314 77309411328 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 8206398 (mod 8388608): B = 75630170386 (mod 77309411328), clock 33, endpoint 1137015938 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨75630170386, 77309411328⟩, 33, [], 33⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75630170386 77309411328 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 8206546 (mod 8388608): B = 75631534354 (mod 77309411328), clock 33, endpoint 10233327989 + 10460353203 z. -/
def route187 : Chain :=
  ⟨⟨75631534354, 77309411328⟩, 33, [], 33⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75631534354 77309411328 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 8206896 (mod 8388608): B = 75634759954 (mod 77309411328), clock 33, endpoint 3411254810 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨75634759954, 77309411328⟩, 33, [], 33⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75634759954 77309411328 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 8207081 (mod 8388608): B = 75636464914 (mod 77309411328), clock 33, endpoint 30701985356 + 31381059609 z. -/
def route189 : Chain :=
  ⟨⟨75636464914, 77309411328⟩, 33, [], 33⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75636464914 77309411328 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 8207134 (mod 8388608): B = 75636953362 (mod 77309411328), clock 33, endpoint 3411353738 + 3486784401 z. -/
def route190 : Chain :=
  ⟨⟨75636953362, 77309411328⟩, 33, [], 33⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75636953362 77309411328 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 8207377 (mod 8388608): B = 75639192850 (mod 77309411328), clock 33, endpoint 10234364222 + 10460353203 z. -/
def route191 : Chain :=
  ⟨⟨75639192850, 77309411328⟩, 33, [], 33⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75639192850 77309411328 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 8207711 (mod 8388608): B = 75642270994 (mod 77309411328), clock 33, endpoint 379065953 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨75642270994, 77309411328⟩, 33, [], 33⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75642270994 77309411328 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 8208132 (mod 8388608): B = 75646150930 (mod 77309411328), clock 33, endpoint 10235305685 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨75646150930, 77309411328⟩, 33, [], 33⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75646150930 77309411328 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 8208531 (mod 8388608): B = 75649828114 (mod 77309411328), clock 33, endpoint 3411934409 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨75649828114, 77309411328⟩, 33, [], 33⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75649828114 77309411328 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 8208792 (mod 8388608): B = 75652233490 (mod 77309411328), clock 33, endpoint 30708386057 + 31381059609 z. -/
def route195 : Chain :=
  ⟨⟨75652233490, 77309411328⟩, 33, [], 33⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75652233490 77309411328 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 8209012 (mod 8388608): B = 75654261010 (mod 77309411328), clock 33, endpoint 92127627173 + 94143178827 z. -/
def route196 : Chain :=
  ⟨⟨75654261010, 77309411328⟩, 33, [], 33⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75654261010 77309411328 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 8209028 (mod 8388608): B = 75654408466 (mod 77309411328), clock 33, endpoint 30709268912 + 31381059609 z. -/
def route197 : Chain :=
  ⟨⟨75654408466, 77309411328⟩, 33, [], 33⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75654408466 77309411328 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 8209256 (mod 8388608): B = 75656509714 (mod 77309411328), clock 33, endpoint 10236707282 + 10460353203 z. -/
def route198 : Chain :=
  ⟨⟨75656509714, 77309411328⟩, 33, [], 33⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75656509714 77309411328 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 8209342 (mod 8388608): B = 75657302290 (mod 77309411328), clock 33, endpoint 1137423836 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨75657302290, 77309411328⟩, 33, [], 33⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75657302290 77309411328 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 8209570 (mod 8388608): B = 75659403538 (mod 77309411328), clock 33, endpoint 1137455426 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨75659403538, 77309411328⟩, 33, [], 33⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75659403538 77309411328 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 8209594 (mod 8388608): B = 75659624722 (mod 77309411328), clock 33, endpoint 30711386270 + 31381059609 z. -/
def route201 : Chain :=
  ⟨⟨75659624722, 77309411328⟩, 33, [], 33⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75659624722 77309411328 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 8210089 (mod 8388608): B = 75664186642 (mod 77309411328), clock 33, endpoint 10237746008 + 10460353203 z. -/
def route202 : Chain :=
  ⟨⟨75664186642, 77309411328⟩, 33, [], 33⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75664186642 77309411328 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 8210189 (mod 8388608): B = 75665108242 (mod 77309411328), clock 33, endpoint 379180397 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨75665108242, 77309411328⟩, 33, [], 33⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75665108242 77309411328 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 8210447 (mod 8388608): B = 75667485970 (mod 77309411328), clock 33, endpoint 379192313 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨75667485970, 77309411328⟩, 33, [], 33⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75667485970 77309411328 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 8210549 (mod 8388608): B = 75668426002 (mod 77309411328), clock 33, endpoint 92144876528 + 94143178827 z. -/
def route205 : Chain :=
  ⟨⟨75668426002, 77309411328⟩, 33, [], 33⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75668426002 77309411328 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 8210628 (mod 8388608): B = 75669154066 (mod 77309411328), clock 33, endpoint 10238418125 + 10460353203 z. -/
def route206 : Chain :=
  ⟨⟨75669154066, 77309411328⟩, 33, [], 33⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75669154066 77309411328 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 8210873 (mod 8388608): B = 75671411986 (mod 77309411328), clock 33, endpoint 379211987 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨75671411986, 77309411328⟩, 33, [], 33⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75671411986 77309411328 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 8211270 (mod 8388608): B = 75675070738 (mod 77309411328), clock 33, endpoint 1137690965 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨75675070738, 77309411328⟩, 33, [], 33⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75675070738 77309411328 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 8211491 (mod 8388608): B = 75677107474 (mod 77309411328), clock 33, endpoint 3413164754 + 3486784401 z. -/
def route209 : Chain :=
  ⟨⟨75677107474, 77309411328⟩, 33, [], 33⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75677107474 77309411328 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 8212101 (mod 8388608): B = 75682729234 (mod 77309411328), clock 33, endpoint 1137806102 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨75682729234, 77309411328⟩, 33, [], 33⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75682729234 77309411328 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 8212215 (mod 8388608): B = 75683779858 (mod 77309411328), clock 33, endpoint 1137821897 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨75683779858, 77309411328⟩, 33, [], 33⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75683779858 77309411328 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 8212802 (mod 8388608): B = 75689189650 (mod 77309411328), clock 33, endpoint 30723387122 + 31381059609 z. -/
def route212 : Chain :=
  ⟨⟨75689189650, 77309411328⟩, 33, [], 33⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75689189650 77309411328 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 8212906 (mod 8388608): B = 75690148114 (mod 77309411328), clock 33, endpoint 10241258726 + 10460353203 z. -/
def route213 : Chain :=
  ⟨⟨75690148114, 77309411328⟩, 33, [], 33⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75690148114 77309411328 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 8213095 (mod 8388608): B = 75691889938 (mod 77309411328), clock 33, endpoint 126438203 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨75691889938, 77309411328⟩, 33, [], 33⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75691889938 77309411328 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 8213574 (mod 8388608): B = 75696304402 (mod 77309411328), clock 33, endpoint 10242091703 + 10460353203 z. -/
def route215 : Chain :=
  ⟨⟨75696304402, 77309411328⟩, 33, [], 33⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75696304402 77309411328 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 8213772 (mod 8388608): B = 75698129170 (mod 77309411328), clock 33, endpoint 3414112868 + 3486784401 z. -/
def route216 : Chain :=
  ⟨⟨75698129170, 77309411328⟩, 33, [], 33⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75698129170 77309411328 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 8214062 (mod 8388608): B = 75700801810 (mod 77309411328), clock 33, endpoint 10242700229 + 10460353203 z. -/
def route217 : Chain :=
  ⟨⟨75700801810, 77309411328⟩, 33, [], 33⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75700801810 77309411328 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 8214212 (mod 8388608): B = 75702184210 (mod 77309411328), clock 33, endpoint 3414295757 + 3486784401 z. -/
def route218 : Chain :=
  ⟨⟨75702184210, 77309411328⟩, 33, [], 33⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75702184210 77309411328 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 8214250 (mod 8388608): B = 75702534418 (mod 77309411328), clock 33, endpoint 3414311552 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨75702534418, 77309411328⟩, 33, [], 33⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75702534418 77309411328 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 8214394 (mod 8388608): B = 75703861522 (mod 77309411328), clock 33, endpoint 10243114220 + 10460353203 z. -/
def route220 : Chain :=
  ⟨⟨75703861522, 77309411328⟩, 33, [], 33⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75703861522 77309411328 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 8214418 (mod 8388608): B = 75704082706 (mod 77309411328), clock 33, endpoint 3414381383 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨75704082706, 77309411328⟩, 33, [], 33⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75704082706 77309411328 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 8214653 (mod 8388608): B = 75706248466 (mod 77309411328), clock 33, endpoint 126462188 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨75706248466, 77309411328⟩, 33, [], 33⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75706248466 77309411328 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 8215031 (mod 8388608): B = 75709732114 (mod 77309411328), clock 33, endpoint 3414636182 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨75709732114, 77309411328⟩, 33, [], 33⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75709732114 77309411328 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 8215221 (mod 8388608): B = 75711483154 (mod 77309411328), clock 33, endpoint 3414715157 + 3486784401 z. -/
def route224 : Chain :=
  ⟨⟨75711483154, 77309411328⟩, 33, [], 33⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75711483154 77309411328 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 8215236 (mod 8388608): B = 75711621394 (mod 77309411328), clock 33, endpoint 10244164169 + 10460353203 z. -/
def route225 : Chain :=
  ⟨⟨75711621394, 77309411328⟩, 33, [], 33⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75711621394 77309411328 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 8215335 (mod 8388608): B = 75712533778 (mod 77309411328), clock 33, endpoint 3414762542 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨75712533778, 77309411328⟩, 33, [], 33⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75712533778 77309411328 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 8215466 (mod 8388608): B = 75713741074 (mod 77309411328), clock 33, endpoint 10244450972 + 10460353203 z. -/
def route227 : Chain :=
  ⟨⟨75713741074, 77309411328⟩, 33, [], 33⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75713741074 77309411328 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 8215664 (mod 8388608): B = 75715565842 (mod 77309411328), clock 33, endpoint 42159251 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨75715565842, 77309411328⟩, 33, [], 33⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75715565842 77309411328 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 8215814 (mod 8388608): B = 75716948242 (mod 77309411328), clock 33, endpoint 3414961640 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨75716948242, 77309411328⟩, 33, [], 33⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75716948242 77309411328 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 8215962 (mod 8388608): B = 75718312210 (mod 77309411328), clock 33, endpoint 1138341053 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨75718312210, 77309411328⟩, 33, [], 33⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75718312210 77309411328 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 8216064 (mod 8388608): B = 75719252242 (mod 77309411328), clock 33, endpoint 3415065554 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨75719252242, 77309411328⟩, 33, [], 33⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75719252242 77309411328 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 8216472 (mod 8388608): B = 75723012370 (mod 77309411328), clock 33, endpoint 10245705425 + 10460353203 z. -/
def route232 : Chain :=
  ⟨⟨75723012370, 77309411328⟩, 33, [], 33⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75723012370 77309411328 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 8216741 (mod 8388608): B = 75725491474 (mod 77309411328), clock 33, endpoint 3415346957 + 3486784401 z. -/
def route233 : Chain :=
  ⟨⟨75725491474, 77309411328⟩, 33, [], 33⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75725491474 77309411328 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 8216857 (mod 8388608): B = 75726560530 (mod 77309411328), clock 33, endpoint 3415395170 + 3486784401 z. -/
def route234 : Chain :=
  ⟨⟨75726560530, 77309411328⟩, 33, [], 33⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75726560530 77309411328 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 8216963 (mod 8388608): B = 75727537426 (mod 77309411328), clock 33, endpoint 10246317689 + 10460353203 z. -/
def route235 : Chain :=
  ⟨⟨75727537426, 77309411328⟩, 33, [], 33⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75727537426 77309411328 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 8216964 (mod 8388608): B = 75727546642 (mod 77309411328), clock 33, endpoint 30738956804 + 31381059609 z. -/
def route236 : Chain :=
  ⟨⟨75727546642, 77309411328⟩, 33, [], 33⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75727546642 77309411328 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 8216978 (mod 8388608): B = 75727675666 (mod 77309411328), clock 33, endpoint 1138481822 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨75727675666, 77309411328⟩, 33, [], 33⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75727675666 77309411328 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 8217619 (mod 8388608): B = 75733583122 (mod 77309411328), clock 33, endpoint 1138570634 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨75733583122, 77309411328⟩, 33, [], 33⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75733583122 77309411328 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 8218120 (mod 8388608): B = 75738200338 (mod 77309411328), clock 33, endpoint 10247760434 + 10460353203 z. -/
def route239 : Chain :=
  ⟨⟨75738200338, 77309411328⟩, 33, [], 33⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75738200338 77309411328 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 8218192 (mod 8388608): B = 75738863890 (mod 77309411328), clock 33, endpoint 379550009 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨75738863890, 77309411328⟩, 33, [], 33⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75738863890 77309411328 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 8218415 (mod 8388608): B = 75740919058 (mod 77309411328), clock 33, endpoint 126520103 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨75740919058, 77309411328⟩, 33, [], 33⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75740919058 77309411328 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 8218649 (mod 8388608): B = 75743075602 (mod 77309411328), clock 33, endpoint 3416140028 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨75743075602, 77309411328⟩, 33, [], 33⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75743075602 77309411328 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 8218721 (mod 8388608): B = 75743739154 (mod 77309411328), clock 33, endpoint 1138723319 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨75743739154, 77309411328⟩, 33, [], 33⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75743739154 77309411328 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 8218987 (mod 8388608): B = 75746190610 (mod 77309411328), clock 33, endpoint 1138760174 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨75746190610, 77309411328⟩, 33, [], 33⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75746190610 77309411328 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 8219091 (mod 8388608): B = 75747149074 (mod 77309411328), clock 33, endpoint 1138774583 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨75747149074, 77309411328⟩, 33, [], 33⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75747149074 77309411328 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 8219410 (mod 8388608): B = 75750088978 (mod 77309411328), clock 33, endpoint 30748107080 + 31381059609 z. -/
def route246 : Chain :=
  ⟨⟨75750088978, 77309411328⟩, 33, [], 33⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75750088978 77309411328 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 8219433 (mod 8388608): B = 75750300946 (mod 77309411328), clock 33, endpoint 1138821968 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨75750300946, 77309411328⟩, 33, [], 33⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75750300946 77309411328 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 8219532 (mod 8388608): B = 75751213330 (mod 77309411328), clock 33, endpoint 10249521158 + 10460353203 z. -/
def route248 : Chain :=
  ⟨⟨75751213330, 77309411328⟩, 33, [], 33⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75751213330 77309411328 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 8219682 (mod 8388608): B = 75752595730 (mod 77309411328), clock 33, endpoint 379618823 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨75752595730, 77309411328⟩, 33, [], 33⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75752595730 77309411328 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 8219941 (mod 8388608): B = 75754982674 (mod 77309411328), clock 33, endpoint 3416677058 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨75754982674, 77309411328⟩, 33, [], 33⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75754982674 77309411328 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 8220174 (mod 8388608): B = 75757130002 (mod 77309411328), clock 33, endpoint 30750965138 + 31381059609 z. -/
def route251 : Chain :=
  ⟨⟨75757130002, 77309411328⟩, 33, [], 33⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75757130002 77309411328 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 8220371 (mod 8388608): B = 75758945554 (mod 77309411328), clock 33, endpoint 3416855789 + 3486784401 z. -/
def route252 : Chain :=
  ⟨⟨75758945554, 77309411328⟩, 33, [], 33⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75758945554 77309411328 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 8220431 (mod 8388608): B = 75759498514 (mod 77309411328), clock 33, endpoint 1138960244 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨75759498514, 77309411328⟩, 33, [], 33⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75759498514 77309411328 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 8220693 (mod 8388608): B = 75761913106 (mod 77309411328), clock 33, endpoint 379665515 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨75761913106, 77309411328⟩, 33, [], 33⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75761913106 77309411328 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 8220754 (mod 8388608): B = 75762475282 (mod 77309411328), clock 33, endpoint 10251044957 + 10460353203 z. -/
def route255 : Chain :=
  ⟨⟨75762475282, 77309411328⟩, 33, [], 33⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75762475282 77309411328 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 8220803 (mod 8388608): B = 75762926866 (mod 77309411328), clock 33, endpoint 10251106058 + 10460353203 z. -/
def route256 : Chain :=
  ⟨⟨75762926866, 77309411328⟩, 33, [], 33⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75762926866 77309411328 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 8221185 (mod 8388608): B = 75766447378 (mod 77309411328), clock 33, endpoint 10251582401 + 10460353203 z. -/
def route257 : Chain :=
  ⟨⟨75766447378, 77309411328⟩, 33, [], 33⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75766447378 77309411328 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 8221208 (mod 8388608): B = 75766659346 (mod 77309411328), clock 33, endpoint 10251611081 + 10460353203 z. -/
def route258 : Chain :=
  ⟨⟨75766659346, 77309411328⟩, 33, [], 33⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75766659346 77309411328 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 8221816 (mod 8388608): B = 75772262674 (mod 77309411328), clock 33, endpoint 30757107719 + 31381059609 z. -/
def route259 : Chain :=
  ⟨⟨75772262674, 77309411328⟩, 33, [], 33⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75772262674 77309411328 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 8221912 (mod 8388608): B = 75773147410 (mod 77309411328), clock 33, endpoint 30757466846 + 31381059609 z. -/
def route260 : Chain :=
  ⟨⟨75773147410, 77309411328⟩, 33, [], 33⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75773147410 77309411328 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 8222011 (mod 8388608): B = 75774059794 (mod 77309411328), clock 33, endpoint 3417537467 + 3486784401 z. -/
def route261 : Chain :=
  ⟨⟨75774059794, 77309411328⟩, 33, [], 33⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75774059794 77309411328 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 8222315 (mod 8388608): B = 75776861458 (mod 77309411328), clock 33, endpoint 3417663827 + 3486784401 z. -/
def route262 : Chain :=
  ⟨⟨75776861458, 77309411328⟩, 33, [], 33⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75776861458 77309411328 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 8222353 (mod 8388608): B = 75777211666 (mod 77309411328), clock 33, endpoint 3417679622 + 3486784401 z. -/
def route263 : Chain :=
  ⟨⟨75777211666, 77309411328⟩, 33, [], 33⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75777211666 77309411328 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 8222505 (mod 8388608): B = 75778612498 (mod 77309411328), clock 33, endpoint 3417742802 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨75778612498, 77309411328⟩, 33, [], 33⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75778612498 77309411328 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 8222581 (mod 8388608): B = 75779312914 (mod 77309411328), clock 33, endpoint 3417774392 + 3486784401 z. -/
def route265 : Chain :=
  ⟨⟨75779312914, 77309411328⟩, 33, [], 33⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75779312914 77309411328 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 8223096 (mod 8388608): B = 75784059154 (mod 77309411328), clock 33, endpoint 30761896088 + 31381059609 z. -/
def route266 : Chain :=
  ⟨⟨75784059154, 77309411328⟩, 33, [], 33⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75784059154 77309411328 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 8223130 (mod 8388608): B = 75784372498 (mod 77309411328), clock 33, endpoint 3418002587 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨75784372498, 77309411328⟩, 33, [], 33⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75784372498 77309411328 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 8223464 (mod 8388608): B = 75787450642 (mod 77309411328), clock 33, endpoint 10254424250 + 10460353203 z. -/
def route268 : Chain :=
  ⟨⟨75787450642, 77309411328⟩, 33, [], 33⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75787450642 77309411328 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 8223521 (mod 8388608): B = 75787975954 (mod 77309411328), clock 33, endpoint 3418165109 + 3486784401 z. -/
def route269 : Chain :=
  ⟨⟨75787975954, 77309411328⟩, 33, [], 33⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75787975954 77309411328 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 8223578 (mod 8388608): B = 75788501266 (mod 77309411328), clock 33, endpoint 10254566405 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨75788501266, 77309411328⟩, 33, [], 33⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75788501266 77309411328 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 8224607 (mod 8388608): B = 75797984530 (mod 77309411328), clock 33, endpoint 379846280 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨75797984530, 77309411328⟩, 33, [], 33⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75797984530 77309411328 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 8224647 (mod 8388608): B = 75798353170 (mod 77309411328), clock 33, endpoint 1139544380 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨75798353170, 77309411328⟩, 33, [], 33⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75798353170 77309411328 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 8224694 (mod 8388608): B = 75798786322 (mod 77309411328), clock 33, endpoint 3418652675 + 3486784401 z. -/
def route273 : Chain :=
  ⟨⟨75798786322, 77309411328⟩, 33, [], 33⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75798786322 77309411328 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 8224723 (mod 8388608): B = 75799053586 (mod 77309411328), clock 33, endpoint 1139554910 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨75799053586, 77309411328⟩, 33, [], 33⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75799053586 77309411328 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 8224770 (mod 8388608): B = 75799486738 (mod 77309411328), clock 33, endpoint 3418684265 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨75799486738, 77309411328⟩, 33, [], 33⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75799486738 77309411328 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 8224911 (mod 8388608): B = 75800786194 (mod 77309411328), clock 33, endpoint 379860320 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨75800786194, 77309411328⟩, 33, [], 33⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75800786194 77309411328 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 8224949 (mod 8388608): B = 75801136402 (mod 77309411328), clock 33, endpoint 379862075 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨75801136402, 77309411328⟩, 33, [], 33⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75801136402 77309411328 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 8224951 (mod 8388608): B = 75801154834 (mod 77309411328), clock 33, endpoint 1139586500 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨75801154834, 77309411328⟩, 33, [], 33⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75801154834 77309411328 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 8225065 (mod 8388608): B = 75802205458 (mod 77309411328), clock 33, endpoint 1139602295 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨75802205458, 77309411328⟩, 33, [], 33⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75802205458 77309411328 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 8225119 (mod 8388608): B = 75802703122 (mod 77309411328), clock 33, endpoint 42207770 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨75802703122, 77309411328⟩, 33, [], 33⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75802703122 77309411328 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 8225221 (mod 8388608): B = 75803643154 (mod 77309411328), clock 33, endpoint 3418871726 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨75803643154, 77309411328⟩, 33, [], 33⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75803643154 77309411328 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 8225358 (mod 8388608): B = 75804905746 (mod 77309411328), clock 33, endpoint 10256786012 + 10460353203 z. -/
def route282 : Chain :=
  ⟨⟨75804905746, 77309411328⟩, 33, [], 33⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75804905746 77309411328 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 8225405 (mod 8388608): B = 75805338898 (mod 77309411328), clock 33, endpoint 379883135 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨75805338898, 77309411328⟩, 33, [], 33⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75805338898 77309411328 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 8225451 (mod 8388608): B = 75805762834 (mod 77309411328), clock 33, endpoint 379885259 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨75805762834, 77309411328⟩, 33, [], 33⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75805762834 77309411328 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 8225607 (mod 8388608): B = 75807200530 (mod 77309411328), clock 33, endpoint 1139677391 + 1162261467 z. -/
def route285 : Chain :=
  ⟨⟨75807200530, 77309411328⟩, 33, [], 33⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75807200530 77309411328 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 8225793 (mod 8388608): B = 75808914706 (mod 77309411328), clock 33, endpoint 379901054 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨75808914706, 77309411328⟩, 33, [], 33⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75808914706 77309411328 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 8225851 (mod 8388608): B = 75809449234 (mod 77309411328), clock 33, endpoint 3419133590 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨75809449234, 77309411328⟩, 33, [], 33⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75809449234 77309411328 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 8226279 (mod 8388608): B = 75813393682 (mod 77309411328), clock 33, endpoint 379923500 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨75813393682, 77309411328⟩, 33, [], 33⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75813393682 77309411328 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 8226656 (mod 8388608): B = 75816868114 (mod 77309411328), clock 33, endpoint 1139822732 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨75816868114, 77309411328⟩, 33, [], 33⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75816868114 77309411328 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 8226758 (mod 8388608): B = 75817808146 (mod 77309411328), clock 33, endpoint 3419510591 + 3486784401 z. -/
def route290 : Chain :=
  ⟨⟨75817808146, 77309411328⟩, 33, [], 33⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75817808146 77309411328 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 8226960 (mod 8388608): B = 75819669778 (mod 77309411328), clock 33, endpoint 1139864852 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨75819669778, 77309411328⟩, 33, [], 33⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75819669778 77309411328 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 8227216 (mod 8388608): B = 75822029074 (mod 77309411328), clock 33, endpoint 1139900321 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨75822029074, 77309411328⟩, 33, [], 33⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75822029074 77309411328 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 8227449 (mod 8388608): B = 75824176402 (mod 77309411328), clock 33, endpoint 10259393429 + 10460353203 z. -/
def route293 : Chain :=
  ⟨⟨75824176402, 77309411328⟩, 33, [], 33⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75824176402 77309411328 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 8227458 (mod 8388608): B = 75824259346 (mod 77309411328), clock 33, endpoint 3419801552 + 3486784401 z. -/
def route294 : Chain :=
  ⟨⟨75824259346, 77309411328⟩, 33, [], 33⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75824259346 77309411328 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 8227676 (mod 8388608): B = 75826268434 (mod 77309411328), clock 33, endpoint 3419892164 + 3486784401 z. -/
def route295 : Chain :=
  ⟨⟨75826268434, 77309411328⟩, 33, [], 33⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75826268434 77309411328 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 8229995 (mod 8388608): B = 75847640338 (mod 77309411328), clock 33, endpoint 3420856073 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨75847640338, 77309411328⟩, 33, [], 33⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75847640338 77309411328 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 8230126 (mod 8388608): B = 75848847634 (mod 77309411328), clock 33, endpoint 10262731571 + 10460353203 z. -/
def route297 : Chain :=
  ⟨⟨75848847634, 77309411328⟩, 33, [], 33⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75848847634 77309411328 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 8230150 (mod 8388608): B = 75849068818 (mod 77309411328), clock 33, endpoint 10262761499 + 10460353203 z. -/
def route298 : Chain :=
  ⟨⟨75849068818, 77309411328⟩, 33, [], 33⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75849068818 77309411328 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 8230234 (mod 8388608): B = 75849842962 (mod 77309411328), clock 33, endpoint 3420955415 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨75849842962, 77309411328⟩, 33, [], 33⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75849842962 77309411328 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 8230772 (mod 8388608): B = 75854801170 (mod 77309411328), clock 33, endpoint 30790611344 + 31381059609 z. -/
def route300 : Chain :=
  ⟨⟨75854801170, 77309411328⟩, 33, [], 33⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75854801170 77309411328 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 8231001 (mod 8388608): B = 75856911634 (mod 77309411328), clock 33, endpoint 10263822671 + 10460353203 z. -/
def route301 : Chain :=
  ⟨⟨75856911634, 77309411328⟩, 33, [], 33⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75856911634 77309411328 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 8231053 (mod 8388608): B = 75857390866 (mod 77309411328), clock 33, endpoint 3421295840 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨75857390866, 77309411328⟩, 33, [], 33⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75857390866 77309411328 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 8231205 (mod 8388608): B = 75858791698 (mod 77309411328), clock 33, endpoint 3421359020 + 3486784401 z. -/
def route303 : Chain :=
  ⟨⟨75858791698, 77309411328⟩, 33, [], 33⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75858791698 77309411328 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 8231469 (mod 8388608): B = 75861224722 (mod 77309411328), clock 33, endpoint 30793218761 + 31381059609 z. -/
def route304 : Chain :=
  ⟨⟨75861224722, 77309411328⟩, 33, [], 33⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75861224722 77309411328 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 8231499 (mod 8388608): B = 75861501202 (mod 77309411328), clock 33, endpoint 3421481222 + 3486784401 z. -/
def route305 : Chain :=
  ⟨⟨75861501202, 77309411328⟩, 33, [], 33⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75861501202 77309411328 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 8231555 (mod 8388608): B = 75862017298 (mod 77309411328), clock 33, endpoint 10264513493 + 10460353203 z. -/
def route306 : Chain :=
  ⟨⟨75862017298, 77309411328⟩, 33, [], 33⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75862017298 77309411328 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 8232261 (mod 8388608): B = 75868523794 (mod 77309411328), clock 33, endpoint 10265393855 + 10460353203 z. -/
def route307 : Chain :=
  ⟨⟨75868523794, 77309411328⟩, 33, [], 33⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75868523794 77309411328 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 8232450 (mod 8388608): B = 75870265618 (mod 77309411328), clock 33, endpoint 3421876511 + 3486784401 z. -/
def route308 : Chain :=
  ⟨⟨75870265618, 77309411328⟩, 33, [], 33⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75870265618 77309411328 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 8232833 (mod 8388608): B = 75873795346 (mod 77309411328), clock 33, endpoint 10266107123 + 10460353203 z. -/
def route309 : Chain :=
  ⟨⟨75873795346, 77309411328⟩, 33, [], 33⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75873795346 77309411328 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 8232882 (mod 8388608): B = 75874246930 (mod 77309411328), clock 33, endpoint 10266168224 + 10460353203 z. -/
def route310 : Chain :=
  ⟨⟨75874246930, 77309411328⟩, 33, [], 33⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75874246930 77309411328 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 8233261 (mod 8388608): B = 75877739794 (mod 77309411328), clock 33, endpoint 1140737870 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨75877739794, 77309411328⟩, 33, [], 33⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75877739794 77309411328 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 8233489 (mod 8388608): B = 75879841042 (mod 77309411328), clock 33, endpoint 1140769460 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨75879841042, 77309411328⟩, 33, [], 33⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75879841042 77309411328 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 8233710 (mod 8388608): B = 75881877778 (mod 77309411328), clock 33, endpoint 3422400239 + 3486784401 z. -/
def route313 : Chain :=
  ⟨⟨75881877778, 77309411328⟩, 33, [], 33⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75881877778 77309411328 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 8233797 (mod 8388608): B = 75882679570 (mod 77309411328), clock 33, endpoint 30801927611 + 31381059609 z. -/
def route314 : Chain :=
  ⟨⟨75882679570, 77309411328⟩, 33, [], 33⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75882679570 77309411328 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 8234781 (mod 8388608): B = 75891748114 (mod 77309411328), clock 33, endpoint 1140948470 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨75891748114, 77309411328⟩, 33, [], 33⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75891748114 77309411328 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 8234807 (mod 8388608): B = 75891987730 (mod 77309411328), clock 33, endpoint 3422856215 + 3486784401 z. -/
def route316 : Chain :=
  ⟨⟨75891987730, 77309411328⟩, 33, [], 33⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75891987730 77309411328 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 8234895 (mod 8388608): B = 75892798738 (mod 77309411328), clock 33, endpoint 1140964265 + 1162261467 z. -/
def route317 : Chain :=
  ⟨⟨75892798738, 77309411328⟩, 33, [], 33⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75892798738 77309411328 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 8234899 (mod 8388608): B = 75892835602 (mod 77309411328), clock 33, endpoint 3422894456 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨75892835602, 77309411328⟩, 33, [], 33⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75892835602 77309411328 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 8235426 (mod 8388608): B = 75897692434 (mod 77309411328), clock 33, endpoint 3423113507 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨75897692434, 77309411328⟩, 33, [], 33⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75897692434 77309411328 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 8235754 (mod 8388608): B = 75900715282 (mod 77309411328), clock 33, endpoint 1141083281 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨75900715282, 77309411328⟩, 33, [], 33⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75900715282 77309411328 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 8235785 (mod 8388608): B = 75901000978 (mod 77309411328), clock 33, endpoint 30809364545 + 31381059609 z. -/
def route321 : Chain :=
  ⟨⟨75901000978, 77309411328⟩, 33, [], 33⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75901000978 77309411328 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 8235807 (mod 8388608): B = 75901203730 (mod 77309411328), clock 33, endpoint 1141090625 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨75901203730, 77309411328⟩, 33, [], 33⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75901203730 77309411328 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 8235830 (mod 8388608): B = 75901415698 (mod 77309411328), clock 33, endpoint 1141093811 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨75901415698, 77309411328⟩, 33, [], 33⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75901415698 77309411328 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 8235835 (mod 8388608): B = 75901461778 (mod 77309411328), clock 33, endpoint 1141094504 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨75901461778, 77309411328⟩, 33, [], 33⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75901461778 77309411328 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 8236031 (mod 8388608): B = 75903268114 (mod 77309411328), clock 33, endpoint 380373887 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨75903268114, 77309411328⟩, 33, [], 33⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75903268114 77309411328 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 8236111 (mod 8388608): B = 75904005394 (mod 77309411328), clock 33, endpoint 1141132745 + 1162261467 z. -/
def route326 : Chain :=
  ⟨⟨75904005394, 77309411328⟩, 33, [], 33⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75904005394 77309411328 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 8236525 (mod 8388608): B = 75907820818 (mod 77309411328), clock 33, endpoint 380396702 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨75907820818, 77309411328⟩, 33, [], 33⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75907820818 77309411328 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 8236735 (mod 8388608): B = 75909756178 (mod 77309411328), clock 33, endpoint 3423657602 + 3486784401 z. -/
def route328 : Chain :=
  ⟨⟨75909756178, 77309411328⟩, 33, [], 33⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75909756178 77309411328 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 8237278 (mod 8388608): B = 75914760466 (mod 77309411328), clock 33, endpoint 3423883304 + 3486784401 z. -/
def route329 : Chain :=
  ⟨⟨75914760466, 77309411328⟩, 33, [], 33⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75914760466 77309411328 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 8237417 (mod 8388608): B = 75916041490 (mod 77309411328), clock 33, endpoint 10271823239 + 10460353203 z. -/
def route330 : Chain :=
  ⟨⟨75916041490, 77309411328⟩, 33, [], 33⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75916041490 77309411328 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 8237843 (mod 8388608): B = 75919967506 (mod 77309411328), clock 33, endpoint 3424118150 + 3486784401 z. -/
def route331 : Chain :=
  ⟨⟨75919967506, 77309411328⟩, 33, [], 33⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75919967506 77309411328 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 8237968 (mod 8388608): B = 75921119506 (mod 77309411328), clock 33, endpoint 3424170107 + 3486784401 z. -/
def route332 : Chain :=
  ⟨⟨75921119506, 77309411328⟩, 33, [], 33⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75921119506 77309411328 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 8238213 (mod 8388608): B = 75923377426 (mod 77309411328), clock 33, endpoint 10272815828 + 10460353203 z. -/
def route333 : Chain :=
  ⟨⟨75923377426, 77309411328⟩, 33, [], 33⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75923377426 77309411328 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 8238313 (mod 8388608): B = 75924299026 (mod 77309411328), clock 33, endpoint 10272940526 + 10460353203 z. -/
def route334 : Chain :=
  ⟨⟨75924299026, 77309411328⟩, 33, [], 33⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75924299026 77309411328 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 8238937 (mod 8388608): B = 75930049810 (mod 77309411328), clock 33, endpoint 30821155904 + 31381059609 z. -/
def route335 : Chain :=
  ⟨⟨75930049810, 77309411328⟩, 33, [], 33⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75930049810 77309411328 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 8239193 (mod 8388608): B = 75932409106 (mod 77309411328), clock 33, endpoint 10274037860 + 10460353203 z. -/
def route336 : Chain :=
  ⟨⟨75932409106, 77309411328⟩, 33, [], 33⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75932409106 77309411328 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 8239258 (mod 8388608): B = 75933008146 (mod 77309411328), clock 33, endpoint 10274118914 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨75933008146, 77309411328⟩, 33, [], 33⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75933008146 77309411328 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 8239632 (mod 8388608): B = 75936454930 (mod 77309411328), clock 33, endpoint 30823755839 + 31381059609 z. -/
def route338 : Chain :=
  ⟨⟨75936454930, 77309411328⟩, 33, [], 33⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75936454930 77309411328 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 8239767 (mod 8388608): B = 75937699090 (mod 77309411328), clock 33, endpoint 1141639292 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨75937699090, 77309411328⟩, 33, [], 33⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75937699090 77309411328 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 8239907 (mod 8388608): B = 75938989330 (mod 77309411328), clock 33, endpoint 3424976066 + 3486784401 z. -/
def route340 : Chain :=
  ⟨⟨75938989330, 77309411328⟩, 33, [], 33⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75938989330 77309411328 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 8240185 (mod 8388608): B = 75941551378 (mod 77309411328), clock 33, endpoint 1141697207 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨75941551378, 77309411328⟩, 33, [], 33⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75941551378 77309411328 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 8240381 (mod 8388608): B = 75943357714 (mod 77309411328), clock 33, endpoint 42286088 + 43046721 z. -/
def route342 : Chain :=
  ⟨⟨75943357714, 77309411328⟩, 33, [], 33⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75943357714 77309411328 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 8240383 (mod 8388608): B = 75943376146 (mod 77309411328), clock 33, endpoint 3425173919 + 3486784401 z. -/
def route343 : Chain :=
  ⟨⟨75943376146, 77309411328⟩, 33, [], 33⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75943376146 77309411328 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 8240852 (mod 8388608): B = 75947698450 (mod 77309411328), clock 33, endpoint 3425368862 + 3486784401 z. -/
def route344 : Chain :=
  ⟨⟨75947698450, 77309411328⟩, 33, [], 33⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75947698450 77309411328 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 8240897 (mod 8388608): B = 75948113170 (mod 77309411328), clock 33, endpoint 1141795856 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨75948113170, 77309411328⟩, 33, [], 33⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75948113170 77309411328 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 8240928 (mod 8388608): B = 75948398866 (mod 77309411328), clock 33, endpoint 3425400452 + 3486784401 z. -/
def route346 : Chain :=
  ⟨⟨75948398866, 77309411328⟩, 33, [], 33⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75948398866 77309411328 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 8240973 (mod 8388608): B = 75948813586 (mod 77309411328), clock 33, endpoint 1141806386 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨75948813586, 77309411328⟩, 33, [], 33⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75948813586 77309411328 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 8241065 (mod 8388608): B = 75949661458 (mod 77309411328), clock 33, endpoint 10276372190 + 10460353203 z. -/
def route348 : Chain :=
  ⟨⟨75949661458, 77309411328⟩, 33, [], 33⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75949661458 77309411328 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 8241120 (mod 8388608): B = 75950168338 (mod 77309411328), clock 33, endpoint 1141826753 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨75950168338, 77309411328⟩, 33, [], 33⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75950168338 77309411328 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 8241310 (mod 8388608): B = 75951919378 (mod 77309411328), clock 33, endpoint 1141853078 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨75951919378, 77309411328⟩, 33, [], 33⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75951919378 77309411328 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 8241428 (mod 8388608): B = 75953006866 (mod 77309411328), clock 33, endpoint 30830474522 + 31381059609 z. -/
def route351 : Chain :=
  ⟨⟨75953006866, 77309411328⟩, 33, [], 33⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75953006866 77309411328 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 8241943 (mod 8388608): B = 75957753106 (mod 77309411328), clock 33, endpoint 10277467031 + 10460353203 z. -/
def route352 : Chain :=
  ⟨⟨75957753106, 77309411328⟩, 33, [], 33⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75957753106 77309411328 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 8242088 (mod 8388608): B = 75959089426 (mod 77309411328), clock 33, endpoint 92498830571 + 94143178827 z. -/
def route353 : Chain :=
  ⟨⟨75959089426, 77309411328⟩, 33, [], 33⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75959089426 77309411328 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 8242149 (mod 8388608): B = 75959651602 (mod 77309411328), clock 33, endpoint 380656442 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨75959651602, 77309411328⟩, 33, [], 33⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75959651602 77309411328 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 8242453 (mod 8388608): B = 75962453266 (mod 77309411328), clock 33, endpoint 380670482 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨75962453266, 77309411328⟩, 33, [], 33⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75962453266 77309411328 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 8242552 (mod 8388608): B = 75963365650 (mod 77309411328), clock 33, endpoint 3426075479 + 3486784401 z. -/
def route356 : Chain :=
  ⟨⟨75963365650, 77309411328⟩, 33, [], 33⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75963365650 77309411328 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 8242602 (mod 8388608): B = 75963826450 (mod 77309411328), clock 33, endpoint 10278288785 + 10460353203 z. -/
def route357 : Chain :=
  ⟨⟨75963826450, 77309411328⟩, 33, [], 33⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75963826450 77309411328 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 8242792 (mod 8388608): B = 75965577490 (mod 77309411328), clock 33, endpoint 1142058413 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨75965577490, 77309411328⟩, 33, [], 33⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75965577490 77309411328 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 8242807 (mod 8388608): B = 75965715730 (mod 77309411328), clock 33, endpoint 1142060492 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨75965715730, 77309411328⟩, 33, [], 33⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75965715730 77309411328 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 8243200 (mod 8388608): B = 75969337618 (mod 77309411328), clock 33, endpoint 1142114942 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨75969337618, 77309411328⟩, 33, [], 33⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75969337618 77309411328 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 8243361 (mod 8388608): B = 75970821394 (mod 77309411328), clock 33, endpoint 3426411746 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨75970821394, 77309411328⟩, 33, [], 33⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75970821394 77309411328 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 8243487 (mod 8388608): B = 75971982610 (mod 77309411328), clock 33, endpoint 380718236 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨75971982610, 77309411328⟩, 33, [], 33⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75971982610 77309411328 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 8243565 (mod 8388608): B = 75972701458 (mod 77309411328), clock 33, endpoint 10279489619 + 10460353203 z. -/
def route363 : Chain :=
  ⟨⟨75972701458, 77309411328⟩, 33, [], 33⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75972701458 77309411328 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 8243573 (mod 8388608): B = 75972775186 (mod 77309411328), clock 33, endpoint 3426499865 + 3486784401 z. -/
def route364 : Chain :=
  ⟨⟨75972775186, 77309411328⟩, 33, [], 33⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75972775186 77309411328 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 8243666 (mod 8388608): B = 75973632274 (mod 77309411328), clock 33, endpoint 1142179508 + 1162261467 z. -/
def route365 : Chain :=
  ⟨⟨75973632274, 77309411328⟩, 33, [], 33⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75973632274 77309411328 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 8244270 (mod 8388608): B = 75979198738 (mod 77309411328), clock 33, endpoint 380754398 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨75979198738, 77309411328⟩, 33, [], 33⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75979198738 77309411328 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 8244350 (mod 8388608): B = 75979936018 (mod 77309411328), clock 33, endpoint 30841405472 + 31381059609 z. -/
def route367 : Chain :=
  ⟨⟨75979936018, 77309411328⟩, 33, [], 33⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75979936018 77309411328 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 8244684 (mod 8388608): B = 75983014162 (mod 77309411328), clock 33, endpoint 10280884979 + 10460353203 z. -/
def route368 : Chain :=
  ⟨⟨75983014162, 77309411328⟩, 33, [], 33⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75983014162 77309411328 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 8244802 (mod 8388608): B = 75984101650 (mod 77309411328), clock 33, endpoint 380778968 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨75984101650, 77309411328⟩, 33, [], 33⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75984101650 77309411328 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 8244828 (mod 8388608): B = 75984341266 (mod 77309411328), clock 33, endpoint 30843193628 + 31381059609 z. -/
def route370 : Chain :=
  ⟨⟨75984341266, 77309411328⟩, 33, [], 33⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75984341266 77309411328 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 8245182 (mod 8388608): B = 75987603730 (mod 77309411328), clock 33, endpoint 380796518 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨75987603730, 77309411328⟩, 33, [], 33⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75987603730 77309411328 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 8245183 (mod 8388608): B = 75987612946 (mod 77309411328), clock 33, endpoint 10281507218 + 10460353203 z. -/
def route372 : Chain :=
  ⟨⟨75987612946, 77309411328⟩, 33, [], 33⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75987612946 77309411328 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 8245391 (mod 8388608): B = 75989529874 (mod 77309411328), clock 33, endpoint 1142418512 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨75989529874, 77309411328⟩, 33, [], 33⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75989529874 77309411328 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 8245573 (mod 8388608): B = 75991207186 (mod 77309411328), clock 33, endpoint 92537941826 + 94143178827 z. -/
def route374 : Chain :=
  ⟨⟨75991207186, 77309411328⟩, 33, [], 33⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75991207186 77309411328 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 8245607 (mod 8388608): B = 75991520530 (mod 77309411328), clock 33, endpoint 10282035935 + 10460353203 z. -/
def route375 : Chain :=
  ⟨⟨75991520530, 77309411328⟩, 33, [], 33⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75991520530 77309411328 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 8245865 (mod 8388608): B = 75993898258 (mod 77309411328), clock 33, endpoint 3427452551 + 3486784401 z. -/
def route376 : Chain :=
  ⟨⟨75993898258, 77309411328⟩, 33, [], 33⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75993898258 77309411328 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 8245996 (mod 8388608): B = 75995105554 (mod 77309411328), clock 33, endpoint 10282521005 + 10460353203 z. -/
def route377 : Chain :=
  ⟨⟨75995105554, 77309411328⟩, 33, [], 33⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75995105554 77309411328 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 8246477 (mod 8388608): B = 75999538450 (mod 77309411328), clock 33, endpoint 3427706933 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨75999538450, 77309411328⟩, 33, [], 33⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75999538450 77309411328 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 8246771 (mod 8388608): B = 76002247954 (mod 77309411328), clock 33, endpoint 3427829138 + 3486784401 z. -/
def route379 : Chain :=
  ⟨⟨76002247954, 77309411328⟩, 33, [], 33⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76002247954 77309411328 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 8246935 (mod 8388608): B = 76003759378 (mod 77309411328), clock 33, endpoint 3427897304 + 3486784401 z. -/
def route380 : Chain :=
  ⟨⟨76003759378, 77309411328⟩, 33, [], 33⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76003759378 77309411328 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 8246957 (mod 8388608): B = 76003962130 (mod 77309411328), clock 33, endpoint 30851158034 + 31381059609 z. -/
def route381 : Chain :=
  ⟨⟨76003962130, 77309411328⟩, 33, [], 33⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76003962130 77309411328 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 8247011 (mod 8388608): B = 76004459794 (mod 77309411328), clock 33, endpoint 3427928894 + 3486784401 z. -/
def route382 : Chain :=
  ⟨⟨76004459794, 77309411328⟩, 33, [], 33⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76004459794 77309411328 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 8247090 (mod 8388608): B = 76005187858 (mod 77309411328), clock 33, endpoint 10283885192 + 10460353203 z. -/
def route383 : Chain :=
  ⟨⟨76005187858, 77309411328⟩, 33, [], 33⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76005187858 77309411328 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 8247706 (mod 8388608): B = 76010864914 (mod 77309411328), clock 33, endpoint 3428217776 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨76010864914, 77309411328⟩, 33, [], 33⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76010864914 77309411328 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 8247744 (mod 8388608): B = 76011215122 (mod 77309411328), clock 33, endpoint 3428233571 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨76011215122, 77309411328⟩, 33, [], 33⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76011215122 77309411328 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 8247793 (mod 8388608): B = 76011666706 (mod 77309411328), clock 33, endpoint 3428253938 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨76011666706, 77309411328⟩, 33, [], 33⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76011666706 77309411328 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 8247930 (mod 8388608): B = 76012929298 (mod 77309411328), clock 33, endpoint 1142770295 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨76012929298, 77309411328⟩, 33, [], 33⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76012929298 77309411328 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 8248110 (mod 8388608): B = 76014588178 (mod 77309411328), clock 33, endpoint 1142795234 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨76014588178, 77309411328⟩, 33, [], 33⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76014588178 77309411328 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 8248224 (mod 8388608): B = 76015638802 (mod 77309411328), clock 33, endpoint 1142811029 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨76015638802, 77309411328⟩, 33, [], 33⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76015638802 77309411328 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 8248309 (mod 8388608): B = 76016422162 (mod 77309411328), clock 33, endpoint 3428468417 + 3486784401 z. -/
def route390 : Chain :=
  ⟨⟨76016422162, 77309411328⟩, 33, [], 33⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76016422162 77309411328 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 8248499 (mod 8388608): B = 76018173202 (mod 77309411328), clock 33, endpoint 3428547392 + 3486784401 z. -/
def route391 : Chain :=
  ⟨⟨76018173202, 77309411328⟩, 33, [], 33⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76018173202 77309411328 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 8248528 (mod 8388608): B = 76018440466 (mod 77309411328), clock 33, endpoint 1142853149 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨76018440466, 77309411328⟩, 33, [], 33⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76018440466 77309411328 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 8248749 (mod 8388608): B = 76020477202 (mod 77309411328), clock 33, endpoint 3428651306 + 3486784401 z. -/
def route393 : Chain :=
  ⟨⟨76020477202, 77309411328⟩, 33, [], 33⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76020477202 77309411328 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 8248825 (mod 8388608): B = 76021177618 (mod 77309411328), clock 33, endpoint 3428682896 + 3486784401 z. -/
def route394 : Chain :=
  ⟨⟨76021177618, 77309411328⟩, 33, [], 33⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76021177618 77309411328 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 8248863 (mod 8388608): B = 76021527826 (mod 77309411328), clock 33, endpoint 126988841 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨76021527826, 77309411328⟩, 33, [], 33⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76021527826 77309411328 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 8248977 (mod 8388608): B = 76022578450 (mod 77309411328), clock 33, endpoint 3428746076 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨76022578450, 77309411328⟩, 33, [], 33⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76022578450 77309411328 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 8249294 (mod 8388608): B = 76025499922 (mod 77309411328), clock 33, endpoint 380986427 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨76025499922, 77309411328⟩, 33, [], 33⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76025499922 77309411328 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 8249816 (mod 8388608): B = 76030310674 (mod 77309411328), clock 33, endpoint 10287284435 + 10460353203 z. -/
def route398 : Chain :=
  ⟨⟨76030310674, 77309411328⟩, 33, [], 33⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76030310674 77309411328 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 8249978 (mod 8388608): B = 76031803666 (mod 77309411328), clock 33, endpoint 381018017 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨76031803666, 77309411328⟩, 33, [], 33⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76031803666 77309411328 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 8250575 (mod 8388608): B = 76037305618 (mod 77309411328), clock 33, endpoint 1143136766 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨76037305618, 77309411328⟩, 33, [], 33⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76037305618 77309411328 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 8250656 (mod 8388608): B = 76038052114 (mod 77309411328), clock 33, endpoint 10288331891 + 10460353203 z. -/
def route401 : Chain :=
  ⟨⟨76038052114, 77309411328⟩, 33, [], 33⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76038052114 77309411328 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 8250807 (mod 8388608): B = 76039443730 (mod 77309411328), clock 33, endpoint 3429506729 + 3486784401 z. -/
def route402 : Chain :=
  ⟨⟨76039443730, 77309411328⟩, 33, [], 33⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76039443730 77309411328 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 8251135 (mod 8388608): B = 76042466578 (mod 77309411328), clock 33, endpoint 1143214355 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨76042466578, 77309411328⟩, 33, [], 33⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76042466578 77309411328 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 8251221 (mod 8388608): B = 76043259154 (mod 77309411328), clock 33, endpoint 1143226271 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨76043259154, 77309411328⟩, 33, [], 33⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76043259154 77309411328 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 8251258 (mod 8388608): B = 76043600146 (mod 77309411328), clock 33, endpoint 3429694190 + 3486784401 z. -/
def route405 : Chain :=
  ⟨⟨76043600146, 77309411328⟩, 33, [], 33⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76043600146 77309411328 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 8251477 (mod 8388608): B = 76045618450 (mod 77309411328), clock 33, endpoint 1143261740 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨76045618450, 77309411328⟩, 33, [], 33⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76045618450 77309411328 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 8251614 (mod 8388608): B = 76046881042 (mod 77309411328), clock 33, endpoint 10289526491 + 10460353203 z. -/
def route407 : Chain :=
  ⟨⟨76046881042, 77309411328⟩, 33, [], 33⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76046881042 77309411328 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 8251639 (mod 8388608): B = 76047111442 (mod 77309411328), clock 33, endpoint 1143284186 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨76047111442, 77309411328⟩, 33, [], 33⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76047111442 77309411328 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 8251791 (mod 8388608): B = 76048512274 (mod 77309411328), clock 33, endpoint 1143305246 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨76048512274, 77309411328⟩, 33, [], 33⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76048512274 77309411328 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 8251943 (mod 8388608): B = 76049913106 (mod 77309411328), clock 33, endpoint 1143326306 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨76049913106, 77309411328⟩, 33, [], 33⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76049913106 77309411328 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 8252175 (mod 8388608): B = 76052051218 (mod 77309411328), clock 33, endpoint 3430075349 + 3486784401 z. -/
def route411 : Chain :=
  ⟨⟨76052051218, 77309411328⟩, 33, [], 33⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76052051218 77309411328 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 8252916 (mod 8388608): B = 76058880274 (mod 77309411328), clock 33, endpoint 10291150046 + 10460353203 z. -/
def route412 : Chain :=
  ⟨⟨76058880274, 77309411328⟩, 33, [], 33⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76058880274 77309411328 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 8253138 (mod 8388608): B = 76060926226 (mod 77309411328), clock 33, endpoint 10291426874 + 10460353203 z. -/
def route413 : Chain :=
  ⟨⟨76060926226, 77309411328⟩, 33, [], 33⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76060926226 77309411328 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 8253269 (mod 8388608): B = 76062133522 (mod 77309411328), clock 33, endpoint 381170009 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨76062133522, 77309411328⟩, 33, [], 33⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76062133522 77309411328 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 8253281 (mod 8388608): B = 76062244114 (mod 77309411328), clock 33, endpoint 10291605194 + 10460353203 z. -/
def route415 : Chain :=
  ⟨⟨76062244114, 77309411328⟩, 33, [], 33⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76062244114 77309411328 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 8253471 (mod 8388608): B = 76063995154 (mod 77309411328), clock 33, endpoint 92626579073 + 94143178827 z. -/
def route416 : Chain :=
  ⟨⟨76063995154, 77309411328⟩, 33, [], 33⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76063995154 77309411328 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 8253561 (mod 8388608): B = 76064824594 (mod 77309411328), clock 33, endpoint 3430651448 + 3486784401 z. -/
def route417 : Chain :=
  ⟨⟨76064824594, 77309411328⟩, 33, [], 33⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76064824594 77309411328 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 8253713 (mod 8388608): B = 76066225426 (mod 77309411328), clock 33, endpoint 3430714628 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨76066225426, 77309411328⟩, 33, [], 33⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76066225426 77309411328 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 8253839 (mod 8388608): B = 76067386642 (mod 77309411328), clock 33, endpoint 381196334 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨76067386642, 77309411328⟩, 33, [], 33⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76067386642 77309411328 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 8254354 (mod 8388608): B = 76072132882 (mod 77309411328), clock 33, endpoint 3430981064 + 3486784401 z. -/
def route420 : Chain :=
  ⟨⟨76072132882, 77309411328⟩, 33, [], 33⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76072132882 77309411328 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 8254425 (mod 8388608): B = 76072787218 (mod 77309411328), clock 33, endpoint 277911856595 + 282429536481 z. -/
def route421 : Chain :=
  ⟨⟨76072787218, 77309411328⟩, 33, [], 33⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76072787218 77309411328 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 8254630 (mod 8388608): B = 76074676498 (mod 77309411328), clock 33, endpoint 3431095787 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨76074676498, 77309411328⟩, 33, [], 33⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76074676498 77309411328 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 8254724 (mod 8388608): B = 76075542802 (mod 77309411328), clock 33, endpoint 10293404570 + 10460353203 z. -/
def route423 : Chain :=
  ⟨⟨76075542802, 77309411328⟩, 33, [], 33⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76075542802 77309411328 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 8255054 (mod 8388608): B = 76078584082 (mod 77309411328), clock 33, endpoint 10293816071 + 10460353203 z. -/
def route424 : Chain :=
  ⟨⟨76078584082, 77309411328⟩, 33, [], 33⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76078584082 77309411328 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 8255780 (mod 8388608): B = 76085274898 (mod 77309411328), clock 33, endpoint 10294721372 + 10460353203 z. -/
def route425 : Chain :=
  ⟨⟨76085274898, 77309411328⟩, 33, [], 33⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76085274898 77309411328 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 8256177 (mod 8388608): B = 76088933650 (mod 77309411328), clock 33, endpoint 3431738807 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨76088933650, 77309411328⟩, 33, [], 33⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76088933650 77309411328 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 8256575 (mod 8388608): B = 76092601618 (mod 77309411328), clock 33, endpoint 381322694 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨76092601618, 77309411328⟩, 33, [], 33⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76092601618 77309411328 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 8257256 (mod 8388608): B = 76098877714 (mod 77309411328), clock 33, endpoint 1144062434 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨76098877714, 77309411328⟩, 33, [], 33⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76098877714 77309411328 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 8257267 (mod 8388608): B = 76098979090 (mod 77309411328), clock 33, endpoint 381354653 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨76098979090, 77309411328⟩, 33, [], 33⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76098979090 77309411328 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 8257370 (mod 8388608): B = 76099928338 (mod 77309411328), clock 33, endpoint 1144078229 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨76099928338, 77309411328⟩, 33, [], 33⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76099928338 77309411328 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 8257450 (mod 8388608): B = 76100665618 (mod 77309411328), clock 33, endpoint 30890411444 + 31381059609 z. -/
def route431 : Chain :=
  ⟨⟨76100665618, 77309411328⟩, 33, [], 33⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76100665618 77309411328 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 8257559 (mod 8388608): B = 76101670162 (mod 77309411328), clock 33, endpoint 10296939734 + 10460353203 z. -/
def route432 : Chain :=
  ⟨⟨76101670162, 77309411328⟩, 33, [], 33⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76101670162 77309411328 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 8257764 (mod 8388608): B = 76103559442 (mod 77309411328), clock 33, endpoint 30891586088 + 31381059609 z. -/
def route433 : Chain :=
  ⟨⟨76103559442, 77309411328⟩, 33, [], 33⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76103559442 77309411328 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 8257792 (mod 8388608): B = 76103817490 (mod 77309411328), clock 33, endpoint 3432410093 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨76103817490, 77309411328⟩, 33, [], 33⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76103817490 77309411328 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 8258141 (mod 8388608): B = 76107033874 (mod 77309411328), clock 33, endpoint 381395018 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨76107033874, 77309411328⟩, 33, [], 33⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76107033874 77309411328 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 8258286 (mod 8388608): B = 76108370194 (mod 77309411328), clock 33, endpoint 3432615428 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨76108370194, 77309411328⟩, 33, [], 33⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76108370194 77309411328 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 8260494 (mod 8388608): B = 76128719122 (mod 77309411328), clock 33, endpoint 10300599596 + 10460353203 z. -/
def route437 : Chain :=
  ⟨⟨76128719122, 77309411328⟩, 33, [], 33⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76128719122 77309411328 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 8260782 (mod 8388608): B = 76131373330 (mod 77309411328), clock 33, endpoint 10300958723 + 10460353203 z. -/
def route438 : Chain :=
  ⟨⟨76131373330, 77309411328⟩, 33, [], 33⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76131373330 77309411328 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 8261565 (mod 8388608): B = 76138589458 (mod 77309411328), clock 33, endpoint 1144659458 + 1162261467 z. -/
def route439 : Chain :=
  ⟨⟨76138589458, 77309411328⟩, 33, [], 33⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76138589458 77309411328 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 8261762 (mod 8388608): B = 76140405010 (mod 77309411328), clock 33, endpoint 3434060252 + 3486784401 z. -/
def route440 : Chain :=
  ⟨⟨76140405010, 77309411328⟩, 33, [], 33⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76140405010 77309411328 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 8261791 (mod 8388608): B = 76140672274 (mod 77309411328), clock 33, endpoint 1144690769 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨76140672274, 77309411328⟩, 33, [], 33⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76140672274 77309411328 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 8262603 (mod 8388608): B = 76148155666 (mod 77309411328), clock 33, endpoint 3434409821 + 3486784401 z. -/
def route442 : Chain :=
  ⟨⟨76148155666, 77309411328⟩, 33, [], 33⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76148155666 77309411328 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 8262622 (mod 8388608): B = 76148330770 (mod 77309411328), clock 33, endpoint 1144805906 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨76148330770, 77309411328⟩, 33, [], 33⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76148330770 77309411328 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 8262645 (mod 8388608): B = 76148542738 (mod 77309411328), clock 33, endpoint 92729536472 + 94143178827 z. -/
def route444 : Chain :=
  ⟨⟨76148542738, 77309411328⟩, 33, [], 33⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76148542738 77309411328 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 8263211 (mod 8388608): B = 76153758994 (mod 77309411328), clock 33, endpoint 3434662541 + 3486784401 z. -/
def route445 : Chain :=
  ⟨⟨76153758994, 77309411328⟩, 33, [], 33⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76153758994 77309411328 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 8263287 (mod 8388608): B = 76154459410 (mod 77309411328), clock 33, endpoint 3434694131 + 3486784401 z. -/
def route446 : Chain :=
  ⟨⟨76154459410, 77309411328⟩, 33, [], 33⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76154459410 77309411328 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 8263609 (mod 8388608): B = 76157426962 (mod 77309411328), clock 33, endpoint 30913451732 + 31381059609 z. -/
def route447 : Chain :=
  ⟨⟨76157426962, 77309411328⟩, 33, [], 33⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76157426962 77309411328 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 8263686 (mod 8388608): B = 76158136594 (mod 77309411328), clock 33, endpoint 1144953326 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨76158136594, 77309411328⟩, 33, [], 33⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76158136594 77309411328 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 8264674 (mod 8388608): B = 76167242002 (mod 77309411328), clock 33, endpoint 1145090216 + 1162261467 z. -/
def route449 : Chain :=
  ⟨⟨76167242002, 77309411328⟩, 33, [], 33⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76167242002 77309411328 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 8264711 (mod 8388608): B = 76167582994 (mod 77309411328), clock 33, endpoint 3435286025 + 3486784401 z. -/
def route450 : Chain :=
  ⟨⟨76167582994, 77309411328⟩, 33, [], 33⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76167582994 77309411328 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 8264863 (mod 8388608): B = 76168983826 (mod 77309411328), clock 33, endpoint 3435349205 + 3486784401 z. -/
def route451 : Chain :=
  ⟨⟨76168983826, 77309411328⟩, 33, [], 33⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76168983826 77309411328 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 8265151 (mod 8388608): B = 76171638034 (mod 77309411328), clock 33, endpoint 3435468914 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨76171638034, 77309411328⟩, 33, [], 33⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76171638034 77309411328 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 8265153 (mod 8388608): B = 76171656466 (mod 77309411328), clock 33, endpoint 1145156582 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨76171656466, 77309411328⟩, 33, [], 33⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76171656466 77309411328 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 8265488 (mod 8388608): B = 76174743826 (mod 77309411328), clock 33, endpoint 3435608990 + 3486784401 z. -/
def route454 : Chain :=
  ⟨⟨76174743826, 77309411328⟩, 33, [], 33⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76174743826 77309411328 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 8265786 (mod 8388608): B = 76177490194 (mod 77309411328), clock 33, endpoint 10307198567 + 10460353203 z. -/
def route455 : Chain :=
  ⟨⟨76177490194, 77309411328⟩, 33, [], 33⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76177490194 77309411328 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 8266255 (mod 8388608): B = 76181812498 (mod 77309411328), clock 33, endpoint 1145309267 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨76181812498, 77309411328⟩, 33, [], 33⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76181812498 77309411328 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 8266436 (mod 8388608): B = 76183480594 (mod 77309411328), clock 33, endpoint 10308009098 + 10460353203 z. -/
def route457 : Chain :=
  ⟨⟨76183480594, 77309411328⟩, 33, [], 33⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76183480594 77309411328 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 8266677 (mod 8388608): B = 76185701650 (mod 77309411328), clock 33, endpoint 3436103207 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨76185701650, 77309411328⟩, 33, [], 33⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76185701650 77309411328 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 8266722 (mod 8388608): B = 76186116370 (mod 77309411328), clock 33, endpoint 381791324 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨76186116370, 77309411328⟩, 33, [], 33⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76186116370 77309411328 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 8266939 (mod 8388608): B = 76188116242 (mod 77309411328), clock 33, endpoint 1145404037 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨76188116242, 77309411328⟩, 33, [], 33⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76188116242 77309411328 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 8267053 (mod 8388608): B = 76189166866 (mod 77309411328), clock 33, endpoint 1145419832 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨76189166866, 77309411328⟩, 33, [], 33⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76189166866 77309411328 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 8267243 (mod 8388608): B = 76190917906 (mod 77309411328), clock 33, endpoint 1145446157 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨76190917906, 77309411328⟩, 33, [], 33⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76190917906 77309411328 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 8267323 (mod 8388608): B = 76191655186 (mod 77309411328), clock 33, endpoint 3436371722 + 3486784401 z. -/
def route463 : Chain :=
  ⟨⟨76191655186, 77309411328⟩, 33, [], 33⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76191655186 77309411328 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 8267361 (mod 8388608): B = 76192005394 (mod 77309411328), clock 33, endpoint 3436387517 + 3486784401 z. -/
def route464 : Chain :=
  ⟨⟨76192005394, 77309411328⟩, 33, [], 33⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76192005394 77309411328 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 8267576 (mod 8388608): B = 76193986834 (mod 77309411328), clock 33, endpoint 10309430645 + 10460353203 z. -/
def route465 : Chain :=
  ⟨⟨76193986834, 77309411328⟩, 33, [], 33⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76193986834 77309411328 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 8267589 (mod 8388608): B = 76194106642 (mod 77309411328), clock 33, endpoint 3436482287 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨76194106642, 77309411328⟩, 33, [], 33⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76194106642 77309411328 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 8267716 (mod 8388608): B = 76195277074 (mod 77309411328), clock 33, endpoint 10309605221 + 10460353203 z. -/
def route467 : Chain :=
  ⟨⟨76195277074, 77309411328⟩, 33, [], 33⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76195277074 77309411328 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 8267813 (mod 8388608): B = 76196171026 (mod 77309411328), clock 33, endpoint 1145525132 + 1162261467 z. -/
def route468 : Chain :=
  ⟨⟨76196171026, 77309411328⟩, 33, [], 33⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76196171026 77309411328 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 8268189 (mod 8388608): B = 76199636242 (mod 77309411328), clock 33, endpoint 381859076 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨76199636242, 77309411328⟩, 33, [], 33⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76199636242 77309411328 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 8268356 (mod 8388608): B = 76201175314 (mod 77309411328), clock 33, endpoint 30931209848 + 31381059609 z. -/
def route470 : Chain :=
  ⟨⟨76201175314, 77309411328⟩, 33, [], 33⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76201175314 77309411328 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 8268410 (mod 8388608): B = 76201672978 (mod 77309411328), clock 33, endpoint 30931411862 + 31381059609 z. -/
def route471 : Chain :=
  ⟨⟨76201672978, 77309411328⟩, 33, [], 33⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76201672978 77309411328 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 8269101 (mod 8388608): B = 76208041234 (mod 77309411328), clock 33, endpoint 381901196 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨76208041234, 77309411328⟩, 33, [], 33⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76208041234 77309411328 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 8269113 (mod 8388608): B = 76208151826 (mod 77309411328), clock 33, endpoint 10311347243 + 10460353203 z. -/
def route473 : Chain :=
  ⟨⟨76208151826, 77309411328⟩, 33, [], 33⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76208151826 77309411328 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 8269192 (mod 8388608): B = 76208879890 (mod 77309411328), clock 33, endpoint 3437148584 + 3486784401 z. -/
def route474 : Chain :=
  ⟨⟨76208879890, 77309411328⟩, 33, [], 33⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76208879890 77309411328 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 8269518 (mod 8388608): B = 76211884306 (mod 77309411328), clock 33, endpoint 3437284088 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨76211884306, 77309411328⟩, 33, [], 33⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76211884306 77309411328 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 8269778 (mod 8388608): B = 76214280466 (mod 77309411328), clock 33, endpoint 3437392160 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨76214280466, 77309411328⟩, 33, [], 33⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76214280466 77309411328 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 8269985 (mod 8388608): B = 76216188178 (mod 77309411328), clock 33, endpoint 3437478200 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨76216188178, 77309411328⟩, 33, [], 33⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76216188178 77309411328 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 8270001 (mod 8388608): B = 76216335634 (mod 77309411328), clock 33, endpoint 3437484851 + 3486784401 z. -/
def route478 : Chain :=
  ⟨⟨76216335634, 77309411328⟩, 33, [], 33⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76216335634 77309411328 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 8270216 (mod 8388608): B = 76218317074 (mod 77309411328), clock 33, endpoint 10312722650 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨76218317074, 77309411328⟩, 33, [], 33⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76218317074 77309411328 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 8270762 (mod 8388608): B = 76223349010 (mod 77309411328), clock 33, endpoint 30940210487 + 31381059609 z. -/
def route480 : Chain :=
  ⟨⟨76223349010, 77309411328⟩, 33, [], 33⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76223349010 77309411328 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 8270778 (mod 8388608): B = 76223496466 (mod 77309411328), clock 33, endpoint 3437807816 + 3486784401 z. -/
def route481 : Chain :=
  ⟨⟨76223496466, 77309411328⟩, 33, [], 33⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76223496466 77309411328 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 8271128 (mod 8388608): B = 76226722066 (mod 77309411328), clock 33, endpoint 10313859887 + 10460353203 z. -/
def route482 : Chain :=
  ⟨⟨76226722066, 77309411328⟩, 33, [], 33⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76226722066 77309411328 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 8271188 (mod 8388608): B = 76227275026 (mod 77309411328), clock 33, endpoint 10313934707 + 10460353203 z. -/
def route483 : Chain :=
  ⟨⟨76227275026, 77309411328⟩, 33, [], 33⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76227275026 77309411328 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 8271226 (mod 8388608): B = 76227625234 (mod 77309411328), clock 33, endpoint 10313982092 + 10460353203 z. -/
def route484 : Chain :=
  ⟨⟨76227625234, 77309411328⟩, 33, [], 33⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76227625234 77309411328 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 8271849 (mod 8388608): B = 76233366802 (mod 77309411328), clock 33, endpoint 1146084329 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨76233366802, 77309411328⟩, 33, [], 33⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76233366802 77309411328 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 8271886 (mod 8388608): B = 76233707794 (mod 77309411328), clock 33, endpoint 3438268364 + 3486784401 z. -/
def route486 : Chain :=
  ⟨⟨76233707794, 77309411328⟩, 33, [], 33⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76233707794 77309411328 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 8272067 (mod 8388608): B = 76235375890 (mod 77309411328), clock 33, endpoint 1146114533 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨76235375890, 77309411328⟩, 33, [], 33⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76235375890 77309411328 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 8272114 (mod 8388608): B = 76235809042 (mod 77309411328), clock 33, endpoint 3438363134 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨76235809042, 77309411328⟩, 33, [], 33⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76235809042 77309411328 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 8272538 (mod 8388608): B = 76239716626 (mod 77309411328), clock 33, endpoint 30946854350 + 31381059609 z. -/
def route489 : Chain :=
  ⟨⟨76239716626, 77309411328⟩, 33, [], 33⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76239716626 77309411328 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 8272554 (mod 8388608): B = 76239864082 (mod 77309411328), clock 33, endpoint 3438546023 + 3486784401 z. -/
def route490 : Chain :=
  ⟨⟨76239864082, 77309411328⟩, 33, [], 33⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76239864082 77309411328 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 8272698 (mod 8388608): B = 76241191186 (mod 77309411328), clock 33, endpoint 10315817633 + 10460353203 z. -/
def route491 : Chain :=
  ⟨⟨76241191186, 77309411328⟩, 33, [], 33⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76241191186 77309411328 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 8272874 (mod 8388608): B = 76242813202 (mod 77309411328), clock 33, endpoint 3438679034 + 3486784401 z. -/
def route492 : Chain :=
  ⟨⟨76242813202, 77309411328⟩, 33, [], 33⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76242813202 77309411328 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 8273044 (mod 8388608): B = 76244379922 (mod 77309411328), clock 33, endpoint 10316249084 + 10460353203 z. -/
def route493 : Chain :=
  ⟨⟨76244379922, 77309411328⟩, 33, [], 33⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76244379922 77309411328 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 8273319 (mod 8388608): B = 76246914322 (mod 77309411328), clock 33, endpoint 382096001 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨76246914322, 77309411328⟩, 33, [], 33⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76246914322 77309411328 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 8274015 (mod 8388608): B = 76253328658 (mod 77309411328), clock 33, endpoint 1146384434 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨76253328658, 77309411328⟩, 33, [], 33⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76253328658 77309411328 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 8274315 (mod 8388608): B = 76256093458 (mod 77309411328), clock 33, endpoint 382142000 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨76256093458, 77309411328⟩, 33, [], 33⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76256093458 77309411328 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 8274336 (mod 8388608): B = 76256286994 (mod 77309411328), clock 33, endpoint 10317860171 + 10460353203 z. -/
def route497 : Chain :=
  ⟨⟨76256286994, 77309411328⟩, 33, [], 33⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76256286994 77309411328 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 8274558 (mod 8388608): B = 76258332946 (mod 77309411328), clock 33, endpoint 3439379000 + 3486784401 z. -/
def route498 : Chain :=
  ⟨⟨76258332946, 77309411328⟩, 33, [], 33⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76258332946 77309411328 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 8274801 (mod 8388608): B = 76260572434 (mod 77309411328), clock 33, endpoint 382164446 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨76260572434, 77309411328⟩, 33, [], 33⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76260572434 77309411328 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 8275054 (mod 8388608): B = 76262904082 (mod 77309411328), clock 33, endpoint 1146528389 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨76262904082, 77309411328⟩, 33, [], 33⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76262904082 77309411328 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 8275106 (mod 8388608): B = 76263383314 (mod 77309411328), clock 33, endpoint 3439606781 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨76263383314, 77309411328⟩, 33, [], 33⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76263383314 77309411328 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 8275177 (mod 8388608): B = 76264037650 (mod 77309411328), clock 33, endpoint 3439636292 + 3486784401 z. -/
def route502 : Chain :=
  ⟨⟨76264037650, 77309411328⟩, 33, [], 33⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76264037650 77309411328 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 8275330 (mod 8388608): B = 76265447698 (mod 77309411328), clock 33, endpoint 1146566630 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨76265447698, 77309411328⟩, 33, [], 33⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76265447698 77309411328 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 8275410 (mod 8388608): B = 76266184978 (mod 77309411328), clock 33, endpoint 3439733141 + 3486784401 z. -/
def route504 : Chain :=
  ⟨⟨76266184978, 77309411328⟩, 33, [], 33⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76266184978 77309411328 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 8275586 (mod 8388608): B = 76267806994 (mod 77309411328), clock 33, endpoint 1146602099 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨76267806994, 77309411328⟩, 33, [], 33⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76267806994 77309411328 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 8276148 (mod 8388608): B = 76272986386 (mod 77309411328), clock 33, endpoint 30960359048 + 31381059609 z. -/
def route506 : Chain :=
  ⟨⟨76272986386, 77309411328⟩, 33, [], 33⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76272986386 77309411328 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 8276224 (mod 8388608): B = 76273686802 (mod 77309411328), clock 33, endpoint 30960643358 + 31381059609 z. -/
def route507 : Chain :=
  ⟨⟨76273686802, 77309411328⟩, 33, [], 33⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76273686802 77309411328 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 8276269 (mod 8388608): B = 76274101522 (mod 77309411328), clock 33, endpoint 30960811703 + 31381059609 z. -/
def route508 : Chain :=
  ⟨⟨76274101522, 77309411328⟩, 33, [], 33⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76274101522 77309411328 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 8276334 (mod 8388608): B = 76274700562 (mod 77309411328), clock 33, endpoint 3440117207 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨76274700562, 77309411328⟩, 33, [], 33⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76274700562 77309411328 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 8276634 (mod 8388608): B = 76277465362 (mod 77309411328), clock 33, endpoint 10320725711 + 10460353203 z. -/
def route510 : Chain :=
  ⟨⟨76277465362, 77309411328⟩, 33, [], 33⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76277465362 77309411328 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 8276879 (mod 8388608): B = 76279723282 (mod 77309411328), clock 33, endpoint 127420139 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨76279723282, 77309411328⟩, 33, [], 33⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76279723282 77309411328 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 8277074 (mod 8388608): B = 76281520402 (mod 77309411328), clock 33, endpoint 382269422 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨76281520402, 77309411328⟩, 33, [], 33⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76281520402 77309411328 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 8277092 (mod 8388608): B = 76281686290 (mod 77309411328), clock 33, endpoint 10321296824 + 10460353203 z. -/
def route513 : Chain :=
  ⟨⟨76281686290, 77309411328⟩, 33, [], 33⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76281686290 77309411328 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 8277317 (mod 8388608): B = 76283759890 (mod 77309411328), clock 33, endpoint 3440525798 + 3486784401 z. -/
def route514 : Chain :=
  ⟨⟨76283759890, 77309411328⟩, 33, [], 33⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76283759890 77309411328 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 8277585 (mod 8388608): B = 76286229778 (mod 77309411328), clock 33, endpoint 1146879065 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨76286229778, 77309411328⟩, 33, [], 33⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76286229778 77309411328 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 8277637 (mod 8388608): B = 76286709010 (mod 77309411328), clock 33, endpoint 3440658809 + 3486784401 z. -/
def route516 : Chain :=
  ⟨⟨76286709010, 77309411328⟩, 33, [], 33⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76286709010 77309411328 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 8277719 (mod 8388608): B = 76287464722 (mod 77309411328), clock 33, endpoint 3440692892 + 3486784401 z. -/
def route517 : Chain :=
  ⟨⟨76287464722, 77309411328⟩, 33, [], 33⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76287464722 77309411328 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 8277751 (mod 8388608): B = 76287759634 (mod 77309411328), clock 33, endpoint 3440706194 + 3486784401 z. -/
def route518 : Chain :=
  ⟨⟨76287759634, 77309411328⟩, 33, [], 33⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76287759634 77309411328 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 8278541 (mod 8388608): B = 76295040274 (mod 77309411328), clock 33, endpoint 382337174 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨76295040274, 77309411328⟩, 33, [], 33⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76295040274 77309411328 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 8278601 (mod 8388608): B = 76295593234 (mod 77309411328), clock 33, endpoint 382339946 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨76295593234, 77309411328⟩, 33, [], 33⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76295593234 77309411328 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 8278812 (mod 8388608): B = 76297537810 (mod 77309411328), clock 33, endpoint 10323441614 + 10460353203 z. -/
def route521 : Chain :=
  ⟨⟨76297537810, 77309411328⟩, 33, [], 33⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76297537810 77309411328 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 8278815 (mod 8388608): B = 76297565458 (mod 77309411328), clock 33, endpoint 3441148454 + 3486784401 z. -/
def route522 : Chain :=
  ⟨⟨76297565458, 77309411328⟩, 33, [], 33⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76297565458 77309411328 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 8278838 (mod 8388608): B = 76297777426 (mod 77309411328), clock 33, endpoint 30970422110 + 31381059609 z. -/
def route523 : Chain :=
  ⟨⟨76297777426, 77309411328⟩, 33, [], 33⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76297777426 77309411328 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 8278891 (mod 8388608): B = 76298265874 (mod 77309411328), clock 33, endpoint 3441180044 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨76298265874, 77309411328⟩, 33, [], 33⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76298265874 77309411328 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 8279000 (mod 8388608): B = 76299270418 (mod 77309411328), clock 33, endpoint 30971028134 + 31381059609 z. -/
def route525 : Chain :=
  ⟨⟨76299270418, 77309411328⟩, 33, [], 33⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76299270418 77309411328 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 8279465 (mod 8388608): B = 76303555858 (mod 77309411328), clock 33, endpoint 10324255889 + 10460353203 z. -/
def route526 : Chain :=
  ⟨⟨76303555858, 77309411328⟩, 33, [], 33⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76303555858 77309411328 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 8279792 (mod 8388608): B = 76306569490 (mod 77309411328), clock 33, endpoint 3441554549 + 3486784401 z. -/
def route527 : Chain :=
  ⟨⟨76306569490, 77309411328⟩, 33, [], 33⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76306569490 77309411328 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 8279810 (mod 8388608): B = 76306735378 (mod 77309411328), clock 33, endpoint 3441562031 + 3486784401 z. -/
def route528 : Chain :=
  ⟨⟨76306735378, 77309411328⟩, 33, [], 33⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76306735378 77309411328 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 8279936 (mod 8388608): B = 76307896594 (mod 77309411328), clock 33, endpoint 1147204802 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨76307896594, 77309411328⟩, 33, [], 33⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76307896594 77309411328 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 8280000 (mod 8388608): B = 76308486418 (mod 77309411328), clock 33, endpoint 3441641006 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨76308486418, 77309411328⟩, 33, [], 33⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76308486418 77309411328 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 8280268 (mod 8388608): B = 76310956306 (mod 77309411328), clock 33, endpoint 1147250801 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨76310956306, 77309411328⟩, 33, [], 33⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76310956306 77309411328 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 8280467 (mod 8388608): B = 76312790290 (mod 77309411328), clock 33, endpoint 3441835118 + 3486784401 z. -/
def route532 : Chain :=
  ⟨⟨76312790290, 77309411328⟩, 33, [], 33⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76312790290 77309411328 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 8280648 (mod 8388608): B = 76314458386 (mod 77309411328), clock 33, endpoint 1147303451 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨76314458386, 77309411328⟩, 33, [], 33⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76314458386 77309411328 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 8280861 (mod 8388608): B = 76316421394 (mod 77309411328), clock 33, endpoint 10325996660 + 10460353203 z. -/
def route534 : Chain :=
  ⟨⟨76316421394, 77309411328⟩, 33, [], 33⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76316421394 77309411328 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 8281023 (mod 8388608): B = 76317914386 (mod 77309411328), clock 33, endpoint 1147355408 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨76317914386, 77309411328⟩, 33, [], 33⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76317914386 77309411328 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 8281110 (mod 8388608): B = 76318716178 (mod 77309411328), clock 33, endpoint 382455821 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨76318716178, 77309411328⟩, 33, [], 33⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76318716178 77309411328 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 8281403 (mod 8388608): B = 76321416466 (mod 77309411328), clock 33, endpoint 1147408058 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨76321416466, 77309411328⟩, 33, [], 33⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76321416466 77309411328 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 8281408 (mod 8388608): B = 76321462546 (mod 77309411328), clock 33, endpoint 10326678752 + 10460353203 z. -/
def route538 : Chain :=
  ⟨⟨76321462546, 77309411328⟩, 33, [], 33⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76321462546 77309411328 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 8281707 (mod 8388608): B = 76324218130 (mod 77309411328), clock 33, endpoint 1147450178 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨76324218130, 77309411328⟩, 33, [], 33⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76324218130 77309411328 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 8282048 (mod 8388608): B = 76327360786 (mod 77309411328), clock 33, endpoint 30982430441 + 31381059609 z. -/
def route540 : Chain :=
  ⟨⟨76327360786, 77309411328⟩, 33, [], 33⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76327360786 77309411328 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 8282087 (mod 8388608): B = 76327720210 (mod 77309411328), clock 33, endpoint 1147502828 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨76327720210, 77309411328⟩, 33, [], 33⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76327720210 77309411328 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 8282420 (mod 8388608): B = 76330789138 (mod 77309411328), clock 33, endpoint 10327940687 + 10460353203 z. -/
def route542 : Chain :=
  ⟨⟨76330789138, 77309411328⟩, 33, [], 33⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76330789138 77309411328 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 8282496 (mod 8388608): B = 76331489554 (mod 77309411328), clock 33, endpoint 10328035457 + 10460353203 z. -/
def route543 : Chain :=
  ⟨⟨76331489554, 77309411328⟩, 33, [], 33⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76331489554 77309411328 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 8282770 (mod 8388608): B = 76334014738 (mod 77309411328), clock 33, endpoint 3442792376 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨76334014738, 77309411328⟩, 33, [], 33⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76334014738 77309411328 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 8282922 (mod 8388608): B = 76335415570 (mod 77309411328), clock 33, endpoint 3442855556 + 3486784401 z. -/
def route545 : Chain :=
  ⟨⟨76335415570, 77309411328⟩, 33, [], 33⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76335415570 77309411328 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 8283003 (mod 8388608): B = 76336162066 (mod 77309411328), clock 33, endpoint 10328667671 + 10460353203 z. -/
def route546 : Chain :=
  ⟨⟨76336162066, 77309411328⟩, 33, [], 33⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76336162066 77309411328 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 8283027 (mod 8388608): B = 76336383250 (mod 77309411328), clock 33, endpoint 1147633067 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨76336383250, 77309411328⟩, 33, [], 33⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76336383250 77309411328 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 8283080 (mod 8388608): B = 76336871698 (mod 77309411328), clock 33, endpoint 30986291063 + 31381059609 z. -/
def route548 : Chain :=
  ⟨⟨76336871698, 77309411328⟩, 33, [], 33⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76336871698 77309411328 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 8283141 (mod 8388608): B = 76337433874 (mod 77309411328), clock 33, endpoint 1147648862 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨76337433874, 77309411328⟩, 33, [], 33⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76337433874 77309411328 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 8283240 (mod 8388608): B = 76338346258 (mod 77309411328), clock 33, endpoint 10328963204 + 10460353203 z. -/
def route550 : Chain :=
  ⟨⟨76338346258, 77309411328⟩, 33, [], 33⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76338346258 77309411328 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 8283634 (mod 8388608): B = 76341977362 (mod 77309411328), clock 33, endpoint 278895271763 + 282429536481 z. -/
def route551 : Chain :=
  ⟨⟨76341977362, 77309411328⟩, 33, [], 33⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76341977362 77309411328 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 8283706 (mod 8388608): B = 76342640914 (mod 77309411328), clock 33, endpoint 1147727144 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨76342640914, 77309411328⟩, 33, [], 33⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76342640914 77309411328 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 8284121 (mod 8388608): B = 76346465554 (mod 77309411328), clock 33, endpoint 30990185354 + 31381059609 z. -/
def route553 : Chain :=
  ⟨⟨76346465554, 77309411328⟩, 33, [], 33⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76346465554 77309411328 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 8284345 (mod 8388608): B = 76348529938 (mod 77309411328), clock 33, endpoint 92973069956 + 94143178827 z. -/
def route554 : Chain :=
  ⟨⟨76348529938, 77309411328⟩, 33, [], 33⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76348529938 77309411328 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 8284569 (mod 8388608): B = 76350594322 (mod 77309411328), clock 33, endpoint 10330620428 + 10460353203 z. -/
def route555 : Chain :=
  ⟨⟨76350594322, 77309411328⟩, 33, [], 33⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76350594322 77309411328 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 8284717 (mod 8388608): B = 76351958290 (mod 77309411328), clock 33, endpoint 10330804982 + 10460353203 z. -/
def route556 : Chain :=
  ⟨⟨76351958290, 77309411328⟩, 33, [], 33⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76351958290 77309411328 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 8284819 (mod 8388608): B = 76352898322 (mod 77309411328), clock 33, endpoint 382627118 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨76352898322, 77309411328⟩, 33, [], 33⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76352898322 77309411328 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 8284872 (mod 8388608): B = 76353386770 (mod 77309411328), clock 33, endpoint 3443666087 + 3486784401 z. -/
def route558 : Chain :=
  ⟨⟨76353386770, 77309411328⟩, 33, [], 33⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76353386770 77309411328 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 8285305 (mod 8388608): B = 76357377298 (mod 77309411328), clock 33, endpoint 30994614596 + 31381059609 z. -/
def route559 : Chain :=
  ⟨⟨76357377298, 77309411328⟩, 33, [], 33⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76357377298 77309411328 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 8285313 (mod 8388608): B = 76357451026 (mod 77309411328), clock 33, endpoint 10331548175 + 10460353203 z. -/
def route560 : Chain :=
  ⟨⟨76357451026, 77309411328⟩, 33, [], 33⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76357451026 77309411328 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 8285400 (mod 8388608): B = 76358252818 (mod 77309411328), clock 33, endpoint 10331656661 + 10460353203 z. -/
def route561 : Chain :=
  ⟨⟨76358252818, 77309411328⟩, 33, [], 33⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76358252818 77309411328 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 8285505 (mod 8388608): B = 76359220498 (mod 77309411328), clock 33, endpoint 92986088339 + 94143178827 z. -/
def route562 : Chain :=
  ⟨⟨76359220498, 77309411328⟩, 33, [], 33⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76359220498 77309411328 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 8285616 (mod 8388608): B = 76360243474 (mod 77309411328), clock 33, endpoint 3443975336 + 3486784401 z. -/
def route563 : Chain :=
  ⟨⟨76360243474, 77309411328⟩, 33, [], 33⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76360243474 77309411328 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 8286010 (mod 8388608): B = 76363874578 (mod 77309411328), clock 33, endpoint 10332417314 + 10460353203 z. -/
def route564 : Chain :=
  ⟨⟨76363874578, 77309411328⟩, 33, [], 33⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76363874578 77309411328 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 8286541 (mod 8388608): B = 76368768274 (mod 77309411328), clock 33, endpoint 1148119940 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨76368768274, 77309411328⟩, 33, [], 33⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76368768274 77309411328 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 8287134 (mod 8388608): B = 76374233362 (mod 77309411328), clock 33, endpoint 10333818911 + 10460353203 z. -/
def route566 : Chain :=
  ⟨⟨76374233362, 77309411328⟩, 33, [], 33⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76374233362 77309411328 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 8287300 (mod 8388608): B = 76375763218 (mod 77309411328), clock 33, endpoint 31002077720 + 31381059609 z. -/
def route567 : Chain :=
  ⟨⟨76375763218, 77309411328⟩, 33, [], 33⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76375763218 77309411328 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 8287681 (mod 8388608): B = 76379274514 (mod 77309411328), clock 33, endpoint 1148277890 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨76379274514, 77309411328⟩, 33, [], 33⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76379274514 77309411328 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 8288011 (mod 8388608): B = 76382315794 (mod 77309411328), clock 33, endpoint 382774538 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨76382315794, 77309411328⟩, 33, [], 33⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76382315794 77309411328 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 8288682 (mod 8388608): B = 76388499730 (mod 77309411328), clock 33, endpoint 10335749222 + 10460353203 z. -/
def route570 : Chain :=
  ⟨⟨76388499730, 77309411328⟩, 33, [], 33⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76388499730 77309411328 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 8288733 (mod 8388608): B = 76388969746 (mod 77309411328), clock 33, endpoint 382807883 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨76388969746, 77309411328⟩, 33, [], 33⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76388969746 77309411328 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 8289121 (mod 8388608): B = 76392545554 (mod 77309411328), clock 33, endpoint 382825802 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨76392545554, 77309411328⟩, 33, [], 33⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76392545554 77309411328 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 8289124 (mod 8388608): B = 76392573202 (mod 77309411328), clock 33, endpoint 10336300382 + 10460353203 z. -/
def route573 : Chain :=
  ⟨⟨76392573202, 77309411328⟩, 33, [], 33⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76392573202 77309411328 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 8289338 (mod 8388608): B = 76394545426 (mod 77309411328), clock 33, endpoint 1148507471 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨76394545426, 77309411328⟩, 33, [], 33⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76394545426 77309411328 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 8289562 (mod 8388608): B = 76396609810 (mod 77309411328), clock 33, endpoint 10336846556 + 10460353203 z. -/
def route575 : Chain :=
  ⟨⟨76396609810, 77309411328⟩, 33, [], 33⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76396609810 77309411328 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 8289577 (mod 8388608): B = 76396748050 (mod 77309411328), clock 33, endpoint 382846862 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨76396748050, 77309411328⟩, 33, [], 33⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76396748050 77309411328 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 8289619 (mod 8388608): B = 76397135122 (mod 77309411328), clock 33, endpoint 1148546405 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨76397135122, 77309411328⟩, 33, [], 33⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76397135122 77309411328 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 8289678 (mod 8388608): B = 76397678866 (mod 77309411328), clock 33, endpoint 10336991204 + 10460353203 z. -/
def route578 : Chain :=
  ⟨⟨76397678866, 77309411328⟩, 33, [], 33⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76397678866 77309411328 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 8290189 (mod 8388608): B = 76402388242 (mod 77309411328), clock 33, endpoint 1148625380 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨76402388242, 77309411328⟩, 33, [], 33⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76402388242 77309411328 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 8290261 (mod 8388608): B = 76403051794 (mod 77309411328), clock 33, endpoint 382878452 + 387420489 z. -/
def route580 : Chain :=
  ⟨⟨76403051794, 77309411328⟩, 33, [], 33⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76403051794 77309411328 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 8290375 (mod 8388608): B = 76404102418 (mod 77309411328), clock 33, endpoint 382883717 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨76404102418, 77309411328⟩, 33, [], 33⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76404102418 77309411328 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 8290405 (mod 8388608): B = 76404378898 (mod 77309411328), clock 33, endpoint 382885103 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨76404378898, 77309411328⟩, 33, [], 33⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76404378898 77309411328 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 8290544 (mod 8388608): B = 76405659922 (mod 77309411328), clock 33, endpoint 1148674565 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨76405659922, 77309411328⟩, 33, [], 33⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76405659922 77309411328 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 8290886 (mod 8388608): B = 76408811794 (mod 77309411328), clock 33, endpoint 1148721950 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨76408811794, 77309411328⟩, 33, [], 33⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76408811794 77309411328 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 8290983 (mod 8388608): B = 76409705746 (mod 77309411328), clock 33, endpoint 382911797 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨76409705746, 77309411328⟩, 33, [], 33⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76409705746 77309411328 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 8291014 (mod 8388608): B = 76409991442 (mod 77309411328), clock 33, endpoint 3446219054 + 3486784401 z. -/
def route586 : Chain :=
  ⟨⟨76409991442, 77309411328⟩, 33, [], 33⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76409991442 77309411328 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 8291107 (mod 8388608): B = 76410848530 (mod 77309411328), clock 33, endpoint 3446257709 + 3486784401 z. -/
def route587 : Chain :=
  ⟨⟨76410848530, 77309411328⟩, 33, [], 33⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76410848530 77309411328 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 8291166 (mod 8388608): B = 76411392274 (mod 77309411328), clock 33, endpoint 3446282234 + 3486784401 z. -/
def route588 : Chain :=
  ⟨⟨76411392274, 77309411328⟩, 33, [], 33⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76411392274 77309411328 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 8291266 (mod 8388608): B = 76412313874 (mod 77309411328), clock 33, endpoint 1148774600 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨76412313874, 77309411328⟩, 33, [], 33⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76412313874 77309411328 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 8291778 (mod 8388608): B = 76417032466 (mod 77309411328), clock 33, endpoint 93056488598 + 94143178827 z. -/
def route590 : Chain :=
  ⟨⟨76417032466, 77309411328⟩, 33, [], 33⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76417032466 77309411328 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 8291868 (mod 8388608): B = 76417861906 (mod 77309411328), clock 33, endpoint 10339722071 + 10460353203 z. -/
def route591 : Chain :=
  ⟨⟨76417861906, 77309411328⟩, 33, [], 33⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76417861906 77309411328 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 8292462 (mod 8388608): B = 76423336210 (mod 77309411328), clock 33, endpoint 10340462774 + 10460353203 z. -/
def route592 : Chain :=
  ⟨⟨76423336210, 77309411328⟩, 33, [], 33⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76423336210 77309411328 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 8292628 (mod 8388608): B = 76424866066 (mod 77309411328), clock 33, endpoint 31022009309 + 31381059609 z. -/
def route593 : Chain :=
  ⟨⟨76424866066, 77309411328⟩, 33, [], 33⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76424866066 77309411328 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 8292889 (mod 8388608): B = 76427271442 (mod 77309411328), clock 33, endpoint 10340995229 + 10460353203 z. -/
def route594 : Chain :=
  ⟨⟨76427271442, 77309411328⟩, 33, [], 33⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76427271442 77309411328 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 8292994 (mod 8388608): B = 76428239122 (mod 77309411328), clock 33, endpoint 10341126164 + 10460353203 z. -/
def route595 : Chain :=
  ⟨⟨76428239122, 77309411328⟩, 33, [], 33⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76428239122 77309411328 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 8293051 (mod 8388608): B = 76428764434 (mod 77309411328), clock 33, endpoint 31023591725 + 31381059609 z. -/
def route596 : Chain :=
  ⟨⟨76428764434, 77309411328⟩, 33, [], 33⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76428764434 77309411328 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 8293399 (mod 8388608): B = 76431971602 (mod 77309411328), clock 33, endpoint 3447210395 + 3486784401 z. -/
def route597 : Chain :=
  ⟨⟨76431971602, 77309411328⟩, 33, [], 33⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76431971602 77309411328 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 8293471 (mod 8388608): B = 76432635154 (mod 77309411328), clock 33, endpoint 127675568 + 129140163 z. -/
def route598 : Chain :=
  ⟨⟨76432635154, 77309411328⟩, 33, [], 33⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76432635154 77309411328 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 8293502 (mod 8388608): B = 76432920850 (mod 77309411328), clock 33, endpoint 3447253208 + 3486784401 z. -/
def route599 : Chain :=
  ⟨⟨76432920850, 77309411328⟩, 33, [], 33⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76432920850 77309411328 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 8293768 (mod 8388608): B = 76435372306 (mod 77309411328), clock 33, endpoint 3447363773 + 3486784401 z. -/
def route600 : Chain :=
  ⟨⟨76435372306, 77309411328⟩, 33, [], 33⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76435372306 77309411328 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 8293802 (mod 8388608): B = 76435685650 (mod 77309411328), clock 33, endpoint 10342133714 + 10460353203 z. -/
def route601 : Chain :=
  ⟨⟨76435685650, 77309411328⟩, 33, [], 33⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76435685650 77309411328 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 8294034 (mod 8388608): B = 76437823762 (mod 77309411328), clock 33, endpoint 3447474338 + 3486784401 z. -/
def route602 : Chain :=
  ⟨⟨76437823762, 77309411328⟩, 33, [], 33⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76437823762 77309411328 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 8294077 (mod 8388608): B = 76438220050 (mod 77309411328), clock 33, endpoint 31027429910 + 31381059609 z. -/
def route603 : Chain :=
  ⟨⟨76438220050, 77309411328⟩, 33, [], 33⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76438220050 77309411328 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 8294647 (mod 8388608): B = 76443473170 (mod 77309411328), clock 33, endpoint 3447729137 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨76443473170, 77309411328⟩, 33, [], 33⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76443473170 77309411328 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 8295085 (mod 8388608): B = 76447509778 (mod 77309411328), clock 33, endpoint 10343733578 + 10460353203 z. -/
def route605 : Chain :=
  ⟨⟨76447509778, 77309411328⟩, 33, [], 33⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76447509778 77309411328 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 8295145 (mod 8388608): B = 76448062738 (mod 77309411328), clock 33, endpoint 10343808398 + 10460353203 z. -/
def route606 : Chain :=
  ⟨⟨76448062738, 77309411328⟩, 33, [], 33⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76448062738 77309411328 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 8295604 (mod 8388608): B = 76452292882 (mod 77309411328), clock 33, endpoint 3448126919 + 3486784401 z. -/
def route607 : Chain :=
  ⟨⟨76452292882, 77309411328⟩, 33, [], 33⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76452292882 77309411328 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 8295680 (mod 8388608): B = 76452993298 (mod 77309411328), clock 33, endpoint 3448158509 + 3486784401 z. -/
def route608 : Chain :=
  ⟨⟨76452993298, 77309411328⟩, 33, [], 33⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76452993298 77309411328 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 8296442 (mod 8388608): B = 76460015890 (mod 77309411328), clock 33, endpoint 1149491747 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨76460015890, 77309411328⟩, 33, [], 33⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76460015890 77309411328 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 8296549 (mod 8388608): B = 76461002002 (mod 77309411328), clock 33, endpoint 127722953 + 129140163 z. -/
def route610 : Chain :=
  ⟨⟨76461002002, 77309411328⟩, 33, [], 33⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76461002002 77309411328 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 8296777 (mod 8388608): B = 76463103250 (mod 77309411328), clock 33, endpoint 3448614485 + 3486784401 z. -/
def route611 : Chain :=
  ⟨⟨76463103250, 77309411328⟩, 33, [], 33⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76463103250 77309411328 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 8297552 (mod 8388608): B = 76470245650 (mod 77309411328), clock 33, endpoint 3448936619 + 3486784401 z. -/
def route612 : Chain :=
  ⟨⟨76470245650, 77309411328⟩, 33, [], 33⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76470245650 77309411328 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 8297880 (mod 8388608): B = 76473268498 (mod 77309411328), clock 33, endpoint 31041656588 + 31381059609 z. -/
def route613 : Chain :=
  ⟨⟨76473268498, 77309411328⟩, 33, [], 33⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76473268498 77309411328 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 8298179 (mod 8388608): B = 76476024082 (mod 77309411328), clock 33, endpoint 10347591707 + 10460353203 z. -/
def route614 : Chain :=
  ⟨⟨76476024082, 77309411328⟩, 33, [], 33⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76476024082 77309411328 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 8298290 (mod 8388608): B = 76477047058 (mod 77309411328), clock 33, endpoint 10347730121 + 10460353203 z. -/
def route615 : Chain :=
  ⟨⟨76477047058, 77309411328⟩, 33, [], 33⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76477047058 77309411328 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 8298328 (mod 8388608): B = 76477397266 (mod 77309411328), clock 33, endpoint 10347777506 + 10460353203 z. -/
def route616 : Chain :=
  ⟨⟨76477397266, 77309411328⟩, 33, [], 33⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76477397266 77309411328 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 8298337 (mod 8388608): B = 76477480210 (mod 77309411328), clock 33, endpoint 1149754304 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨76477480210, 77309411328⟩, 33, [], 33⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76477480210 77309411328 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 8298401 (mod 8388608): B = 76478070034 (mod 77309411328), clock 33, endpoint 3449289512 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨76478070034, 77309411328⟩, 33, [], 33⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76478070034 77309411328 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 8298859 (mod 8388608): B = 76482290962 (mod 77309411328), clock 33, endpoint 1149826628 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨76482290962, 77309411328⟩, 33, [], 33⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76482290962 77309411328 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 8298935 (mod 8388608): B = 76482991378 (mod 77309411328), clock 33, endpoint 1149837158 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨76482991378, 77309411328⟩, 33, [], 33⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76482991378 77309411328 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 8299148 (mod 8388608): B = 76484954386 (mod 77309411328), clock 33, endpoint 10348800023 + 10460353203 z. -/
def route621 : Chain :=
  ⟨⟨76484954386, 77309411328⟩, 33, [], 33⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76484954386 77309411328 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 8299186 (mod 8388608): B = 76485304594 (mod 77309411328), clock 33, endpoint 10348847408 + 10460353203 z. -/
def route622 : Chain :=
  ⟨⟨76485304594, 77309411328⟩, 33, [], 33⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76485304594 77309411328 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 8299253 (mod 8388608): B = 76485922066 (mod 77309411328), clock 33, endpoint 3449643653 + 3486784401 z. -/
def route623 : Chain :=
  ⟨⟨76485922066, 77309411328⟩, 33, [], 33⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76485922066 77309411328 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 8299424 (mod 8388608): B = 76487498002 (mod 77309411328), clock 33, endpoint 1149904910 + 1162261467 z. -/
def route624 : Chain :=
  ⟨⟨76487498002, 77309411328⟩, 33, [], 33⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76487498002 77309411328 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 8299439 (mod 8388608): B = 76487636242 (mod 77309411328), clock 33, endpoint 1149906989 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨76487636242, 77309411328⟩, 33, [], 33⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76487636242 77309411328 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 8299477 (mod 8388608): B = 76487986450 (mod 77309411328), clock 33, endpoint 1149912254 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨76487986450, 77309411328⟩, 33, [], 33⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76487986450 77309411328 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 8299987 (mod 8388608): B = 76492686610 (mod 77309411328), clock 33, endpoint 3449948744 + 3486784401 z. -/
def route627 : Chain :=
  ⟨⟨76492686610, 77309411328⟩, 33, [], 33⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76492686610 77309411328 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 8300074 (mod 8388608): B = 76493488402 (mod 77309411328), clock 33, endpoint 31049864156 + 31381059609 z. -/
def route628 : Chain :=
  ⟨⟨76493488402, 77309411328⟩, 33, [], 33⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76493488402 77309411328 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 8300419 (mod 8388608): B = 76496667922 (mod 77309411328), clock 33, endpoint 10350384923 + 10460353203 z. -/
def route629 : Chain :=
  ⟨⟨76496667922, 77309411328⟩, 33, [], 33⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76496667922 77309411328 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 8301000 (mod 8388608): B = 76502022418 (mod 77309411328), clock 33, endpoint 31053328238 + 31381059609 z. -/
def route630 : Chain :=
  ⟨⟨76502022418, 77309411328⟩, 33, [], 33⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76502022418 77309411328 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 8301366 (mod 8388608): B = 76505395474 (mod 77309411328), clock 33, endpoint 3450521936 + 3486784401 z. -/
def route631 : Chain :=
  ⟨⟨76505395474, 77309411328⟩, 33, [], 33⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76505395474 77309411328 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 8301562 (mod 8388608): B = 76507201810 (mod 77309411328), clock 33, endpoint 3450603404 + 3486784401 z. -/
def route632 : Chain :=
  ⟨⟨76507201810, 77309411328⟩, 33, [], 33⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76507201810 77309411328 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 8301627 (mod 8388608): B = 76507800850 (mod 77309411328), clock 33, endpoint 3450630422 + 3486784401 z. -/
def route633 : Chain :=
  ⟨⟨76507800850, 77309411328⟩, 33, [], 33⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76507800850 77309411328 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 8301665 (mod 8388608): B = 76508151058 (mod 77309411328), clock 33, endpoint 3450646217 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨76508151058, 77309411328⟩, 33, [], 33⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76508151058 77309411328 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 8301888 (mod 8388608): B = 76510206226 (mod 77309411328), clock 33, endpoint 93169950509 + 94143178827 z. -/
def route635 : Chain :=
  ⟨⟨76510206226, 77309411328⟩, 33, [], 33⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76510206226 77309411328 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 8301969 (mod 8388608): B = 76510952722 (mod 77309411328), clock 33, endpoint 3450772577 + 3486784401 z. -/
def route636 : Chain :=
  ⟨⟨76510952722, 77309411328⟩, 33, [], 33⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76510952722 77309411328 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 8302670 (mod 8388608): B = 76517413138 (mod 77309411328), clock 33, endpoint 3451063952 + 3486784401 z. -/
def route637 : Chain :=
  ⟨⟨76517413138, 77309411328⟩, 33, [], 33⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76517413138 77309411328 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 8303122 (mod 8388608): B = 76521578770 (mod 77309411328), clock 33, endpoint 10353755486 + 10460353203 z. -/
def route638 : Chain :=
  ⟨⟨76521578770, 77309411328⟩, 33, [], 33⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76521578770 77309411328 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 8303580 (mod 8388608): B = 76525799698 (mod 77309411328), clock 33, endpoint 10354326599 + 10460353203 z. -/
def route639 : Chain :=
  ⟨⟨76525799698, 77309411328⟩, 33, [], 33⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76525799698 77309411328 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 8303656 (mod 8388608): B = 76526500114 (mod 77309411328), clock 33, endpoint 10354421369 + 10460353203 z. -/
def route640 : Chain :=
  ⟨⟨76526500114, 77309411328⟩, 33, [], 33⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76526500114 77309411328 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 8304131 (mod 8388608): B = 76530877714 (mod 77309411328), clock 33, endpoint 3451671227 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨76530877714, 77309411328⟩, 33, [], 33⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76530877714 77309411328 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 8304343 (mod 8388608): B = 76532831506 (mod 77309411328), clock 33, endpoint 31065834116 + 31381059609 z. -/
def route642 : Chain :=
  ⟨⟨76532831506, 77309411328⟩, 33, [], 33⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76532831506 77309411328 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 8304527 (mod 8388608): B = 76534527250 (mod 77309411328), clock 33, endpoint 383537315 + 387420489 z. -/
def route643 : Chain :=
  ⟨⟨76534527250, 77309411328⟩, 33, [], 33⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76534527250 77309411328 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 8304529 (mod 8388608): B = 76534545682 (mod 77309411328), clock 33, endpoint 1150612220 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨76534545682, 77309411328⟩, 33, [], 33⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76534545682 77309411328 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 8304552 (mod 8388608): B = 76534757650 (mod 77309411328), clock 33, endpoint 10355538656 + 10460353203 z. -/
def route645 : Chain :=
  ⟨⟨76534757650, 77309411328⟩, 33, [], 33⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76534757650 77309411328 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 8304974 (mod 8388608): B = 76538646802 (mod 77309411328), clock 33, endpoint 10356064877 + 10460353203 z. -/
def route646 : Chain :=
  ⟨⟨76538646802, 77309411328⟩, 33, [], 33⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76538646802 77309411328 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 8305056 (mod 8388608): B = 76539402514 (mod 77309411328), clock 33, endpoint 1150685237 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨76539402514, 77309411328⟩, 33, [], 33⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76539402514 77309411328 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 8305865 (mod 8388608): B = 76546858258 (mod 77309411328), clock 33, endpoint 383599109 + 387420489 z. -/
def route648 : Chain :=
  ⟨⟨76546858258, 77309411328⟩, 33, [], 33⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76546858258 77309411328 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 8306200 (mod 8388608): B = 76549945618 (mod 77309411328), clock 33, endpoint 3452531222 + 3486784401 z. -/
def route649 : Chain :=
  ⟨⟨76549945618, 77309411328⟩, 33, [], 33⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76549945618 77309411328 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 8306260 (mod 8388608): B = 76550498578 (mod 77309411328), clock 33, endpoint 3452556161 + 3486784401 z. -/
def route650 : Chain :=
  ⟨⟨76550498578, 77309411328⟩, 33, [], 33⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76550498578 77309411328 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 8306406 (mod 8388608): B = 76551844114 (mod 77309411328), clock 33, endpoint 10357850540 + 10460353203 z. -/
def route651 : Chain :=
  ⟨⟨76551844114, 77309411328⟩, 33, [], 33⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76551844114 77309411328 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 8306576 (mod 8388608): B = 76553410834 (mod 77309411328), clock 33, endpoint 1150895837 + 1162261467 z. -/
def route652 : Chain :=
  ⟨⟨76553410834, 77309411328⟩, 33, [], 33⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76553410834 77309411328 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 8306668 (mod 8388608): B = 76554258706 (mod 77309411328), clock 33, endpoint 10358177246 + 10460353203 z. -/
def route653 : Chain :=
  ⟨⟨76554258706, 77309411328⟩, 33, [], 33⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76554258706 77309411328 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 8306846 (mod 8388608): B = 76555899154 (mod 77309411328), clock 33, endpoint 3452799737 + 3486784401 z. -/
def route654 : Chain :=
  ⟨⟨76555899154, 77309411328⟩, 33, [], 33⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76555899154 77309411328 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 8307119 (mod 8388608): B = 76558415122 (mod 77309411328), clock 33, endpoint 383657024 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨76558415122, 77309411328⟩, 33, [], 33⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76558415122 77309411328 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 8307136 (mod 8388608): B = 76558571794 (mod 77309411328), clock 33, endpoint 1150973426 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨76558571794, 77309411328⟩, 33, [], 33⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76558571794 77309411328 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 8307157 (mod 8388608): B = 76558765330 (mod 77309411328), clock 33, endpoint 383658779 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨76558765330, 77309411328⟩, 33, [], 33⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76558765330 77309411328 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 8307297 (mod 8388608): B = 76560055570 (mod 77309411328), clock 33, endpoint 3452987198 + 3486784401 z. -/
def route658 : Chain :=
  ⟨⟨76560055570, 77309411328⟩, 33, [], 33⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76560055570 77309411328 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 8307425 (mod 8388608): B = 76561235218 (mod 77309411328), clock 33, endpoint 10359121205 + 10460353203 z. -/
def route659 : Chain :=
  ⟨⟨76561235218, 77309411328⟩, 33, [], 33⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76561235218 77309411328 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 8307511 (mod 8388608): B = 76562027794 (mod 77309411328), clock 33, endpoint 1151025383 + 1162261467 z. -/
def route660 : Chain :=
  ⟨⟨76562027794, 77309411328⟩, 33, [], 33⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76562027794 77309411328 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 8307777 (mod 8388608): B = 76564479250 (mod 77309411328), clock 33, endpoint 1151062238 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨76564479250, 77309411328⟩, 33, [], 33⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76564479250 77309411328 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 8307879 (mod 8388608): B = 76565419282 (mod 77309411328), clock 33, endpoint 383692124 + 387420489 z. -/
def route662 : Chain :=
  ⟨⟨76565419282, 77309411328⟩, 33, [], 33⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76565419282 77309411328 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 8308112 (mod 8388608): B = 76567566610 (mod 77309411328), clock 33, endpoint 3453325958 + 3486784401 z. -/
def route663 : Chain :=
  ⟨⟨76567566610, 77309411328⟩, 33, [], 33⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76567566610 77309411328 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 8308161 (mod 8388608): B = 76568018194 (mod 77309411328), clock 33, endpoint 31080116927 + 31381059609 z. -/
def route664 : Chain :=
  ⟨⟨76568018194, 77309411328⟩, 33, [], 33⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76568018194 77309411328 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 8308256 (mod 8388608): B = 76568893714 (mod 77309411328), clock 33, endpoint 10360157438 + 10460353203 z. -/
def route665 : Chain :=
  ⟨⟨76568893714, 77309411328⟩, 33, [], 33⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76568893714 77309411328 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 8308316 (mod 8388608): B = 76569446674 (mod 77309411328), clock 33, endpoint 10360232255 + 10460353203 z. -/
def route666 : Chain :=
  ⟨⟨76569446674, 77309411328⟩, 33, [], 33⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76569446674 77309411328 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 8308498 (mod 8388608): B = 76571123986 (mod 77309411328), clock 33, endpoint 31081377611 + 31381059609 z. -/
def route667 : Chain :=
  ⟨⟨76571123986, 77309411328⟩, 33, [], 33⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76571123986 77309411328 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 8308510 (mod 8388608): B = 76571234578 (mod 77309411328), clock 33, endpoint 383721266 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨76571234578, 77309411328⟩, 33, [], 33⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76571234578 77309411328 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 8308738 (mod 8388608): B = 76573335826 (mod 77309411328), clock 33, endpoint 383731796 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨76573335826, 77309411328⟩, 33, [], 33⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76573335826 77309411328 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 8309095 (mod 8388608): B = 76576625938 (mod 77309411328), clock 33, endpoint 3453734549 + 3486784401 z. -/
def route670 : Chain :=
  ⟨⟨76576625938, 77309411328⟩, 33, [], 33⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76576625938 77309411328 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 8309106 (mod 8388608): B = 76576727314 (mod 77309411328), clock 33, endpoint 3453739121 + 3486784401 z. -/
def route671 : Chain :=
  ⟨⟨76576727314, 77309411328⟩, 33, [], 33⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76576727314 77309411328 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 8309524 (mod 8388608): B = 76580579602 (mod 77309411328), clock 33, endpoint 3453912866 + 3486784401 z. -/
def route672 : Chain :=
  ⟨⟨76580579602, 77309411328⟩, 33, [], 33⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76580579602 77309411328 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 8309562 (mod 8388608): B = 76580929810 (mod 77309411328), clock 33, endpoint 3453928661 + 3486784401 z. -/
def route673 : Chain :=
  ⟨⟨76580929810, 77309411328⟩, 33, [], 33⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76580929810 77309411328 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 8309850 (mod 8388608): B = 76583584018 (mod 77309411328), clock 33, endpoint 3454048370 + 3486784401 z. -/
def route674 : Chain :=
  ⟨⟨76583584018, 77309411328⟩, 33, [], 33⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76583584018 77309411328 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 8309942 (mod 8388608): B = 76584431890 (mod 77309411328), clock 33, endpoint 3454086611 + 3486784401 z. -/
def route675 : Chain :=
  ⟨⟨76584431890, 77309411328⟩, 33, [], 33⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76584431890 77309411328 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 8310087 (mod 8388608): B = 76585768210 (mod 77309411328), clock 33, endpoint 1151382296 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨76585768210, 77309411328⟩, 33, [], 33⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76585768210 77309411328 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 8310309 (mod 8388608): B = 76587814162 (mod 77309411328), clock 33, endpoint 10362717470 + 10460353203 z. -/
def route677 : Chain :=
  ⟨⟨76587814162, 77309411328⟩, 33, [], 33⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76587814162 77309411328 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 8310317 (mod 8388608): B = 76587887890 (mod 77309411328), clock 33, endpoint 3454242482 + 3486784401 z. -/
def route678 : Chain :=
  ⟨⟨76587887890, 77309411328⟩, 33, [], 33⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76587887890 77309411328 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 8311171 (mod 8388608): B = 76595758354 (mod 77309411328), clock 33, endpoint 10363792358 + 10460353203 z. -/
def route679 : Chain :=
  ⟨⟨76595758354, 77309411328⟩, 33, [], 33⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76595758354 77309411328 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 8312075 (mod 8388608): B = 76604089618 (mod 77309411328), clock 33, endpoint 3454973210 + 3486784401 z. -/
def route680 : Chain :=
  ⟨⟨76604089618, 77309411328⟩, 33, [], 33⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76604089618 77309411328 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 8312317 (mod 8388608): B = 76606319890 (mod 77309411328), clock 33, endpoint 383897090 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨76606319890, 77309411328⟩, 33, [], 33⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76606319890 77309411328 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 8312426 (mod 8388608): B = 76607324434 (mod 77309411328), clock 33, endpoint 1151706368 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨76607324434, 77309411328⟩, 33, [], 33⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76607324434 77309411328 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 8312533 (mod 8388608): B = 76608310546 (mod 77309411328), clock 33, endpoint 127969022 + 129140163 z. -/
def route683 : Chain :=
  ⟨⟨76608310546, 77309411328⟩, 33, [], 33⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76608310546 77309411328 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 8312685 (mod 8388608): B = 76609711378 (mod 77309411328), clock 33, endpoint 3455226758 + 3486784401 z. -/
def route684 : Chain :=
  ⟨⟨76609711378, 77309411328⟩, 33, [], 33⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76609711378 77309411328 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 8312763 (mod 8388608): B = 76610430226 (mod 77309411328), clock 33, endpoint 1151753060 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨76610430226, 77309411328⟩, 33, [], 33⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76610430226 77309411328 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 8313257 (mod 8388608): B = 76614982930 (mod 77309411328), clock 33, endpoint 1151821505 + 1162261467 z. -/
def route686 : Chain :=
  ⟨⟨76614982930, 77309411328⟩, 33, [], 33⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76614982930 77309411328 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 8313440 (mod 8388608): B = 76616669458 (mod 77309411328), clock 33, endpoint 3455540579 + 3486784401 z. -/
def route687 : Chain :=
  ⟨⟨76616669458, 77309411328⟩, 33, [], 33⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76616669458 77309411328 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 8313610 (mod 8388608): B = 76618236178 (mod 77309411328), clock 33, endpoint 383956805 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨76618236178, 77309411328⟩, 33, [], 33⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76618236178 77309411328 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 8313709 (mod 8388608): B = 76619148562 (mod 77309411328), clock 33, endpoint 10366957172 + 10460353203 z. -/
def route689 : Chain :=
  ⟨⟨76619148562, 77309411328⟩, 33, [], 33⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76619148562 77309411328 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 8313778 (mod 8388608): B = 76619784466 (mod 77309411328), clock 33, endpoint 10367043212 + 10460353203 z. -/
def route690 : Chain :=
  ⟨⟨76619784466, 77309411328⟩, 33, [], 33⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76619784466 77309411328 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 8313990 (mod 8388608): B = 76621738258 (mod 77309411328), clock 33, endpoint 383974355 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨76621738258, 77309411328⟩, 33, [], 33⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76621738258 77309411328 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 8314522 (mod 8388608): B = 76626641170 (mod 77309411328), clock 33, endpoint 10367970959 + 10460353203 z. -/
def route692 : Chain :=
  ⟨⟨76626641170, 77309411328⟩, 33, [], 33⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76626641170 77309411328 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 8314549 (mod 8388608): B = 76626890002 (mod 77309411328), clock 33, endpoint 1152000515 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨76626890002, 77309411328⟩, 33, [], 33⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76626890002 77309411328 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 8314663 (mod 8388608): B = 76627940626 (mod 77309411328), clock 33, endpoint 1152016310 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨76627940626, 77309411328⟩, 33, [], 33⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76627940626 77309411328 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 8314705 (mod 8388608): B = 76628327698 (mod 77309411328), clock 33, endpoint 3456066386 + 3486784401 z. -/
def route695 : Chain :=
  ⟨⟨76628327698, 77309411328⟩, 33, [], 33⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76628327698 77309411328 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 8314729 (mod 8388608): B = 76628548882 (mod 77309411328), clock 33, endpoint 1152025454 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨76628548882, 77309411328⟩, 33, [], 33⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76628548882 77309411328 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 8314805 (mod 8388608): B = 76629249298 (mod 77309411328), clock 33, endpoint 1152035984 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨76629249298, 77309411328⟩, 33, [], 33⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76629249298 77309411328 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 8314881 (mod 8388608): B = 76629949714 (mod 77309411328), clock 33, endpoint 1152046514 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨76629949714, 77309411328⟩, 33, [], 33⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76629949714 77309411328 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 8314967 (mod 8388608): B = 76630742290 (mod 77309411328), clock 33, endpoint 1152058430 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨76630742290, 77309411328⟩, 33, [], 33⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76630742290 77309411328 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 8315071 (mod 8388608): B = 76631700754 (mod 77309411328), clock 33, endpoint 1152072839 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨76631700754, 77309411328⟩, 33, [], 33⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76631700754 77309411328 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 8315080 (mod 8388608): B = 76631783698 (mod 77309411328), clock 33, endpoint 3456222257 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨76631783698, 77309411328⟩, 33, [], 33⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76631783698 77309411328 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 8315109 (mod 8388608): B = 76632050962 (mod 77309411328), clock 33, endpoint 1152078104 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨76632050962, 77309411328⟩, 33, [], 33⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76632050962 77309411328 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 8315422 (mod 8388608): B = 76634935570 (mod 77309411328), clock 33, endpoint 3456364412 + 3486784401 z. -/
def route703 : Chain :=
  ⟨⟨76634935570, 77309411328⟩, 33, [], 33⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76634935570 77309411328 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 8315446 (mod 8388608): B = 76635156754 (mod 77309411328), clock 33, endpoint 1152124796 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨76635156754, 77309411328⟩, 33, [], 33⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76635156754 77309411328 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 8315522 (mod 8388608): B = 76635857170 (mod 77309411328), clock 33, endpoint 1152135326 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨76635857170, 77309411328⟩, 33, [], 33⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76635857170 77309411328 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 8315660 (mod 8388608): B = 76637128978 (mod 77309411328), clock 33, endpoint 31108170035 + 31381059609 z. -/
def route706 : Chain :=
  ⟨⟨76637128978, 77309411328⟩, 33, [], 33⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76637128978 77309411328 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 8315762 (mod 8388608): B = 76638069010 (mod 77309411328), clock 33, endpoint 31108551608 + 31381059609 z. -/
def route707 : Chain :=
  ⟨⟨76638069010, 77309411328⟩, 33, [], 33⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76638069010 77309411328 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 8316103 (mod 8388608): B = 76641211666 (mod 77309411328), clock 33, endpoint 384071942 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨76641211666, 77309411328⟩, 33, [], 33⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76641211666 77309411328 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 8316305 (mod 8388608): B = 76643073298 (mod 77309411328), clock 33, endpoint 10370194310 + 10460353203 z. -/
def route709 : Chain :=
  ⟨⟨76643073298, 77309411328⟩, 33, [], 33⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76643073298 77309411328 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 8316954 (mod 8388608): B = 76649054482 (mod 77309411328), clock 33, endpoint 3457001198 + 3486784401 z. -/
def route710 : Chain :=
  ⟨⟨76649054482, 77309411328⟩, 33, [], 33⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76649054482 77309411328 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 8317033 (mod 8388608): B = 76649782546 (mod 77309411328), clock 33, endpoint 10371102104 + 10460353203 z. -/
def route711 : Chain :=
  ⟨⟨76649782546, 77309411328⟩, 33, [], 33⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76649782546 77309411328 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 8317374 (mod 8388608): B = 76652925202 (mod 77309411328), clock 33, endpoint 1152391925 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨76652925202, 77309411328⟩, 33, [], 33⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76652925202 77309411328 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 8317497 (mod 8388608): B = 76654058770 (mod 77309411328), clock 33, endpoint 3457226900 + 3486784401 z. -/
def route713 : Chain :=
  ⟨⟨76654058770, 77309411328⟩, 33, [], 33⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76654058770 77309411328 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 8317509 (mod 8388608): B = 76654169362 (mod 77309411328), clock 33, endpoint 384136877 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨76654169362, 77309411328⟩, 33, [], 33⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76654169362 77309411328 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 8317711 (mod 8388608): B = 76656030994 (mod 77309411328), clock 33, endpoint 10371947555 + 10460353203 z. -/
def route715 : Chain :=
  ⟨⟨76656030994, 77309411328⟩, 33, [], 33⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76656030994 77309411328 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 8317715 (mod 8388608): B = 76656067858 (mod 77309411328), clock 33, endpoint 10371952538 + 10460353203 z. -/
def route716 : Chain :=
  ⟨⟨76656067858, 77309411328⟩, 33, [], 33⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76656067858 77309411328 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 8317785 (mod 8388608): B = 76656712978 (mod 77309411328), clock 33, endpoint 3457346609 + 3486784401 z. -/
def route717 : Chain :=
  ⟨⟨76656712978, 77309411328⟩, 33, [], 33⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76656712978 77309411328 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 8317825 (mod 8388608): B = 76657081618 (mod 77309411328), clock 33, endpoint 10372089710 + 10460353203 z. -/
def route718 : Chain :=
  ⟨⟨76657081618, 77309411328⟩, 33, [], 33⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76657081618 77309411328 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 8318532 (mod 8388608): B = 76663597330 (mod 77309411328), clock 33, endpoint 10372971314 + 10460353203 z. -/
def route719 : Chain :=
  ⟨⟨76663597330, 77309411328⟩, 33, [], 33⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76663597330 77309411328 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 8318798 (mod 8388608): B = 76666048786 (mod 77309411328), clock 33, endpoint 10373303009 + 10460353203 z. -/
def route720 : Chain :=
  ⟨⟨76666048786, 77309411328⟩, 33, [], 33⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76666048786 77309411328 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 8319068 (mod 8388608): B = 76668537106 (mod 77309411328), clock 33, endpoint 10373639690 + 10460353203 z. -/
def route721 : Chain :=
  ⟨⟨76668537106, 77309411328⟩, 33, [], 33⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76668537106 77309411328 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 8319240 (mod 8388608): B = 76670122258 (mod 77309411328), clock 33, endpoint 10373854169 + 10460353203 z. -/
def route722 : Chain :=
  ⟨⟨76670122258, 77309411328⟩, 33, [], 33⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76670122258 77309411328 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 8319550 (mod 8388608): B = 76672979218 (mod 77309411328), clock 33, endpoint 3458080244 + 3486784401 z. -/
def route723 : Chain :=
  ⟨⟨76672979218, 77309411328⟩, 33, [], 33⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76672979218 77309411328 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 8319903 (mod 8388608): B = 76676232466 (mod 77309411328), clock 33, endpoint 384247442 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨76676232466, 77309411328⟩, 33, [], 33⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76676232466 77309411328 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 8320029 (mod 8388608): B = 76677393682 (mod 77309411328), clock 33, endpoint 1152759782 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨76677393682, 77309411328⟩, 33, [], 33⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76677393682 77309411328 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 8320189 (mod 8388608): B = 76678868242 (mod 77309411328), clock 33, endpoint 3458345849 + 3486784401 z. -/
def route726 : Chain :=
  ⟨⟨76678868242, 77309411328⟩, 33, [], 33⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76678868242 77309411328 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 8320247 (mod 8388608): B = 76679402770 (mod 77309411328), clock 33, endpoint 1152789986 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨76679402770, 77309411328⟩, 33, [], 33⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76679402770 77309411328 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 8320346 (mod 8388608): B = 76680315154 (mod 77309411328), clock 33, endpoint 10375233320 + 10460353203 z. -/
def route728 : Chain :=
  ⟨⟨76680315154, 77309411328⟩, 33, [], 33⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76680315154 77309411328 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 8320361 (mod 8388608): B = 76680453394 (mod 77309411328), clock 33, endpoint 1152805781 + 1162261467 z. -/
def route729 : Chain :=
  ⟨⟨76680453394, 77309411328⟩, 33, [], 33⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76680453394 77309411328 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 8320397 (mod 8388608): B = 76680785170 (mod 77309411328), clock 33, endpoint 384270257 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨76680785170, 77309411328⟩, 33, [], 33⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76680785170 77309411328 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 8320446 (mod 8388608): B = 76681236754 (mod 77309411328), clock 33, endpoint 3458452673 + 3486784401 z. -/
def route731 : Chain :=
  ⟨⟨76681236754, 77309411328⟩, 33, [], 33⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76681236754 77309411328 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 8320701 (mod 8388608): B = 76683586834 (mod 77309411328), clock 33, endpoint 384284297 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨76683586834, 77309411328⟩, 33, [], 33⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76683586834 77309411328 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 8320926 (mod 8388608): B = 76685660434 (mod 77309411328), clock 33, endpoint 1152884063 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨76685660434, 77309411328⟩, 33, [], 33⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76685660434 77309411328 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 8321040 (mod 8388608): B = 76686711058 (mod 77309411328), clock 33, endpoint 1152899858 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨76686711058, 77309411328⟩, 33, [], 33⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76686711058 77309411328 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 8321279 (mod 8388608): B = 76688913682 (mod 77309411328), clock 33, endpoint 384310991 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨76688913682, 77309411328⟩, 33, [], 33⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76688913682 77309411328 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 8321471 (mod 8388608): B = 76690683154 (mod 77309411328), clock 33, endpoint 3458878721 + 3486784401 z. -/
def route736 : Chain :=
  ⟨⟨76690683154, 77309411328⟩, 33, [], 33⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76690683154 77309411328 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 8321690 (mod 8388608): B = 76692701458 (mod 77309411328), clock 33, endpoint 3458969750 + 3486784401 z. -/
def route737 : Chain :=
  ⟨⟨76692701458, 77309411328⟩, 33, [], 33⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76692701458 77309411328 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 8321813 (mod 8388608): B = 76693835026 (mod 77309411328), clock 33, endpoint 3459020876 + 3486784401 z. -/
def route738 : Chain :=
  ⟨⟨76693835026, 77309411328⟩, 33, [], 33⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76693835026 77309411328 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 8321925 (mod 8388608): B = 76694867218 (mod 77309411328), clock 33, endpoint 384340826 + 387420489 z. -/
def route739 : Chain :=
  ⟨⟨76694867218, 77309411328⟩, 33, [], 33⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76694867218 77309411328 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 8322039 (mod 8388608): B = 76695917842 (mod 77309411328), clock 33, endpoint 384346091 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨76695917842, 77309411328⟩, 33, [], 33⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76695917842 77309411328 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 8322335 (mod 8388608): B = 76698645778 (mod 77309411328), clock 33, endpoint 384359762 + 387420489 z. -/
def route741 : Chain :=
  ⟨⟨76698645778, 77309411328⟩, 33, [], 33⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76698645778 77309411328 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 8322639 (mod 8388608): B = 76701447442 (mod 77309411328), clock 33, endpoint 384373802 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨76701447442, 77309411328⟩, 33, [], 33⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76701447442 77309411328 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 8322664 (mod 8388608): B = 76701677842 (mod 77309411328), clock 33, endpoint 1153124867 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨76701677842, 77309411328⟩, 33, [], 33⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76701677842 77309411328 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 8322750 (mod 8388608): B = 76702470418 (mod 77309411328), clock 33, endpoint 1153136783 + 1162261467 z. -/
def route744 : Chain :=
  ⟨⟨76702470418, 77309411328⟩, 33, [], 33⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76702470418 77309411328 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 8322792 (mod 8388608): B = 76702857490 (mod 77309411328), clock 33, endpoint 3459427805 + 3486784401 z. -/
def route745 : Chain :=
  ⟨⟨76702857490, 77309411328⟩, 33, [], 33⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76702857490 77309411328 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 8322977 (mod 8388608): B = 76704562450 (mod 77309411328), clock 33, endpoint 3459504701 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨76704562450, 77309411328⟩, 33, [], 33⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76704562450 77309411328 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 8323189 (mod 8388608): B = 76706516242 (mod 77309411328), clock 33, endpoint 3459592820 + 3486784401 z. -/
def route747 : Chain :=
  ⟨⟨76706516242, 77309411328⟩, 33, [], 33⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76706516242 77309411328 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 8323257 (mod 8388608): B = 76707142930 (mod 77309411328), clock 33, endpoint 10378863254 + 10460353203 z. -/
def route748 : Chain :=
  ⟨⟨76707142930, 77309411328⟩, 33, [], 33⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76707142930 77309411328 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 8323265 (mod 8388608): B = 76707216658 (mod 77309411328), clock 33, endpoint 3459624410 + 3486784401 z. -/
def route749 : Chain :=
  ⟨⟨76707216658, 77309411328⟩, 33, [], 33⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76707216658 77309411328 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 8323397 (mod 8388608): B = 76708433170 (mod 77309411328), clock 33, endpoint 31137113486 + 31381059609 z. -/
def route750 : Chain :=
  ⟨⟨76708433170, 77309411328⟩, 33, [], 33⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76708433170 77309411328 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 8323419 (mod 8388608): B = 76708635922 (mod 77309411328), clock 33, endpoint 1153229474 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨76708635922, 77309411328⟩, 33, [], 33⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76708635922 77309411328 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 8323746 (mod 8388608): B = 76711649554 (mod 77309411328), clock 33, endpoint 93415257200 + 94143178827 z. -/
def route752 : Chain :=
  ⟨⟨76711649554, 77309411328⟩, 33, [], 33⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76711649554 77309411328 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 8323962 (mod 8388608): B = 76713640210 (mod 77309411328), clock 33, endpoint 384434903 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨76713640210, 77309411328⟩, 33, [], 33⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76713640210 77309411328 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 8324014 (mod 8388608): B = 76714119442 (mod 77309411328), clock 33, endpoint 10379807210 + 10460353203 z. -/
def route754 : Chain :=
  ⟨⟨76714119442, 77309411328⟩, 33, [], 33⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76714119442 77309411328 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 8324430 (mod 8388608): B = 76717953298 (mod 77309411328), clock 33, endpoint 10380325952 + 10460353203 z. -/
def route755 : Chain :=
  ⟨⟨76717953298, 77309411328⟩, 33, [], 33⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76717953298 77309411328 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 8324563 (mod 8388608): B = 76719179026 (mod 77309411328), clock 33, endpoint 3460163933 + 3486784401 z. -/
def route756 : Chain :=
  ⟨⟨76719179026, 77309411328⟩, 33, [], 33⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76719179026 77309411328 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 8324781 (mod 8388608): B = 76721188114 (mod 77309411328), clock 33, endpoint 10380763637 + 10460353203 z. -/
def route757 : Chain :=
  ⟨⟨76721188114, 77309411328⟩, 33, [], 33⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76721188114 77309411328 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 8324889 (mod 8388608): B = 76722183442 (mod 77309411328), clock 33, endpoint 3460299437 + 3486784401 z. -/
def route758 : Chain :=
  ⟨⟨76722183442, 77309411328⟩, 33, [], 33⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76722183442 77309411328 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 8325135 (mod 8388608): B = 76724450578 (mod 77309411328), clock 33, endpoint 128163026 + 129140163 z. -/
def route759 : Chain :=
  ⟨⟨76724450578, 77309411328⟩, 33, [], 33⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76724450578 77309411328 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 8325727 (mod 8388608): B = 76729906450 (mod 77309411328), clock 33, endpoint 1153549253 + 1162261467 z. -/
def route760 : Chain :=
  ⟨⟨76729906450, 77309411328⟩, 33, [], 33⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76729906450 77309411328 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 8325761 (mod 8388608): B = 76730219794 (mod 77309411328), clock 33, endpoint 10381985669 + 10460353203 z. -/
def route761 : Chain :=
  ⟨⟨76730219794, 77309411328⟩, 33, [], 33⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76730219794 77309411328 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 8325888 (mod 8388608): B = 76731390226 (mod 77309411328), clock 33, endpoint 3460714679 + 3486784401 z. -/
def route762 : Chain :=
  ⟨⟨76731390226, 77309411328⟩, 33, [], 33⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76731390226 77309411328 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 8326491 (mod 8388608): B = 76736947474 (mod 77309411328), clock 33, endpoint 3460965320 + 3486784401 z. -/
def route763 : Chain :=
  ⟨⟨76736947474, 77309411328⟩, 33, [], 33⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76736947474 77309411328 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 8326697 (mod 8388608): B = 76738845970 (mod 77309411328), clock 33, endpoint 10383152834 + 10460353203 z. -/
def route764 : Chain :=
  ⟨⟨76738845970, 77309411328⟩, 33, [], 33⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76738845970 77309411328 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 8326729 (mod 8388608): B = 76739140882 (mod 77309411328), clock 33, endpoint 3461064248 + 3486784401 z. -/
def route765 : Chain :=
  ⟨⟨76739140882, 77309411328⟩, 33, [], 33⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76739140882 77309411328 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 8326885 (mod 8388608): B = 76740578578 (mod 77309411328), clock 33, endpoint 10383387266 + 10460353203 z. -/
def route766 : Chain :=
  ⟨⟨76740578578, 77309411328⟩, 33, [], 33⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76740578578 77309411328 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 8327246 (mod 8388608): B = 76743905554 (mod 77309411328), clock 33, endpoint 3461279141 + 3486784401 z. -/
def route767 : Chain :=
  ⟨⟨76743905554, 77309411328⟩, 33, [], 33⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76743905554 77309411328 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 8327322 (mod 8388608): B = 76744605970 (mod 77309411328), clock 33, endpoint 3461310731 + 3486784401 z. -/
def route768 : Chain :=
  ⟨⟨76744605970, 77309411328⟩, 33, [], 33⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76744605970 77309411328 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 8327470 (mod 8388608): B = 76745969938 (mod 77309411328), clock 33, endpoint 1153790750 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨76745969938, 77309411328⟩, 33, [], 33⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76745969938 77309411328 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 8327838 (mod 8388608): B = 76749361426 (mod 77309411328), clock 33, endpoint 3461525210 + 3486784401 z. -/
def route770 : Chain :=
  ⟨⟨76749361426, 77309411328⟩, 33, [], 33⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76749361426 77309411328 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 8327840 (mod 8388608): B = 76749379858 (mod 77309411328), clock 33, endpoint 1153842014 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨76749379858, 77309411328⟩, 33, [], 33⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76749379858 77309411328 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 8327934 (mod 8388608): B = 76750246162 (mod 77309411328), clock 33, endpoint 3461565113 + 3486784401 z. -/
def route772 : Chain :=
  ⟨⟨76750246162, 77309411328⟩, 33, [], 33⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76750246162 77309411328 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 8328281 (mod 8388608): B = 76753444114 (mod 77309411328), clock 33, endpoint 10385128037 + 10460353203 z. -/
def route773 : Chain :=
  ⟨⟨76753444114, 77309411328⟩, 33, [], 33⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76753444114 77309411328 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 8328365 (mod 8388608): B = 76754218258 (mod 77309411328), clock 33, endpoint 3461744261 + 3486784401 z. -/
def route774 : Chain :=
  ⟨⟨76754218258, 77309411328⟩, 33, [], 33⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76754218258 77309411328 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 8328477 (mod 8388608): B = 76755250450 (mod 77309411328), clock 33, endpoint 3461790818 + 3486784401 z. -/
def route775 : Chain :=
  ⟨⟨76755250450, 77309411328⟩, 33, [], 33⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76755250450 77309411328 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 8328479 (mod 8388608): B = 76755268882 (mod 77309411328), clock 33, endpoint 128214506 + 129140163 z. -/
def route776 : Chain :=
  ⟨⟨76755268882, 77309411328⟩, 33, [], 33⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76755268882 77309411328 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 8328486 (mod 8388608): B = 76755333394 (mod 77309411328), clock 33, endpoint 1153931519 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨76755333394, 77309411328⟩, 33, [], 33⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76755333394 77309411328 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 8328512 (mod 8388608): B = 76755573010 (mod 77309411328), clock 33, endpoint 31156248260 + 31381059609 z. -/
def route778 : Chain :=
  ⟨⟨76755573010, 77309411328⟩, 33, [], 33⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76755573010 77309411328 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 8328517 (mod 8388608): B = 76755619090 (mod 77309411328), clock 33, endpoint 3461807441 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨76755619090, 77309411328⟩, 33, [], 33⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76755619090 77309411328 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 8328591 (mod 8388608): B = 76756301074 (mod 77309411328), clock 33, endpoint 3461838203 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨76756301074, 77309411328⟩, 33, [], 33⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76756301074 77309411328 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 8328642 (mod 8388608): B = 76756771090 (mod 77309411328), clock 33, endpoint 3461859398 + 3486784401 z. -/
def route781 : Chain :=
  ⟨⟨76756771090, 77309411328⟩, 33, [], 33⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76756771090 77309411328 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 8329012 (mod 8388608): B = 76760181010 (mod 77309411328), clock 33, endpoint 10386039572 + 10460353203 z. -/
def route782 : Chain :=
  ⟨⟨76760181010, 77309411328⟩, 33, [], 33⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76760181010 77309411328 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 8329304 (mod 8388608): B = 76762872082 (mod 77309411328), clock 33, endpoint 10386403688 + 10460353203 z. -/
def route783 : Chain :=
  ⟨⟨76762872082, 77309411328⟩, 33, [], 33⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76762872082 77309411328 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 8329391 (mod 8388608): B = 76763673874 (mod 77309411328), clock 33, endpoint 128228546 + 129140163 z. -/
def route784 : Chain :=
  ⟨⟨76763673874, 77309411328⟩, 33, [], 33⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76763673874 77309411328 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 8329534 (mod 8388608): B = 76764991762 (mod 77309411328), clock 33, endpoint 1154076722 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨76764991762, 77309411328⟩, 33, [], 33⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76764991762 77309411328 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 8329541 (mod 8388608): B = 76765056274 (mod 77309411328), clock 33, endpoint 10386699221 + 10460353203 z. -/
def route786 : Chain :=
  ⟨⟨76765056274, 77309411328⟩, 33, [], 33⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76765056274 77309411328 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 8329886 (mod 8388608): B = 76768235794 (mod 77309411328), clock 33, endpoint 31161388277 + 31381059609 z. -/
def route787 : Chain :=
  ⟨⟨76768235794, 77309411328⟩, 33, [], 33⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76768235794 77309411328 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 8329887 (mod 8388608): B = 76768245010 (mod 77309411328), clock 33, endpoint 1154125631 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨76768245010, 77309411328⟩, 33, [], 33⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76768245010 77309411328 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 8330001 (mod 8388608): B = 76769295634 (mod 77309411328), clock 33, endpoint 1154141426 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨76769295634, 77309411328⟩, 33, [], 33⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76769295634 77309411328 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 8330115 (mod 8388608): B = 76770346258 (mod 77309411328), clock 33, endpoint 1154157221 + 1162261467 z. -/
def route790 : Chain :=
  ⟨⟨76770346258, 77309411328⟩, 33, [], 33⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76770346258 77309411328 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 8330157 (mod 8388608): B = 76770733330 (mod 77309411328), clock 33, endpoint 3462489119 + 3486784401 z. -/
def route791 : Chain :=
  ⟨⟨76770733330, 77309411328⟩, 33, [], 33⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76770733330 77309411328 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 8330354 (mod 8388608): B = 76772548882 (mod 77309411328), clock 33, endpoint 10387713008 + 10460353203 z. -/
def route792 : Chain :=
  ⟨⟨76772548882, 77309411328⟩, 33, [], 33⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76772548882 77309411328 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 8330402 (mod 8388608): B = 76772991250 (mod 77309411328), clock 33, endpoint 31163318588 + 31381059609 z. -/
def route793 : Chain :=
  ⟨⟨76772991250, 77309411328⟩, 33, [], 33⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76772991250 77309411328 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 8330423 (mod 8388608): B = 76773184786 (mod 77309411328), clock 33, endpoint 3462599684 + 3486784401 z. -/
def route794 : Chain :=
  ⟨⟨76773184786, 77309411328⟩, 33, [], 33⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76773184786 77309411328 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 8330599 (mod 8388608): B = 76774806802 (mod 77309411328), clock 33, endpoint 1154224280 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨76774806802, 77309411328⟩, 33, [], 33⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76774806802 77309411328 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 8330609 (mod 8388608): B = 76774898962 (mod 77309411328), clock 33, endpoint 1154225666 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨76774898962, 77309411328⟩, 33, [], 33⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76774898962 77309411328 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 8330689 (mod 8388608): B = 76775636242 (mod 77309411328), clock 33, endpoint 3462710249 + 3486784401 z. -/
def route797 : Chain :=
  ⟨⟨76775636242, 77309411328⟩, 33, [], 33⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76775636242 77309411328 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 8330764 (mod 8388608): B = 76776327442 (mod 77309411328), clock 33, endpoint 31164672797 + 31381059609 z. -/
def route798 : Chain :=
  ⟨⟨76776327442, 77309411328⟩, 33, [], 33⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76776327442 77309411328 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 8330950 (mod 8388608): B = 76778041618 (mod 77309411328), clock 33, endpoint 3462818735 + 3486784401 z. -/
def route799 : Chain :=
  ⟨⟨76778041618, 77309411328⟩, 33, [], 33⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76778041618 77309411328 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 8331093 (mod 8388608): B = 76779359506 (mod 77309411328), clock 33, endpoint 1154292725 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨76779359506, 77309411328⟩, 33, [], 33⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76779359506 77309411328 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 8331102 (mod 8388608): B = 76779442450 (mod 77309411328), clock 33, endpoint 3462881915 + 3486784401 z. -/
def route801 : Chain :=
  ⟨⟨76779442450, 77309411328⟩, 33, [], 33⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76779442450 77309411328 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 8331103 (mod 8388608): B = 76779451666 (mod 77309411328), clock 33, endpoint 1154294111 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨76779451666, 77309411328⟩, 33, [], 33⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76779451666 77309411328 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 8331129 (mod 8388608): B = 76779691282 (mod 77309411328), clock 33, endpoint 93498114692 + 94143178827 z. -/
def route803 : Chain :=
  ⟨⟨76779691282, 77309411328⟩, 33, [], 33⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76779691282 77309411328 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 8331141 (mod 8388608): B = 76779801874 (mod 77309411328), clock 33, endpoint 1154299376 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨76779801874, 77309411328⟩, 33, [], 33⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76779801874 77309411328 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 8331154 (mod 8388608): B = 76779921682 (mod 77309411328), clock 33, endpoint 10388710586 + 10460353203 z. -/
def route805 : Chain :=
  ⟨⟨76779921682, 77309411328⟩, 33, [], 33⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76779921682 77309411328 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 8331200 (mod 8388608): B = 76780345618 (mod 77309411328), clock 33, endpoint 3462922649 + 3486784401 z. -/
def route806 : Chain :=
  ⟨⟨76780345618, 77309411328⟩, 33, [], 33⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76780345618 77309411328 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 8331316 (mod 8388608): B = 76781414674 (mod 77309411328), clock 33, endpoint 1154323622 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨76781414674, 77309411328⟩, 33, [], 33⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76781414674 77309411328 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 8331745 (mod 8388608): B = 76785368338 (mod 77309411328), clock 33, endpoint 384794354 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨76785368338, 77309411328⟩, 33, [], 33⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76785368338 77309411328 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 8331833 (mod 8388608): B = 76786179346 (mod 77309411328), clock 33, endpoint 93506015513 + 94143178827 z. -/
def route809 : Chain :=
  ⟨⟨76786179346, 77309411328⟩, 33, [], 33⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76786179346 77309411328 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 8332417 (mod 8388608): B = 76791561490 (mod 77309411328), clock 33, endpoint 31170856529 + 31381059609 z. -/
def route810 : Chain :=
  ⟨⟨76791561490, 77309411328⟩, 33, [], 33⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76791561490 77309411328 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 8332532 (mod 8388608): B = 76792621330 (mod 77309411328), clock 33, endpoint 10390428911 + 10460353203 z. -/
def route811 : Chain :=
  ⟨⟨76792621330, 77309411328⟩, 33, [], 33⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76792621330 77309411328 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 8332574 (mod 8388608): B = 76793008402 (mod 77309411328), clock 33, endpoint 31171443860 + 31381059609 z. -/
def route812 : Chain :=
  ⟨⟨76793008402, 77309411328⟩, 33, [], 33⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76793008402 77309411328 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 8332579 (mod 8388608): B = 76793054482 (mod 77309411328), clock 33, endpoint 10390487519 + 10460353203 z. -/
def route813 : Chain :=
  ⟨⟨76793054482, 77309411328⟩, 33, [], 33⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76793054482 77309411328 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 8332824 (mod 8388608): B = 76795312402 (mod 77309411328), clock 33, endpoint 3463597676 + 3486784401 z. -/
def route814 : Chain :=
  ⟨⟨76795312402, 77309411328⟩, 33, [], 33⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76795312402 77309411328 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 8332880 (mod 8388608): B = 76795828498 (mod 77309411328), clock 33, endpoint 128282258 + 129140163 z. -/
def route815 : Chain :=
  ⟨⟨76795828498, 77309411328⟩, 33, [], 33⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76795828498 77309411328 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 8332897 (mod 8388608): B = 76795985170 (mod 77309411328), clock 33, endpoint 10390884059 + 10460353203 z. -/
def route816 : Chain :=
  ⟨⟨76795985170, 77309411328⟩, 33, [], 33⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76795985170 77309411328 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 8332914 (mod 8388608): B = 76796141842 (mod 77309411328), clock 33, endpoint 10390905254 + 10460353203 z. -/
def route817 : Chain :=
  ⟨⟨76796141842, 77309411328⟩, 33, [], 33⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76796141842 77309411328 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 8333090 (mod 8388608): B = 76797763858 (mod 77309411328), clock 33, endpoint 3463708241 + 3486784401 z. -/
def route818 : Chain :=
  ⟨⟨76797763858, 77309411328⟩, 33, [], 33⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76797763858 77309411328 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 8333125 (mod 8388608): B = 76798086418 (mod 77309411328), clock 33, endpoint 10391168369 + 10460353203 z. -/
def route819 : Chain :=
  ⟨⟨76798086418, 77309411328⟩, 33, [], 33⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76798086418 77309411328 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 8333156 (mod 8388608): B = 76798372114 (mod 77309411328), clock 33, endpoint 10391207021 + 10460353203 z. -/
def route820 : Chain :=
  ⟨⟨76798372114, 77309411328⟩, 33, [], 33⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76798372114 77309411328 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 8333253 (mod 8388608): B = 76799266066 (mod 77309411328), clock 33, endpoint 3463775993 + 3486784401 z. -/
def route821 : Chain :=
  ⟨⟨76799266066, 77309411328⟩, 33, [], 33⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76799266066 77309411328 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 8333416 (mod 8388608): B = 76800768274 (mod 77309411328), clock 33, endpoint 3463843745 + 3486784401 z. -/
def route822 : Chain :=
  ⟨⟨76800768274, 77309411328⟩, 33, [], 33⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76800768274 77309411328 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 8334308 (mod 8388608): B = 76808988946 (mod 77309411328), clock 33, endpoint 10392643532 + 10460353203 z. -/
def route823 : Chain :=
  ⟨⟨76808988946, 77309411328⟩, 33, [], 33⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76808988946 77309411328 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 8334367 (mod 8388608): B = 76809532690 (mod 77309411328), clock 33, endpoint 384915449 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨76809532690, 77309411328⟩, 33, [], 33⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76809532690 77309411328 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 8334702 (mod 8388608): B = 76812620050 (mod 77309411328), clock 33, endpoint 3464378282 + 3486784401 z. -/
def route825 : Chain :=
  ⟨⟨76812620050, 77309411328⟩, 33, [], 33⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76812620050 77309411328 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 8334890 (mod 8388608): B = 76814352658 (mod 77309411328), clock 33, endpoint 31180107809 + 31381059609 z. -/
def route826 : Chain :=
  ⟨⟨76814352658, 77309411328⟩, 33, [], 33⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76814352658 77309411328 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 8335519 (mod 8388608): B = 76820149522 (mod 77309411328), clock 33, endpoint 1154905958 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨76820149522, 77309411328⟩, 33, [], 33⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76820149522 77309411328 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 8335565 (mod 8388608): B = 76820573458 (mod 77309411328), clock 33, endpoint 3464736992 + 3486784401 z. -/
def route828 : Chain :=
  ⟨⟨76820573458, 77309411328⟩, 33, [], 33⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76820573458 77309411328 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 8335682 (mod 8388608): B = 76821651730 (mod 77309411328), clock 33, endpoint 10394356871 + 10460353203 z. -/
def route829 : Chain :=
  ⟨⟨76821651730, 77309411328⟩, 33, [], 33⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76821651730 77309411328 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 8335735 (mod 8388608): B = 76822140178 (mod 77309411328), clock 33, endpoint 384978629 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨76822140178, 77309411328⟩, 33, [], 33⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76822140178 77309411328 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 8335825 (mod 8388608): B = 76822969618 (mod 77309411328), clock 33, endpoint 10394535188 + 10460353203 z. -/
def route831 : Chain :=
  ⟨⟨76822969618, 77309411328⟩, 33, [], 33⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76822969618 77309411328 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 8336132 (mod 8388608): B = 76825798930 (mod 77309411328), clock 33, endpoint 31184754023 + 31381059609 z. -/
def route832 : Chain :=
  ⟨⟨76825798930, 77309411328⟩, 33, [], 33⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76825798930 77309411328 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 8336269 (mod 8388608): B = 76827061522 (mod 77309411328), clock 33, endpoint 1155009872 + 1162261467 z. -/
def route833 : Chain :=
  ⟨⟨76827061522, 77309411328⟩, 33, [], 33⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76827061522 77309411328 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 8336452 (mod 8388608): B = 76828748050 (mod 77309411328), clock 33, endpoint 3465105680 + 3486784401 z. -/
def route834 : Chain :=
  ⟨⟨76828748050, 77309411328⟩, 33, [], 33⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76828748050 77309411328 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 8336507 (mod 8388608): B = 76829254930 (mod 77309411328), clock 33, endpoint 10395385622 + 10460353203 z. -/
def route835 : Chain :=
  ⟨⟨76829254930, 77309411328⟩, 33, [], 33⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76829254930 77309411328 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 8336528 (mod 8388608): B = 76829448466 (mod 77309411328), clock 33, endpoint 3465137270 + 3486784401 z. -/
def route836 : Chain :=
  ⟨⟨76829448466, 77309411328⟩, 33, [], 33⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76829448466 77309411328 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 8336682 (mod 8388608): B = 76830867730 (mod 77309411328), clock 33, endpoint 1155067094 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨76830867730, 77309411328⟩, 33, [], 33⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76830867730 77309411328 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 8337028 (mod 8388608): B = 76834056466 (mod 77309411328), clock 33, endpoint 31188105881 + 31381059609 z. -/
def route838 : Chain :=
  ⟨⟨76834056466, 77309411328⟩, 33, [], 33⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76834056466 77309411328 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 8337207 (mod 8388608): B = 76835706130 (mod 77309411328), clock 33, endpoint 3465419501 + 3486784401 z. -/
def route839 : Chain :=
  ⟨⟨76835706130, 77309411328⟩, 33, [], 33⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76835706130 77309411328 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 8337218 (mod 8388608): B = 76835807506 (mod 77309411328), clock 33, endpoint 31188816659 + 31381059609 z. -/
def route840 : Chain :=
  ⟨⟨76835807506, 77309411328⟩, 33, [], 33⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76835807506 77309411328 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 8337643 (mod 8388608): B = 76839724306 (mod 77309411328), clock 33, endpoint 385066748 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨76839724306, 77309411328⟩, 33, [], 33⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76839724306 77309411328 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 8337956 (mod 8388608): B = 76842608914 (mod 77309411328), clock 33, endpoint 10397192483 + 10460353203 z. -/
def route842 : Chain :=
  ⟨⟨76842608914, 77309411328⟩, 33, [], 33⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76842608914 77309411328 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 8337989 (mod 8388608): B = 76842913042 (mod 77309411328), clock 33, endpoint 1155248183 + 1162261467 z. -/
def route843 : Chain :=
  ⟨⟨76842913042, 77309411328⟩, 33, [], 33⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76842913042 77309411328 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 8338686 (mod 8388608): B = 76849336594 (mod 77309411328), clock 33, endpoint 1155344753 + 1162261467 z. -/
def route844 : Chain :=
  ⟨⟨76849336594, 77309411328⟩, 33, [], 33⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76849336594 77309411328 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 8338821 (mod 8388608): B = 76850580754 (mod 77309411328), clock 33, endpoint 385121153 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨76850580754, 77309411328⟩, 33, [], 33⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76850580754 77309411328 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 8339113 (mod 8388608): B = 76853271826 (mod 77309411328), clock 33, endpoint 3466211744 + 3486784401 z. -/
def route846 : Chain :=
  ⟨⟨76853271826, 77309411328⟩, 33, [], 33⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76853271826 77309411328 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 8339241 (mod 8388608): B = 76854451474 (mod 77309411328), clock 33, endpoint 10398794843 + 10460353203 z. -/
def route847 : Chain :=
  ⟨⟨76854451474, 77309411328⟩, 33, [], 33⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76854451474 77309411328 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 8339794 (mod 8388608): B = 76859547922 (mod 77309411328), clock 33, endpoint 385166090 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨76859547922, 77309411328⟩, 33, [], 33⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76859547922 77309411328 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 8339946 (mod 8388608): B = 76860948754 (mod 77309411328), clock 33, endpoint 385173110 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨76860948754, 77309411328⟩, 33, [], 33⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76860948754 77309411328 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 8340110 (mod 8388608): B = 76862460178 (mod 77309411328), clock 33, endpoint 10399878461 + 10460353203 z. -/
def route850 : Chain :=
  ⟨⟨76862460178, 77309411328⟩, 33, [], 33⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76862460178 77309411328 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 8340228 (mod 8388608): B = 76863547666 (mod 77309411328), clock 33, endpoint 10400025602 + 10460353203 z. -/
def route851 : Chain :=
  ⟨⟨76863547666, 77309411328⟩, 33, [], 33⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76863547666 77309411328 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 8340873 (mod 8388608): B = 76869491986 (mod 77309411328), clock 33, endpoint 3466943300 + 3486784401 z. -/
def route852 : Chain :=
  ⟨⟨76869491986, 77309411328⟩, 33, [], 33⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76869491986 77309411328 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 8340946 (mod 8388608): B = 76870164754 (mod 77309411328), clock 33, endpoint 10400920931 + 10460353203 z. -/
def route853 : Chain :=
  ⟨⟨76870164754, 77309411328⟩, 33, [], 33⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76870164754 77309411328 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 8340967 (mod 8388608): B = 76870358290 (mod 77309411328), clock 33, endpoint 128406755 + 129140163 z. -/
def route854 : Chain :=
  ⟨⟨76870358290, 77309411328⟩, 33, [], 33⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76870358290 77309411328 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 8341112 (mod 8388608): B = 76871694610 (mod 77309411328), clock 33, endpoint 3467042642 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨76871694610, 77309411328⟩, 33, [], 33⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76871694610 77309411328 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 8341181 (mod 8388608): B = 76872330514 (mod 77309411328), clock 33, endpoint 1155690443 + 1162261467 z. -/
def route856 : Chain :=
  ⟨⟨76872330514, 77309411328⟩, 33, [], 33⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76872330514 77309411328 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 8341255 (mod 8388608): B = 76873012498 (mod 77309411328), clock 33, endpoint 1155700694 + 1162261467 z. -/
def route857 : Chain :=
  ⟨⟨76873012498, 77309411328⟩, 33, [], 33⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76873012498 77309411328 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 8341309 (mod 8388608): B = 76873510162 (mod 77309411328), clock 33, endpoint 128412020 + 129140163 z. -/
def route858 : Chain :=
  ⟨⟨76873510162, 77309411328⟩, 33, [], 33⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76873510162 77309411328 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 8341551 (mod 8388608): B = 76875740434 (mod 77309411328), clock 33, endpoint 128415746 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨76875740434, 77309411328⟩, 33, [], 33⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76875740434 77309411328 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 8341634 (mod 8388608): B = 76876505362 (mod 77309411328), clock 33, endpoint 10401778844 + 10460353203 z. -/
def route860 : Chain :=
  ⟨⟨76876505362, 77309411328⟩, 33, [], 33⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76876505362 77309411328 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 8341644 (mod 8388608): B = 76876597522 (mod 77309411328), clock 33, endpoint 3467263772 + 3486784401 z. -/
def route861 : Chain :=
  ⟨⟨76876597522, 77309411328⟩, 33, [], 33⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76876597522 77309411328 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 8341658 (mod 8388608): B = 76876726546 (mod 77309411328), clock 33, endpoint 10401808772 + 10460353203 z. -/
def route862 : Chain :=
  ⟨⟨76876726546, 77309411328⟩, 33, [], 33⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76876726546 77309411328 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 8341897 (mod 8388608): B = 76878929170 (mod 77309411328), clock 33, endpoint 10402106798 + 10460353203 z. -/
def route863 : Chain :=
  ⟨⟨76878929170, 77309411328⟩, 33, [], 33⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76878929170 77309411328 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 8342489 (mod 8388608): B = 76884385042 (mod 77309411328), clock 33, endpoint 10402845005 + 10460353203 z. -/
def route864 : Chain :=
  ⟨⟨76884385042, 77309411328⟩, 33, [], 33⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76884385042 77309411328 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 8342755 (mod 8388608): B = 76886836498 (mod 77309411328), clock 33, endpoint 10403176700 + 10460353203 z. -/
def route865 : Chain :=
  ⟨⟨76886836498, 77309411328⟩, 33, [], 33⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76886836498 77309411328 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 8343054 (mod 8388608): B = 76889592082 (mod 77309411328), clock 33, endpoint 10403549543 + 10460353203 z. -/
def route866 : Chain :=
  ⟨⟨76889592082, 77309411328⟩, 33, [], 33⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76889592082 77309411328 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 8343513 (mod 8388608): B = 76893822226 (mod 77309411328), clock 33, endpoint 31212365708 + 31381059609 z. -/
def route867 : Chain :=
  ⟨⟨76893822226, 77309411328⟩, 33, [], 33⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76893822226 77309411328 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 8343521 (mod 8388608): B = 76893895954 (mod 77309411328), clock 33, endpoint 10404131879 + 10460353203 z. -/
def route868 : Chain :=
  ⟨⟨76893895954, 77309411328⟩, 33, [], 33⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76893895954 77309411328 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 8343597 (mod 8388608): B = 76894596370 (mod 77309411328), clock 33, endpoint 10404226649 + 10460353203 z. -/
def route869 : Chain :=
  ⟨⟨76894596370, 77309411328⟩, 33, [], 33⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76894596370 77309411328 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 8343967 (mod 8388608): B = 76898006290 (mod 77309411328), clock 33, endpoint 3468229346 + 3486784401 z. -/
def route870 : Chain :=
  ⟨⟨76898006290, 77309411328⟩, 33, [], 33⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76898006290 77309411328 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 8344327 (mod 8388608): B = 76901324050 (mod 77309411328), clock 33, endpoint 3468378980 + 3486784401 z. -/
def route871 : Chain :=
  ⟨⟨76901324050, 77309411328⟩, 33, [], 33⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76901324050 77309411328 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 8344501 (mod 8388608): B = 76902927634 (mod 77309411328), clock 33, endpoint 3468451304 + 3486784401 z. -/
def route872 : Chain :=
  ⟨⟨76902927634, 77309411328⟩, 33, [], 33⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76902927634 77309411328 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 8344579 (mod 8388608): B = 76903646482 (mod 77309411328), clock 33, endpoint 1156161242 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨76903646482, 77309411328⟩, 33, [], 33⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76903646482 77309411328 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 8344767 (mod 8388608): B = 76905379090 (mod 77309411328), clock 33, endpoint 3468561869 + 3486784401 z. -/
def route874 : Chain :=
  ⟨⟨76905379090, 77309411328⟩, 33, [], 33⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76905379090 77309411328 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 8345460 (mod 8388608): B = 76911765778 (mod 77309411328), clock 33, endpoint 10406549756 + 10460353203 z. -/
def route875 : Chain :=
  ⟨⟨76911765778, 77309411328⟩, 33, [], 33⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76911765778 77309411328 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 8346276 (mod 8388608): B = 76919286034 (mod 77309411328), clock 33, endpoint 10407567284 + 10460353203 z. -/
def route876 : Chain :=
  ⟨⟨76919286034, 77309411328⟩, 33, [], 33⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76919286034 77309411328 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 8346583 (mod 8388608): B = 76922115346 (mod 77309411328), clock 33, endpoint 1156438901 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨76922115346, 77309411328⟩, 33, [], 33⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76922115346 77309411328 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 8346592 (mod 8388608): B = 76922198290 (mod 77309411328), clock 33, endpoint 3469320443 + 3486784401 z. -/
def route878 : Chain :=
  ⟨⟨76922198290, 77309411328⟩, 33, [], 33⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76922198290 77309411328 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 8346711 (mod 8388608): B = 76923294994 (mod 77309411328), clock 33, endpoint 3469369907 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨76923294994, 77309411328⟩, 33, [], 33⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76923294994 77309411328 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 8346820 (mod 8388608): B = 76924299538 (mod 77309411328), clock 33, endpoint 3469415213 + 3486784401 z. -/
def route880 : Chain :=
  ⟨⟨76924299538, 77309411328⟩, 33, [], 33⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76924299538 77309411328 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 8346849 (mod 8388608): B = 76924566802 (mod 77309411328), clock 33, endpoint 1156475756 + 1162261467 z. -/
def route881 : Chain :=
  ⟨⟨76924566802, 77309411328⟩, 33, [], 33⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76924566802 77309411328 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 8346939 (mod 8388608): B = 76925396242 (mod 77309411328), clock 33, endpoint 3469464677 + 3486784401 z. -/
def route882 : Chain :=
  ⟨⟨76925396242, 77309411328⟩, 33, [], 33⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76925396242 77309411328 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 8346994 (mod 8388608): B = 76925903122 (mod 77309411328), clock 33, endpoint 3469487537 + 3486784401 z. -/
def route883 : Chain :=
  ⟨⟨76925903122, 77309411328⟩, 33, [], 33⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76925903122 77309411328 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 8347205 (mod 8388608): B = 76927847698 (mod 77309411328), clock 33, endpoint 3469575242 + 3486784401 z. -/
def route884 : Chain :=
  ⟨⟨76927847698, 77309411328⟩, 33, [], 33⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76927847698 77309411328 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 8347589 (mod 8388608): B = 76931386642 (mod 77309411328), clock 33, endpoint 93682841024 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨76931386642, 77309411328⟩, 33, [], 33⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76931386642 77309411328 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 8347828 (mod 8388608): B = 76933589266 (mod 77309411328), clock 33, endpoint 10409502584 + 10460353203 z. -/
def route886 : Chain :=
  ⟨⟨76933589266, 77309411328⟩, 33, [], 33⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76933589266 77309411328 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 8347881 (mod 8388608): B = 76934077714 (mod 77309411328), clock 33, endpoint 385539581 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨76934077714, 77309411328⟩, 33, [], 33⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76934077714 77309411328 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 8348313 (mod 8388608): B = 76938059026 (mod 77309411328), clock 33, endpoint 31230322094 + 31381059609 z. -/
def route888 : Chain :=
  ⟨⟨76938059026, 77309411328⟩, 33, [], 33⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76938059026 77309411328 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 8348994 (mod 8388608): B = 76944335122 (mod 77309411328), clock 33, endpoint 93698608970 + 94143178827 z. -/
def route889 : Chain :=
  ⟨⟨76944335122, 77309411328⟩, 33, [], 33⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76944335122 77309411328 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 8349126 (mod 8388608): B = 76945551634 (mod 77309411328), clock 33, endpoint 10411121153 + 10460353203 z. -/
def route890 : Chain :=
  ⟨⟨76945551634, 77309411328⟩, 33, [], 33⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76945551634 77309411328 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 8349242 (mod 8388608): B = 76946620690 (mod 77309411328), clock 33, endpoint 3470421935 + 3486784401 z. -/
def route891 : Chain :=
  ⟨⟨76946620690, 77309411328⟩, 33, [], 33⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76946620690 77309411328 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 8349252 (mod 8388608): B = 76946712850 (mod 77309411328), clock 33, endpoint 31233834812 + 31381059609 z. -/
def route892 : Chain :=
  ⟨⟨76946712850, 77309411328⟩, 33, [], 33⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76946712850 77309411328 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 8349286 (mod 8388608): B = 76947026194 (mod 77309411328), clock 33, endpoint 3470440223 + 3486784401 z. -/
def route893 : Chain :=
  ⟨⟨76947026194, 77309411328⟩, 33, [], 33⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76947026194 77309411328 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 8349563 (mod 8388608): B = 76949579026 (mod 77309411328), clock 33, endpoint 3470555360 + 3486784401 z. -/
def route894 : Chain :=
  ⟨⟨76949579026, 77309411328⟩, 33, [], 33⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76949579026 77309411328 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 8349717 (mod 8388608): B = 76950998290 (mod 77309411328), clock 33, endpoint 10411858118 + 10460353203 z. -/
def route895 : Chain :=
  ⟨⟨76950998290, 77309411328⟩, 33, [], 33⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76950998290 77309411328 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 8349828 (mod 8388608): B = 76952021266 (mod 77309411328), clock 33, endpoint 10411996526 + 10460353203 z. -/
def route896 : Chain :=
  ⟨⟨76952021266, 77309411328⟩, 33, [], 33⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76952021266 77309411328 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 8350378 (mod 8388608): B = 76957090066 (mod 77309411328), clock 33, endpoint 31238047082 + 31381059609 z. -/
def route897 : Chain :=
  ⟨⟨76957090066, 77309411328⟩, 33, [], 33⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76957090066 77309411328 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 8350470 (mod 8388608): B = 76957937938 (mod 77309411328), clock 33, endpoint 3470932361 + 3486784401 z. -/
def route898 : Chain :=
  ⟨⟨76957937938, 77309411328⟩, 33, [], 33⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76957937938 77309411328 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 8350880 (mod 8388608): B = 76961716498 (mod 77309411328), clock 33, endpoint 10413308342 + 10460353203 z. -/
def route899 : Chain :=
  ⟨⟨76961716498, 77309411328⟩, 33, [], 33⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76961716498 77309411328 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 8351418 (mod 8388608): B = 76966674706 (mod 77309411328), clock 33, endpoint 10413979211 + 10460353203 z. -/
def route900 : Chain :=
  ⟨⟨76966674706, 77309411328⟩, 33, [], 33⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76966674706 77309411328 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 8351600 (mod 8388608): B = 76968352018 (mod 77309411328), clock 33, endpoint 128570447 + 129140163 z. -/
def route901 : Chain :=
  ⟨⟨76968352018, 77309411328⟩, 33, [], 33⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76968352018 77309411328 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 8351645 (mod 8388608): B = 76968766738 (mod 77309411328), clock 33, endpoint 1157140253 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨76968766738, 77309411328⟩, 33, [], 33⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76968766738 77309411328 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 8351714 (mod 8388608): B = 76969402642 (mod 77309411328), clock 33, endpoint 128572202 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨76969402642, 77309411328⟩, 33, [], 33⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76969402642 77309411328 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 8351730 (mod 8388608): B = 76969550098 (mod 77309411328), clock 33, endpoint 3471456089 + 3486784401 z. -/
def route904 : Chain :=
  ⟨⟨76969550098, 77309411328⟩, 33, [], 33⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76969550098 77309411328 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 8351949 (mod 8388608): B = 76971568402 (mod 77309411328), clock 33, endpoint 1157182373 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨76971568402, 77309411328⟩, 33, [], 33⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76971568402 77309411328 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 8352025 (mod 8388608): B = 76972268818 (mod 77309411328), clock 33, endpoint 1157192903 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨76972268818, 77309411328⟩, 33, [], 33⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76972268818 77309411328 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 8352110 (mod 8388608): B = 76973052178 (mod 77309411328), clock 33, endpoint 3471614039 + 3486784401 z. -/
def route907 : Chain :=
  ⟨⟨76973052178, 77309411328⟩, 33, [], 33⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76973052178 77309411328 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 8352170 (mod 8388608): B = 76973605138 (mod 77309411328), clock 33, endpoint 3471638978 + 3486784401 z. -/
def route908 : Chain :=
  ⟨⟨76973605138, 77309411328⟩, 33, [], 33⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76973605138 77309411328 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 8352177 (mod 8388608): B = 76973669650 (mod 77309411328), clock 33, endpoint 1157213963 + 1162261467 z. -/
def route909 : Chain :=
  ⟨⟨76973669650, 77309411328⟩, 33, [], 33⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76973669650 77309411328 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 8352427 (mod 8388608): B = 76975973650 (mod 77309411328), clock 33, endpoint 1157248601 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨76975973650, 77309411328⟩, 33, [], 33⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76975973650 77309411328 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 8352481 (mod 8388608): B = 76976471314 (mod 77309411328), clock 33, endpoint 1157256083 + 1162261467 z. -/
def route911 : Chain :=
  ⟨⟨76976471314, 77309411328⟩, 33, [], 33⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76976471314 77309411328 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 8352512 (mod 8388608): B = 76976757010 (mod 77309411328), clock 33, endpoint 3471781133 + 3486784401 z. -/
def route912 : Chain :=
  ⟨⟨76976757010, 77309411328⟩, 33, [], 33⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76976757010 77309411328 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 8352519 (mod 8388608): B = 76976821522 (mod 77309411328), clock 33, endpoint 1157261348 + 1162261467 z. -/
def route913 : Chain :=
  ⟨⟨76976821522, 77309411328⟩, 33, [], 33⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76976821522 77309411328 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 8352621 (mod 8388608): B = 76977761554 (mod 77309411328), clock 33, endpoint 31246437953 + 31381059609 z. -/
def route914 : Chain :=
  ⟨⟨76977761554, 77309411328⟩, 33, [], 33⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76977761554 77309411328 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 8352660 (mod 8388608): B = 76978120978 (mod 77309411328), clock 33, endpoint 10415527949 + 10460353203 z. -/
def route915 : Chain :=
  ⟨⟨76978120978, 77309411328⟩, 33, [], 33⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76978120978 77309411328 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 8352702 (mod 8388608): B = 76978508050 (mod 77309411328), clock 33, endpoint 3471860108 + 3486784401 z. -/
def route916 : Chain :=
  ⟨⟨76978508050, 77309411328⟩, 33, [], 33⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76978508050 77309411328 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 8352753 (mod 8388608): B = 76978978066 (mod 77309411328), clock 33, endpoint 385764590 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨76978978066, 77309411328⟩, 33, [], 33⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76978978066 77309411328 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 8353156 (mod 8388608): B = 76982692114 (mod 77309411328), clock 33, endpoint 10416146447 + 10460353203 z. -/
def route918 : Chain :=
  ⟨⟨76982692114, 77309411328⟩, 33, [], 33⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76982692114 77309411328 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 8353383 (mod 8388608): B = 76984784146 (mod 77309411328), clock 33, endpoint 1157381057 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨76984784146, 77309411328⟩, 33, [], 33⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76984784146 77309411328 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 8353729 (mod 8388608): B = 76987972882 (mod 77309411328), clock 33, endpoint 31250582885 + 31381059609 z. -/
def route920 : Chain :=
  ⟨⟨76987972882, 77309411328⟩, 33, [], 33⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76987972882 77309411328 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 8353844 (mod 8388608): B = 76989032722 (mod 77309411328), clock 33, endpoint 1157444930 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨76989032722, 77309411328⟩, 33, [], 33⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76989032722 77309411328 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 8354152 (mod 8388608): B = 76991871250 (mod 77309411328), clock 33, endpoint 3472462811 + 3486784401 z. -/
def route922 : Chain :=
  ⟨⟨76991871250, 77309411328⟩, 33, [], 33⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76991871250 77309411328 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 8354349 (mod 8388608): B = 76993686802 (mod 77309411328), clock 33, endpoint 10417634084 + 10460353203 z. -/
def route923 : Chain :=
  ⟨⟨76993686802, 77309411328⟩, 33, [], 33⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76993686802 77309411328 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 8354642 (mod 8388608): B = 76996387090 (mod 77309411328), clock 33, endpoint 1157555495 + 1162261467 z. -/
def route924 : Chain :=
  ⟨⟨76996387090, 77309411328⟩, 33, [], 33⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76996387090 77309411328 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 8354670 (mod 8388608): B = 76996645138 (mod 77309411328), clock 33, endpoint 1157559374 + 1162261467 z. -/
def route925 : Chain :=
  ⟨⟨76996645138, 77309411328⟩, 33, [], 33⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76996645138 77309411328 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 8354945 (mod 8388608): B = 76999179538 (mod 77309411328), clock 33, endpoint 3472792427 + 3486784401 z. -/
def route926 : Chain :=
  ⟨⟨76999179538, 77309411328⟩, 33, [], 33⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76999179538 77309411328 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 8354974 (mod 8388608): B = 76999446802 (mod 77309411328), clock 33, endpoint 1157601494 + 1162261467 z. -/
def route927 : Chain :=
  ⟨⟨76999446802, 77309411328⟩, 33, [], 33⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76999446802 77309411328 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 8355081 (mod 8388608): B = 77000432914 (mod 77309411328), clock 33, endpoint 3472848956 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨77000432914, 77309411328⟩, 33, [], 33⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77000432914 77309411328 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 8355608 (mod 8388608): B = 77005289746 (mod 77309411328), clock 33, endpoint 3473068007 + 3486784401 z. -/
def route929 : Chain :=
  ⟨⟨77005289746, 77309411328⟩, 33, [], 33⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77005289746 77309411328 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 8355664 (mod 8388608): B = 77005805842 (mod 77309411328), clock 33, endpoint 385899032 + 387420489 z. -/
def route930 : Chain :=
  ⟨⟨77005805842, 77309411328⟩, 33, [], 33⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77005805842 77309411328 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 8355801 (mod 8388608): B = 77007068434 (mod 77309411328), clock 33, endpoint 10419444686 + 10460353203 z. -/
def route931 : Chain :=
  ⟨⟨77007068434, 77309411328⟩, 33, [], 33⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77007068434 77309411328 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 8355885 (mod 8388608): B = 77007842578 (mod 77309411328), clock 33, endpoint 31258648298 + 31381059609 z. -/
def route932 : Chain :=
  ⟨⟨77007842578, 77309411328⟩, 33, [], 33⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77007842578 77309411328 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 8356116 (mod 8388608): B = 77009971474 (mod 77309411328), clock 33, endpoint 10419837482 + 10460353203 z. -/
def route933 : Chain :=
  ⟨⟨77009971474, 77309411328⟩, 33, [], 33⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77009971474 77309411328 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 8356168 (mod 8388608): B = 77010450706 (mod 77309411328), clock 33, endpoint 10419902324 + 10460353203 z. -/
def route934 : Chain :=
  ⟨⟨77010450706, 77309411328⟩, 33, [], 33⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77010450706 77309411328 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 8356316 (mod 8388608): B = 77011814674 (mod 77309411328), clock 33, endpoint 31260260627 + 31381059609 z. -/
def route935 : Chain :=
  ⟨⟨77011814674, 77309411328⟩, 33, [], 33⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77011814674 77309411328 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 8356690 (mod 8388608): B = 77015261458 (mod 77309411328), clock 33, endpoint 385946417 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨77015261458, 77309411328⟩, 33, [], 33⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77015261458 77309411328 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 8356702 (mod 8388608): B = 77015372050 (mod 77309411328), clock 33, endpoint 10420568210 + 10460353203 z. -/
def route937 : Chain :=
  ⟨⟨77015372050, 77309411328⟩, 33, [], 33⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77015372050 77309411328 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 8357009 (mod 8388608): B = 77018201362 (mod 77309411328), clock 33, endpoint 3473650343 + 3486784401 z. -/
def route938 : Chain :=
  ⟨⟨77018201362, 77309411328⟩, 33, [], 33⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77018201362 77309411328 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 8357141 (mod 8388608): B = 77019417874 (mod 77309411328), clock 33, endpoint 128655749 + 129140163 z. -/
def route939 : Chain :=
  ⟨⟨77019417874, 77309411328⟩, 33, [], 33⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77019417874 77309411328 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 8357384 (mod 8388608): B = 77021657362 (mod 77309411328), clock 33, endpoint 3473806214 + 3486784401 z. -/
def route940 : Chain :=
  ⟨⟨77021657362, 77309411328⟩, 33, [], 33⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77021657362 77309411328 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 8357562 (mod 8388608): B = 77023297810 (mod 77309411328), clock 33, endpoint 10421640602 + 10460353203 z. -/
def route941 : Chain :=
  ⟨⟨77023297810, 77309411328⟩, 33, [], 33⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77023297810 77309411328 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 8357711 (mod 8388608): B = 77024670994 (mod 77309411328), clock 33, endpoint 128664524 + 129140163 z. -/
def route942 : Chain :=
  ⟨⟨77024670994, 77309411328⟩, 33, [], 33⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77024670994 77309411328 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 8357771 (mod 8388608): B = 77025223954 (mod 77309411328), clock 33, endpoint 1157989025 + 1162261467 z. -/
def route943 : Chain :=
  ⟨⟨77025223954, 77309411328⟩, 33, [], 33⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77025223954 77309411328 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 8358545 (mod 8388608): B = 77032357138 (mod 77309411328), clock 33, endpoint 3474288794 + 3486784401 z. -/
def route944 : Chain :=
  ⟨⟨77032357138, 77309411328⟩, 33, [], 33⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77032357138 77309411328 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 8358568 (mod 8388608): B = 77032569106 (mod 77309411328), clock 33, endpoint 3474298352 + 3486784401 z. -/
def route945 : Chain :=
  ⟨⟨77032569106, 77309411328⟩, 33, [], 33⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77032569106 77309411328 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 8358625 (mod 8388608): B = 77033094418 (mod 77309411328), clock 33, endpoint 10422966134 + 10460353203 z. -/
def route946 : Chain :=
  ⟨⟨77033094418, 77309411328⟩, 33, [], 33⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77033094418 77309411328 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 8358891 (mod 8388608): B = 77035545874 (mod 77309411328), clock 33, endpoint 10423297829 + 10460353203 z. -/
def route947 : Chain :=
  ⟨⟨77035545874, 77309411328⟩, 33, [], 33⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77035545874 77309411328 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 8359913 (mod 8388608): B = 77044964626 (mod 77309411328), clock 33, endpoint 3474857414 + 3486784401 z. -/
def route948 : Chain :=
  ⟨⟨77044964626, 77309411328⟩, 33, [], 33⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77044964626 77309411328 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 8360211 (mod 8388608): B = 77047710994 (mod 77309411328), clock 33, endpoint 10424943830 + 10460353203 z. -/
def route949 : Chain :=
  ⟨⟨77047710994, 77309411328⟩, 33, [], 33⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77047710994 77309411328 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 8360226 (mod 8388608): B = 77047849234 (mod 77309411328), clock 33, endpoint 1158329171 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨77047849234, 77309411328⟩, 33, [], 33⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77047849234 77309411328 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 8360463 (mod 8388608): B = 77050033426 (mod 77309411328), clock 33, endpoint 3475086023 + 3486784401 z. -/
def route951 : Chain :=
  ⟨⟨77050033426, 77309411328⟩, 33, [], 33⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77050033426 77309411328 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 8360872 (mod 8388608): B = 77053802770 (mod 77309411328), clock 33, endpoint 10425768077 + 10460353203 z. -/
def route952 : Chain :=
  ⟨⟨77053802770, 77309411328⟩, 33, [], 33⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77053802770 77309411328 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 8360974 (mod 8388608): B = 77054742802 (mod 77309411328), clock 33, endpoint 3475298423 + 3486784401 z. -/
def route953 : Chain :=
  ⟨⟨77054742802, 77309411328⟩, 33, [], 33⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77054742802 77309411328 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 8361012 (mod 8388608): B = 77055093010 (mod 77309411328), clock 33, endpoint 3475314218 + 3486784401 z. -/
def route954 : Chain :=
  ⟨⟨77055093010, 77309411328⟩, 33, [], 33⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77055093010 77309411328 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 8361262 (mod 8388608): B = 77057397010 (mod 77309411328), clock 33, endpoint 1158472712 + 1162261467 z. -/
def route955 : Chain :=
  ⟨⟨77057397010, 77309411328⟩, 33, [], 33⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77057397010 77309411328 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 8361368 (mod 8388608): B = 77058373906 (mod 77309411328), clock 33, endpoint 10426386575 + 10460353203 z. -/
def route956 : Chain :=
  ⟨⟨77058373906, 77309411328⟩, 33, [], 33⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77058373906 77309411328 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 8362012 (mod 8388608): B = 77064309010 (mod 77309411328), clock 33, endpoint 10427189624 + 10460353203 z. -/
def route957 : Chain :=
  ⟨⟨77064309010, 77309411328⟩, 33, [], 33⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77064309010 77309411328 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 8362577 (mod 8388608): B = 77069516050 (mod 77309411328), clock 33, endpoint 1158654908 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨77069516050, 77309411328⟩, 33, [], 33⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77069516050 77309411328 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 8362605 (mod 8388608): B = 77069774098 (mod 77309411328), clock 33, endpoint 1158658787 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨77069774098, 77309411328⟩, 33, [], 33⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77069774098 77309411328 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 8362643 (mod 8388608): B = 77070124306 (mod 77309411328), clock 33, endpoint 1158664052 + 1162261467 z. -/
def route960 : Chain :=
  ⟨⟨77070124306, 77309411328⟩, 33, [], 33⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77070124306 77309411328 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 8362657 (mod 8388608): B = 77070253330 (mod 77309411328), clock 33, endpoint 3475997975 + 3486784401 z. -/
def route961 : Chain :=
  ⟨⟨77070253330, 77309411328⟩, 33, [], 33⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77070253330 77309411328 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 8362728 (mod 8388608): B = 77070907666 (mod 77309411328), clock 33, endpoint 3476027486 + 3486784401 z. -/
def route962 : Chain :=
  ⟨⟨77070907666, 77309411328⟩, 33, [], 33⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77070907666 77309411328 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 8362842 (mod 8388608): B = 77071958290 (mod 77309411328), clock 33, endpoint 3476074871 + 3486784401 z. -/
def route963 : Chain :=
  ⟨⟨77071958290, 77309411328⟩, 33, [], 33⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77071958290 77309411328 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 8363092 (mod 8388608): B = 77074262290 (mod 77309411328), clock 33, endpoint 3476178785 + 3486784401 z. -/
def route964 : Chain :=
  ⟨⟨77074262290, 77309411328⟩, 33, [], 33⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77074262290 77309411328 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 8363125 (mod 8388608): B = 77074566418 (mod 77309411328), clock 33, endpoint 31285732511 + 31381059609 z. -/
def route965 : Chain :=
  ⟨⟨77074566418, 77309411328⟩, 33, [], 33⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77074566418 77309411328 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 8363130 (mod 8388608): B = 77074612498 (mod 77309411328), clock 33, endpoint 3476194580 + 3486784401 z. -/
def route966 : Chain :=
  ⟨⟨77074612498, 77309411328⟩, 33, [], 33⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77074612498 77309411328 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 8363206 (mod 8388608): B = 77075312914 (mod 77309411328), clock 33, endpoint 3476226170 + 3486784401 z. -/
def route967 : Chain :=
  ⟨⟨77075312914, 77309411328⟩, 33, [], 33⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77075312914 77309411328 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 8363587 (mod 8388608): B = 77078824210 (mod 77309411328), clock 33, endpoint 10429153604 + 10460353203 z. -/
def route968 : Chain :=
  ⟨⟨77078824210, 77309411328⟩, 33, [], 33⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77078824210 77309411328 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 8363744 (mod 8388608): B = 77080271122 (mod 77309411328), clock 33, endpoint 31288048139 + 31381059609 z. -/
def route969 : Chain :=
  ⟨⟨77080271122, 77309411328⟩, 33, [], 33⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77080271122 77309411328 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 8363923 (mod 8388608): B = 77081920786 (mod 77309411328), clock 33, endpoint 3476524196 + 3486784401 z. -/
def route970 : Chain :=
  ⟨⟨77081920786, 77309411328⟩, 33, [], 33⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77081920786 77309411328 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 8364075 (mod 8388608): B = 77083321618 (mod 77309411328), clock 33, endpoint 3476587376 + 3486784401 z. -/
def route971 : Chain :=
  ⟨⟨77083321618, 77309411328⟩, 33, [], 33⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77083321618 77309411328 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 8364435 (mod 8388608): B = 77086639378 (mod 77309411328), clock 33, endpoint 386304113 + 387420489 z. -/
def route972 : Chain :=
  ⟨⟨77086639378, 77309411328⟩, 33, [], 33⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77086639378 77309411328 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 8364494 (mod 8388608): B = 77087183122 (mod 77309411328), clock 33, endpoint 10430284607 + 10460353203 z. -/
def route973 : Chain :=
  ⟨⟨77087183122, 77309411328⟩, 33, [], 33⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77087183122 77309411328 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 8364670 (mod 8388608): B = 77088805138 (mod 77309411328), clock 33, endpoint 10430504075 + 10460353203 z. -/
def route974 : Chain :=
  ⟨⟨77088805138, 77309411328⟩, 33, [], 33⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77088805138 77309411328 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 8364754 (mod 8388608): B = 77089579282 (mod 77309411328), clock 33, endpoint 3476869607 + 3486784401 z. -/
def route975 : Chain :=
  ⟨⟨77089579282, 77309411328⟩, 33, [], 33⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77089579282 77309411328 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 8364789 (mod 8388608): B = 77089901842 (mod 77309411328), clock 33, endpoint 10430652467 + 10460353203 z. -/
def route976 : Chain :=
  ⟨⟨77089901842, 77309411328⟩, 33, [], 33⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77089901842 77309411328 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 8365400 (mod 8388608): B = 77095532818 (mod 77309411328), clock 33, endpoint 31294243088 + 31381059609 z. -/
def route977 : Chain :=
  ⟨⟨77095532818, 77309411328⟩, 33, [], 33⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77095532818 77309411328 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 8365465 (mod 8388608): B = 77096131858 (mod 77309411328), clock 33, endpoint 10431495416 + 10460353203 z. -/
def route978 : Chain :=
  ⟨⟨77096131858, 77309411328⟩, 33, [], 33⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77096131858 77309411328 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 8365549 (mod 8388608): B = 77096906002 (mod 77309411328), clock 33, endpoint 10431600167 + 10460353203 z. -/
def route979 : Chain :=
  ⟨⟨77096906002, 77309411328⟩, 33, [], 33⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77096906002 77309411328 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 8365737 (mod 8388608): B = 77098638610 (mod 77309411328), clock 33, endpoint 3477278198 + 3486784401 z. -/
def route980 : Chain :=
  ⟨⟨77098638610, 77309411328⟩, 33, [], 33⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77098638610 77309411328 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 8365753 (mod 8388608): B = 77098786066 (mod 77309411328), clock 33, endpoint 3477284849 + 3486784401 z. -/
def route981 : Chain :=
  ⟨⟨77098786066, 77309411328⟩, 33, [], 33⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77098786066 77309411328 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 8365852 (mod 8388608): B = 77099698450 (mod 77309411328), clock 33, endpoint 31295933981 + 31381059609 z. -/
def route982 : Chain :=
  ⟨⟨77099698450, 77309411328⟩, 33, [], 33⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77099698450 77309411328 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 8366416 (mod 8388608): B = 77104896274 (mod 77309411328), clock 33, endpoint 3477560429 + 3486784401 z. -/
def route983 : Chain :=
  ⟨⟨77104896274, 77309411328⟩, 33, [], 33⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77104896274 77309411328 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 8366457 (mod 8388608): B = 77105274130 (mod 77309411328), clock 33, endpoint 10432732412 + 10460353203 z. -/
def route984 : Chain :=
  ⟨⟨77105274130, 77309411328⟩, 33, [], 33⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77105274130 77309411328 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 8366866 (mod 8388608): B = 77109043474 (mod 77309411328), clock 33, endpoint 31299727268 + 31381059609 z. -/
def route985 : Chain :=
  ⟨⟨77109043474, 77309411328⟩, 33, [], 33⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77109043474 77309411328 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 8366936 (mod 8388608): B = 77109688594 (mod 77309411328), clock 33, endpoint 31299989132 + 31381059609 z. -/
def route986 : Chain :=
  ⟨⟨77109688594, 77309411328⟩, 33, [], 33⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77109688594 77309411328 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 8367073 (mod 8388608): B = 77110951186 (mod 77309411328), clock 33, endpoint 3477833516 + 3486784401 z. -/
def route987 : Chain :=
  ⟨⟨77110951186, 77309411328⟩, 33, [], 33⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77110951186 77309411328 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 8367895 (mod 8388608): B = 77118526738 (mod 77309411328), clock 33, endpoint 1159391729 + 1162261467 z. -/
def route988 : Chain :=
  ⟨⟨77118526738, 77309411328⟩, 33, [], 33⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77118526738 77309411328 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 8367985 (mod 8388608): B = 77119356178 (mod 77309411328), clock 33, endpoint 3478212596 + 3486784401 z. -/
def route989 : Chain :=
  ⟨⟨77119356178, 77309411328⟩, 33, [], 33⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77119356178 77309411328 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 8368070 (mod 8388608): B = 77120139538 (mod 77309411328), clock 33, endpoint 10434743777 + 10460353203 z. -/
def route990 : Chain :=
  ⟨⟨77120139538, 77309411328⟩, 33, [], 33⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77120139538 77309411328 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 8368208 (mod 8388608): B = 77121411346 (mod 77309411328), clock 33, endpoint 3478305287 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨77121411346, 77309411328⟩, 33, [], 33⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77121411346 77309411328 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 8368268 (mod 8388608): B = 77121964306 (mod 77309411328), clock 33, endpoint 3478330226 + 3486784401 z. -/
def route992 : Chain :=
  ⟨⟨77121964306, 77309411328⟩, 33, [], 33⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77121964306 77309411328 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 8368335 (mod 8388608): B = 77122581778 (mod 77309411328), clock 33, endpoint 1159452692 + 1162261467 z. -/
def route993 : Chain :=
  ⟨⟨77122581778, 77309411328⟩, 33, [], 33⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77122581778 77309411328 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 8368453 (mod 8388608): B = 77123669266 (mod 77309411328), clock 33, endpoint 31305664100 + 31381059609 z. -/
def route994 : Chain :=
  ⟨⟨77123669266, 77309411328⟩, 33, [], 33⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77123669266 77309411328 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 8368693 (mod 8388608): B = 77125881106 (mod 77309411328), clock 33, endpoint 1159502294 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨77125881106, 77309411328⟩, 33, [], 33⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77125881106 77309411328 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 8368889 (mod 8388608): B = 77127687442 (mod 77309411328), clock 33, endpoint 386509817 + 387420489 z. -/
def route996 : Chain :=
  ⟨⟨77127687442, 77309411328⟩, 33, [], 33⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77127687442 77309411328 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 8368965 (mod 8388608): B = 77128387858 (mod 77309411328), clock 33, endpoint 386513327 + 387420489 z. -/
def route997 : Chain :=
  ⟨⟨77128387858, 77309411328⟩, 33, [], 33⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77128387858 77309411328 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 8369307 (mod 8388608): B = 77131539730 (mod 77309411328), clock 33, endpoint 386529122 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨77131539730, 77309411328⟩, 33, [], 33⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77131539730 77309411328 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 8369309 (mod 8388608): B = 77131558162 (mod 77309411328), clock 33, endpoint 3478762925 + 3486784401 z. -/
def route999 : Chain :=
  ⟨⟨77131558162, 77309411328⟩, 33, [], 33⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77131558162 77309411328 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 8369428 (mod 8388608): B = 77132654866 (mod 77309411328), clock 33, endpoint 93927934469 + 94143178827 z. -/
def route1000 : Chain :=
  ⟨⟨77132654866, 77309411328⟩, 33, [], 33⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77132654866 77309411328 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 8369946 (mod 8388608): B = 77137428754 (mod 77309411328), clock 33, endpoint 3479027699 + 3486784401 z. -/
def route1001 : Chain :=
  ⟨⟨77137428754, 77309411328⟩, 33, [], 33⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77137428754 77309411328 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 8369991 (mod 8388608): B = 77137843474 (mod 77309411328), clock 33, endpoint 386560712 + 387420489 z. -/
def route1002 : Chain :=
  ⟨⟨77137843474, 77309411328⟩, 33, [], 33⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77137843474 77309411328 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 8370033 (mod 8388608): B = 77138230546 (mod 77309411328), clock 33, endpoint 1159687955 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨77138230546, 77309411328⟩, 33, [], 33⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77138230546 77309411328 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 8370350 (mod 8388608): B = 77141152018 (mod 77309411328), clock 33, endpoint 1159731875 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨77141152018, 77309411328⟩, 33, [], 33⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77141152018 77309411328 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 8370447 (mod 8388608): B = 77142045970 (mod 77309411328), clock 33, endpoint 386581772 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨77142045970, 77309411328⟩, 33, [], 33⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77142045970 77309411328 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 8370474 (mod 8388608): B = 77142294802 (mod 77309411328), clock 33, endpoint 1159749056 + 1162261467 z. -/
def route1006 : Chain :=
  ⟨⟨77142294802, 77309411328⟩, 33, [], 33⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77142294802 77309411328 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 8370497 (mod 8388608): B = 77142506770 (mod 77309411328), clock 33, endpoint 31313310527 + 31381059609 z. -/
def route1007 : Chain :=
  ⟨⟨77142506770, 77309411328⟩, 33, [], 33⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77142506770 77309411328 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 8370630 (mod 8388608): B = 77143732498 (mod 77309411328), clock 33, endpoint 3479312009 + 3486784401 z. -/
def route1008 : Chain :=
  ⟨⟨77143732498, 77309411328⟩, 33, [], 33⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77143732498 77309411328 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 8370777 (mod 8388608): B = 77145087250 (mod 77309411328), clock 33, endpoint 3479373110 + 3486784401 z. -/
def route1009 : Chain :=
  ⟨⟨77145087250, 77309411328⟩, 33, [], 33⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77145087250 77309411328 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 8371010 (mod 8388608): B = 77147234578 (mod 77309411328), clock 33, endpoint 3479469959 + 3486784401 z. -/
def route1010 : Chain :=
  ⟨⟨77147234578, 77309411328⟩, 33, [], 33⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77147234578 77309411328 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 8371143 (mod 8388608): B = 77148460306 (mod 77309411328), clock 33, endpoint 1159841747 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨77148460306, 77309411328⟩, 33, [], 33⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77148460306 77309411328 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 8371234 (mod 8388608): B = 77149298962 (mod 77309411328), clock 33, endpoint 1159854356 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨77149298962, 77309411328⟩, 33, [], 33⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77149298962 77309411328 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 8371496 (mod 8388608): B = 77151713554 (mod 77309411328), clock 33, endpoint 386630219 + 387420489 z. -/
def route1013 : Chain :=
  ⟨⟨77151713554, 77309411328⟩, 33, [], 33⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77151713554 77309411328 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 8371516 (mod 8388608): B = 77151897874 (mod 77309411328), clock 33, endpoint 3479680280 + 3486784401 z. -/
def route1014 : Chain :=
  ⟨⟨77151897874, 77309411328⟩, 33, [], 33⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77151897874 77309411328 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 8371592 (mod 8388608): B = 77152598290 (mod 77309411328), clock 33, endpoint 3479711870 + 3486784401 z. -/
def route1015 : Chain :=
  ⟨⟨77152598290, 77309411328⟩, 33, [], 33⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77152598290 77309411328 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 8371610 (mod 8388608): B = 77152764178 (mod 77309411328), clock 33, endpoint 386635484 + 387420489 z. -/
def route1016 : Chain :=
  ⟨⟨77152764178, 77309411328⟩, 33, [], 33⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77152764178 77309411328 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 8371782 (mod 8388608): B = 77154349330 (mod 77309411328), clock 33, endpoint 3479790845 + 3486784401 z. -/
def route1017 : Chain :=
  ⟨⟨77154349330, 77309411328⟩, 33, [], 33⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77154349330 77309411328 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 8372168 (mod 8388608): B = 77157906706 (mod 77309411328), clock 33, endpoint 31319561594 + 31381059609 z. -/
def route1018 : Chain :=
  ⟨⟨77157906706, 77309411328⟩, 33, [], 33⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77157906706 77309411328 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 8372222 (mod 8388608): B = 77158404370 (mod 77309411328), clock 33, endpoint 3479973734 + 3486784401 z. -/
def route1019 : Chain :=
  ⟨⟨77158404370, 77309411328⟩, 33, [], 33⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77158404370 77309411328 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 8372248 (mod 8388608): B = 77158643986 (mod 77309411328), clock 33, endpoint 10439953622 + 10460353203 z. -/
def route1020 : Chain :=
  ⟨⟨77158643986, 77309411328⟩, 33, [], 33⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77158643986 77309411328 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 8372505 (mod 8388608): B = 77161012498 (mod 77309411328), clock 33, endpoint 10440274094 + 10460353203 z. -/
def route1021 : Chain :=
  ⟨⟨77161012498, 77309411328⟩, 33, [], 33⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77161012498 77309411328 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 8372522 (mod 8388608): B = 77161169170 (mod 77309411328), clock 33, endpoint 386677604 + 387420489 z. -/
def route1022 : Chain :=
  ⟨⟨77161169170, 77309411328⟩, 33, [], 33⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77161169170 77309411328 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 8372616 (mod 8388608): B = 77162035474 (mod 77309411328), clock 33, endpoint 10440412508 + 10460353203 z. -/
def route1023 : Chain :=
  ⟨⟨77162035474, 77309411328⟩, 33, [], 33⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77162035474 77309411328 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 8372814 (mod 8388608): B = 77163860242 (mod 77309411328), clock 33, endpoint 3480219803 + 3486784401 z. -/
def route1024 : Chain :=
  ⟨⟨77163860242, 77309411328⟩, 33, [], 33⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77163860242 77309411328 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 8372895 (mod 8388608): B = 77164606738 (mod 77309411328), clock 33, endpoint 31322281250 + 31381059609 z. -/
def route1025 : Chain :=
  ⟨⟨77164606738, 77309411328⟩, 33, [], 33⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77164606738 77309411328 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 8373047 (mod 8388608): B = 77166007570 (mod 77309411328), clock 33, endpoint 3480316652 + 3486784401 z. -/
def route1026 : Chain :=
  ⟨⟨77166007570, 77309411328⟩, 33, [], 33⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77166007570 77309411328 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 8373147 (mod 8388608): B = 77166929170 (mod 77309411328), clock 33, endpoint 1160119406 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨77166929170, 77309411328⟩, 33, [], 33⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77166929170 77309411328 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 8373308 (mod 8388608): B = 77168412946 (mod 77309411328), clock 33, endpoint 3480425138 + 3486784401 z. -/
def route1028 : Chain :=
  ⟨⟨77168412946, 77309411328⟩, 33, [], 33⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77168412946 77309411328 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 8373313 (mod 8388608): B = 77168459026 (mod 77309411328), clock 33, endpoint 3480427217 + 3486784401 z. -/
def route1029 : Chain :=
  ⟨⟨77168459026, 77309411328⟩, 33, [], 33⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77168459026 77309411328 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 8373415 (mod 8388608): B = 77169399058 (mod 77309411328), clock 33, endpoint 1160156540 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨77169399058, 77309411328⟩, 33, [], 33⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77169399058 77309411328 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 8374027 (mod 8388608): B = 77175039250 (mod 77309411328), clock 33, endpoint 386747111 + 387420489 z. -/
def route1031 : Chain :=
  ⟨⟨77175039250, 77309411328⟩, 33, [], 33⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77175039250 77309411328 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 8374040 (mod 8388608): B = 77175159058 (mod 77309411328), clock 33, endpoint 31326564584 + 31381059609 z. -/
def route1032 : Chain :=
  ⟨⟨77175159058, 77309411328⟩, 33, [], 33⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77175159058 77309411328 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 8374493 (mod 8388608): B = 77179333906 (mod 77309411328), clock 33, endpoint 128922878 + 129140163 z. -/
def route1033 : Chain :=
  ⟨⟨77179333906, 77309411328⟩, 33, [], 33⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77179333906 77309411328 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 8374567 (mod 8388608): B = 77180015890 (mod 77309411328), clock 33, endpoint 3480948452 + 3486784401 z. -/
def route1034 : Chain :=
  ⟨⟨77180015890, 77309411328⟩, 33, [], 33⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77180015890 77309411328 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 8375036 (mod 8388608): B = 77184338194 (mod 77309411328), clock 33, endpoint 10443430178 + 10460353203 z. -/
def route1035 : Chain :=
  ⟨⟨77184338194, 77309411328⟩, 33, [], 33⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77184338194 77309411328 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 8375046 (mod 8388608): B = 77184430354 (mod 77309411328), clock 33, endpoint 3481147550 + 3486784401 z. -/
def route1036 : Chain :=
  ⟨⟨77184430354, 77309411328⟩, 33, [], 33⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77184430354 77309411328 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 8375182 (mod 8388608): B = 77185683730 (mod 77309411328), clock 33, endpoint 3481204079 + 3486784401 z. -/
def route1037 : Chain :=
  ⟨⟨77185683730, 77309411328⟩, 33, [], 33⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77185683730 77309411328 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 8375367 (mod 8388608): B = 77187388690 (mod 77309411328), clock 33, endpoint 128936333 + 129140163 z. -/
def route1038 : Chain :=
  ⟨⟨77187388690, 77309411328⟩, 33, [], 33⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77187388690 77309411328 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 8375519 (mod 8388608): B = 77188789522 (mod 77309411328), clock 33, endpoint 128938673 + 129140163 z. -/
def route1039 : Chain :=
  ⟨⟨77188789522, 77309411328⟩, 33, [], 33⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77188789522 77309411328 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 8375564 (mod 8388608): B = 77189204242 (mod 77309411328), clock 33, endpoint 1160454287 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨77189204242, 77309411328⟩, 33, [], 33⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77189204242 77309411328 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 8375628 (mod 8388608): B = 77189794066 (mod 77309411328), clock 33, endpoint 10444168385 + 10460353203 z. -/
def route1041 : Chain :=
  ⟨⟨77189794066, 77309411328⟩, 33, [], 33⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77189794066 77309411328 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 8375640 (mod 8388608): B = 77189904658 (mod 77309411328), clock 33, endpoint 1160464817 + 1162261467 z. -/
def route1042 : Chain :=
  ⟨⟨77189904658, 77309411328⟩, 33, [], 33⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77189904658 77309411328 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 8375973 (mod 8388608): B = 77192973586 (mod 77309411328), clock 33, endpoint 3481532867 + 3486784401 z. -/
def route1043 : Chain :=
  ⟨⟨77192973586, 77309411328⟩, 33, [], 33⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77192973586 77309411328 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 8376195 (mod 8388608): B = 77195019538 (mod 77309411328), clock 33, endpoint 10444875419 + 10460353203 z. -/
def route1044 : Chain :=
  ⟨⟨77195019538, 77309411328⟩, 33, [], 33⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77195019538 77309411328 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 8376295 (mod 8388608): B = 77195941138 (mod 77309411328), clock 33, endpoint 3481666706 + 3486784401 z. -/
def route1045 : Chain :=
  ⟨⟨77195941138, 77309411328⟩, 33, [], 33⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77195941138 77309411328 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 8376385 (mod 8388608): B = 77196770578 (mod 77309411328), clock 33, endpoint 10445112344 + 10460353203 z. -/
def route1046 : Chain :=
  ⟨⟨77196770578, 77309411328⟩, 33, [], 33⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77196770578 77309411328 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 8376634 (mod 8388608): B = 77199065362 (mod 77309411328), clock 33, endpoint 386867513 + 387420489 z. -/
def route1047 : Chain :=
  ⟨⟨77199065362, 77309411328⟩, 33, [], 33⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77199065362 77309411328 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 8376671 (mod 8388608): B = 77199406354 (mod 77309411328), clock 33, endpoint 386869223 + 387420489 z. -/
def route1048 : Chain :=
  ⟨⟨77199406354, 77309411328⟩, 33, [], 33⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77199406354 77309411328 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 8377079 (mod 8388608): B = 77203166482 (mod 77309411328), clock 33, endpoint 1160664194 + 1162261467 z. -/
def route1049 : Chain :=
  ⟨⟨77203166482, 77309411328⟩, 33, [], 33⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77203166482 77309411328 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 8377486 (mod 8388608): B = 77206917394 (mod 77309411328), clock 33, endpoint 10446485258 + 10460353203 z. -/
def route1050 : Chain :=
  ⟨⟨77206917394, 77309411328⟩, 33, [], 33⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77206917394 77309411328 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 8377868 (mod 8388608): B = 77210437906 (mod 77309411328), clock 33, endpoint 10446961601 + 10460353203 z. -/
def route1051 : Chain :=
  ⟨⟨77210437906, 77309411328⟩, 33, [], 33⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77210437906 77309411328 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 8377881 (mod 8388608): B = 77210557714 (mod 77309411328), clock 33, endpoint 3482325938 + 3486784401 z. -/
def route1052 : Chain :=
  ⟨⟨77210557714, 77309411328⟩, 33, [], 33⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77210557714 77309411328 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 8377953 (mod 8388608): B = 77211221266 (mod 77309411328), clock 33, endpoint 1160785289 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨77211221266, 77309411328⟩, 33, [], 33⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77211221266 77309411328 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 8378017 (mod 8388608): B = 77211811090 (mod 77309411328), clock 33, endpoint 3482382467 + 3486784401 z. -/
def route1054 : Chain :=
  ⟨⟨77211811090, 77309411328⟩, 33, [], 33⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77211811090 77309411328 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 8378323 (mod 8388608): B = 77214631186 (mod 77309411328), clock 33, endpoint 1160836553 + 1162261467 z. -/
def route1055 : Chain :=
  ⟨⟨77214631186, 77309411328⟩, 33, [], 33⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77214631186 77309411328 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 8378375 (mod 8388608): B = 77215110418 (mod 77309411328), clock 33, endpoint 3482531273 + 3486784401 z. -/
def route1056 : Chain :=
  ⟨⟨77215110418, 77309411328⟩, 33, [], 33⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77215110418 77309411328 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 8378394 (mod 8388608): B = 77215285522 (mod 77309411328), clock 33, endpoint 31342852523 + 31381059609 z. -/
def route1057 : Chain :=
  ⟨⟨77215285522, 77309411328⟩, 33, [], 33⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77215285522 77309411328 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 8378475 (mod 8388608): B = 77216032018 (mod 77309411328), clock 33, endpoint 1160857613 + 1162261467 z. -/
def route1058 : Chain :=
  ⟨⟨77216032018, 77309411328⟩, 33, [], 33⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77216032018 77309411328 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 8378513 (mod 8388608): B = 77216382226 (mod 77309411328), clock 33, endpoint 1160862878 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨77216382226, 77309411328⟩, 33, [], 33⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77216382226 77309411328 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 8378527 (mod 8388608): B = 77216511250 (mod 77309411328), clock 33, endpoint 3482594453 + 3486784401 z. -/
def route1060 : Chain :=
  ⟨⟨77216511250, 77309411328⟩, 33, [], 33⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77216511250 77309411328 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 8378551 (mod 8388608): B = 77216732434 (mod 77309411328), clock 33, endpoint 1160868143 + 1162261467 z. -/
def route1061 : Chain :=
  ⟨⟨77216732434, 77309411328⟩, 33, [], 33⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77216732434 77309411328 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 8378717 (mod 8388608): B = 77218262290 (mod 77309411328), clock 33, endpoint 3482673428 + 3486784401 z. -/
def route1062 : Chain :=
  ⟨⟨77218262290, 77309411328⟩, 33, [], 33⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77218262290 77309411328 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 8378962 (mod 8388608): B = 77220520210 (mod 77309411328), clock 33, endpoint 3482775263 + 3486784401 z. -/
def route1063 : Chain :=
  ⟨⟨77220520210, 77309411328⟩, 33, [], 33⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77220520210 77309411328 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 8379038 (mod 8388608): B = 77221220626 (mod 77309411328), clock 33, endpoint 3482806853 + 3486784401 z. -/
def route1064 : Chain :=
  ⟨⟨77221220626, 77309411328⟩, 33, [], 33⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77221220626 77309411328 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 8379148 (mod 8388608): B = 77222234386 (mod 77309411328), clock 33, endpoint 10448557724 + 10460353203 z. -/
def route1065 : Chain :=
  ⟨⟨77222234386, 77309411328⟩, 33, [], 33⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77222234386 77309411328 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 8379349 (mod 8388608): B = 77224086802 (mod 77309411328), clock 33, endpoint 1160978708 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨77224086802, 77309411328⟩, 33, [], 33⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77224086802 77309411328 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 8379659 (mod 8388608): B = 77226943762 (mod 77309411328), clock 33, endpoint 387007220 + 387420489 z. -/
def route1067 : Chain :=
  ⟨⟨77226943762, 77309411328⟩, 33, [], 33⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77226943762 77309411328 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 8379690 (mod 8388608): B = 77227229458 (mod 77309411328), clock 33, endpoint 31347700751 + 31381059609 z. -/
def route1068 : Chain :=
  ⟨⟨77227229458, 77309411328⟩, 33, [], 33⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77227229458 77309411328 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 8379720 (mod 8388608): B = 77227505938 (mod 77309411328), clock 33, endpoint 10449270992 + 10460353203 z. -/
def route1069 : Chain :=
  ⟨⟨77227505938, 77309411328⟩, 33, [], 33⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77227505938 77309411328 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 8379826 (mod 8388608): B = 77228482834 (mod 77309411328), clock 33, endpoint 31348209512 + 31381059609 z. -/
def route1070 : Chain :=
  ⟨⟨77228482834, 77309411328⟩, 33, [], 33⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77228482834 77309411328 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 8380217 (mod 8388608): B = 77232086290 (mod 77309411328), clock 33, endpoint 31349672210 + 31381059609 z. -/
def route1071 : Chain :=
  ⟨⟨77232086290, 77309411328⟩, 33, [], 33⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77232086290 77309411328 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 8380267 (mod 8388608): B = 77232547090 (mod 77309411328), clock 33, endpoint 387035300 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨77232547090, 77309411328⟩, 33, [], 33⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77232547090 77309411328 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 8380381 (mod 8388608): B = 77233597714 (mod 77309411328), clock 33, endpoint 387040565 + 387420489 z. -/
def route1073 : Chain :=
  ⟨⟨77233597714, 77309411328⟩, 33, [], 33⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77233597714 77309411328 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 8380495 (mod 8388608): B = 77234648338 (mod 77309411328), clock 33, endpoint 387045830 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨77234648338, 77309411328⟩, 33, [], 33⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77234648338 77309411328 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 8380738 (mod 8388608): B = 77236887826 (mod 77309411328), clock 33, endpoint 3483513470 + 3486784401 z. -/
def route1075 : Chain :=
  ⟨⟨77236887826, 77309411328⟩, 33, [], 33⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77236887826 77309411328 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 8381058 (mod 8388608): B = 77239836946 (mod 77309411328), clock 33, endpoint 3483646481 + 3486784401 z. -/
def route1076 : Chain :=
  ⟨⟨77239836946, 77309411328⟩, 33, [], 33⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77239836946 77309411328 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 8381395 (mod 8388608): B = 77242942738 (mod 77309411328), clock 33, endpoint 3483786557 + 3486784401 z. -/
def route1077 : Chain :=
  ⟨⟨77242942738, 77309411328⟩, 33, [], 33⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77242942738 77309411328 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 8381458 (mod 8388608): B = 77243523346 (mod 77309411328), clock 33, endpoint 10451438228 + 10460353203 z. -/
def route1078 : Chain :=
  ⟨⟨77243523346, 77309411328⟩, 33, [], 33⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77243523346 77309411328 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 8381502 (mod 8388608): B = 77243928850 (mod 77309411328), clock 33, endpoint 1161277013 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨77243928850, 77309411328⟩, 33, [], 33⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77243928850 77309411328 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 8381580 (mod 8388608): B = 77244647698 (mod 77309411328), clock 33, endpoint 3483863453 + 3486784401 z. -/
def route1080 : Chain :=
  ⟨⟨77244647698, 77309411328⟩, 33, [], 33⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77244647698 77309411328 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 8381618 (mod 8388608): B = 77244997906 (mod 77309411328), clock 33, endpoint 3483879248 + 3486784401 z. -/
def route1081 : Chain :=
  ⟨⟨77244997906, 77309411328⟩, 33, [], 33⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77244997906 77309411328 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 8381962 (mod 8388608): B = 77248168210 (mod 77309411328), clock 33, endpoint 387113582 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨77248168210, 77309411328⟩, 33, [], 33⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77248168210 77309411328 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 8382259 (mod 8388608): B = 77250905362 (mod 77309411328), clock 33, endpoint 31357311158 + 31381059609 z. -/
def route1083 : Chain :=
  ⟨⟨77250905362, 77309411328⟩, 33, [], 33⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77250905362 77309411328 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 8382394 (mod 8388608): B = 77252149522 (mod 77309411328), clock 33, endpoint 10452605393 + 10460353203 z. -/
def route1084 : Chain :=
  ⟨⟨77252149522, 77309411328⟩, 33, [], 33⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77252149522 77309411328 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 8382696 (mod 8388608): B = 77254932754 (mod 77309411328), clock 33, endpoint 10452981980 + 10460353203 z. -/
def route1085 : Chain :=
  ⟨⟨77254932754, 77309411328⟩, 33, [], 33⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77254932754 77309411328 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 8382738 (mod 8388608): B = 77255319826 (mod 77309411328), clock 33, endpoint 10453034351 + 10460353203 z. -/
def route1086 : Chain :=
  ⟨⟨77255319826, 77309411328⟩, 33, [], 33⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77255319826 77309411328 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 8382810 (mod 8388608): B = 77255983378 (mod 77309411328), clock 33, endpoint 10453124135 + 10460353203 z. -/
def route1087 : Chain :=
  ⟨⟨77255983378, 77309411328⟩, 33, [], 33⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77255983378 77309411328 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 8383272 (mod 8388608): B = 77260241170 (mod 77309411328), clock 33, endpoint 10453700234 + 10460353203 z. -/
def route1088 : Chain :=
  ⟨⟨77260241170, 77309411328⟩, 33, [], 33⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77260241170 77309411328 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 8383439 (mod 8388608): B = 77261780242 (mod 77309411328), clock 33, endpoint 43020200 + 43046721 z. -/
def route1089 : Chain :=
  ⟨⟨77261780242, 77309411328⟩, 33, [], 33⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77261780242 77309411328 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 8383585 (mod 8388608): B = 77263125778 (mod 77309411328), clock 33, endpoint 1161565616 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨77263125778, 77309411328⟩, 33, [], 33⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77263125778 77309411328 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 8383915 (mod 8388608): B = 77266167058 (mod 77309411328), clock 33, endpoint 387203780 + 387420489 z. -/
def route1091 : Chain :=
  ⟨⟨77266167058, 77309411328⟩, 33, [], 33⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77266167058 77309411328 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 8383917 (mod 8388608): B = 77266185490 (mod 77309411328), clock 33, endpoint 1161611615 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨77266185490, 77309411328⟩, 33, [], 33⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77266185490 77309411328 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 8383948 (mod 8388608): B = 77266471186 (mod 77309411328), clock 33, endpoint 3484847729 + 3486784401 z. -/
def route1093 : Chain :=
  ⟨⟨77266471186, 77309411328⟩, 33, [], 33⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77266471186 77309411328 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 8384016 (mod 8388608): B = 77267097874 (mod 77309411328), clock 33, endpoint 10454627981 + 10460353203 z. -/
def route1094 : Chain :=
  ⟨⟨77267097874, 77309411328⟩, 33, [], 33⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77267097874 77309411328 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 8384295 (mod 8388608): B = 77269669138 (mod 77309411328), clock 33, endpoint 387221330 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨77269669138, 77309411328⟩, 33, [], 33⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77269669138 77309411328 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 8384320 (mod 8388608): B = 77269899538 (mod 77309411328), clock 33, endpoint 10455007061 + 10460353203 z. -/
def route1096 : Chain :=
  ⟨⟨77269899538, 77309411328⟩, 33, [], 33⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77269899538 77309411328 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 8384330 (mod 8388608): B = 77269991698 (mod 77309411328), clock 33, endpoint 1161668837 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨77269991698, 77309411328⟩, 33, [], 33⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77269991698 77309411328 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 8384596 (mod 8388608): B = 77272443154 (mod 77309411328), clock 33, endpoint 1161705692 + 1162261467 z. -/
def route1098 : Chain :=
  ⟨⟨77272443154, 77309411328⟩, 33, [], 33⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77272443154 77309411328 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 8384634 (mod 8388608): B = 77272793362 (mod 77309411328), clock 33, endpoint 1161710957 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨77272793362, 77309411328⟩, 33, [], 33⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77272793362 77309411328 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 8384961 (mod 8388608): B = 77275806994 (mod 77309411328), clock 33, endpoint 10455806369 + 10460353203 z. -/
def route1100 : Chain :=
  ⟨⟨77275806994, 77309411328⟩, 33, [], 33⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77275806994 77309411328 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 8385010 (mod 8388608): B = 77276258578 (mod 77309411328), clock 33, endpoint 10455867470 + 10460353203 z. -/
def route1101 : Chain :=
  ⟨⟨77276258578, 77309411328⟩, 33, [], 33⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77276258578 77309411328 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 8385055 (mod 8388608): B = 77276673298 (mod 77309411328), clock 33, endpoint 387256430 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨77276673298, 77309411328⟩, 33, [], 33⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77276673298 77309411328 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 8385083 (mod 8388608): B = 77276931346 (mod 77309411328), clock 33, endpoint 3485319500 + 3486784401 z. -/
def route1103 : Chain :=
  ⟨⟨77276931346, 77309411328⟩, 33, [], 33⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77276931346 77309411328 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 8385128 (mod 8388608): B = 77277346066 (mod 77309411328), clock 33, endpoint 1161779402 + 1162261467 z. -/
def route1104 : Chain :=
  ⟨⟨77277346066, 77309411328⟩, 33, [], 33⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77277346066 77309411328 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 8385550 (mod 8388608): B = 77281235218 (mod 77309411328), clock 33, endpoint 3485513612 + 3486784401 z. -/
def route1105 : Chain :=
  ⟨⟨77281235218, 77309411328⟩, 33, [], 33⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77281235218 77309411328 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 8385823 (mod 8388608): B = 77283751186 (mod 77309411328), clock 33, endpoint 387291899 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨77283751186, 77309411328⟩, 33, [], 33⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77283751186 77309411328 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 8385914 (mod 8388608): B = 77284589842 (mod 77309411328), clock 33, endpoint 3485664911 + 3486784401 z. -/
def route1107 : Chain :=
  ⟨⟨77284589842, 77309411328⟩, 33, [], 33⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77284589842 77309411328 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 8385967 (mod 8388608): B = 77285078290 (mod 77309411328), clock 33, endpoint 387298550 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨77285078290, 77309411328⟩, 33, [], 33⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77285078290 77309411328 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 8386431 (mod 8388608): B = 77289354514 (mod 77309411328), clock 33, endpoint 387319979 + 387420489 z. -/
def route1109 : Chain :=
  ⟨⟨77289354514, 77309411328⟩, 33, [], 33⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77289354514 77309411328 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 8386448 (mod 8388608): B = 77289511186 (mod 77309411328), clock 33, endpoint 1161962291 + 1162261467 z. -/
def route1110 : Chain :=
  ⟨⟨77289511186, 77309411328⟩, 33, [], 33⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77289511186 77309411328 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 8386462 (mod 8388608): B = 77289640210 (mod 77309411328), clock 33, endpoint 3485892692 + 3486784401 z. -/
def route1111 : Chain :=
  ⟨⟨77289640210, 77309411328⟩, 33, [], 33⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77289640210 77309411328 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 8386562 (mod 8388608): B = 77290561810 (mod 77309411328), clock 33, endpoint 1161978086 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨77290561810, 77309411328⟩, 33, [], 33⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77290561810 77309411328 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 8386647 (mod 8388608): B = 77291345170 (mod 77309411328), clock 33, endpoint 3485969588 + 3486784401 z. -/
def route1113 : Chain :=
  ⟨⟨77291345170, 77309411328⟩, 33, [], 33⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77291345170 77309411328 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 8386714 (mod 8388608): B = 77291962642 (mod 77309411328), clock 33, endpoint 1161999146 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨77291962642, 77309411328⟩, 33, [], 33⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77291962642 77309411328 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 8386842 (mod 8388608): B = 77293142290 (mod 77309411328), clock 33, endpoint 3486050642 + 3486784401 z. -/
def route1115 : Chain :=
  ⟨⟨77293142290, 77309411328⟩, 33, [], 33⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77293142290 77309411328 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 8386889 (mod 8388608): B = 77293575442 (mod 77309411328), clock 33, endpoint 10458210530 + 10460353203 z. -/
def route1116 : Chain :=
  ⟨⟨77293575442, 77309411328⟩, 33, [], 33⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77293575442 77309411328 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 8387343 (mod 8388608): B = 77297759506 (mod 77309411328), clock 33, endpoint 387362099 + 387420489 z. -/
def route1117 : Chain :=
  ⟨⟨77297759506, 77309411328⟩, 33, [], 33⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77297759506 77309411328 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 8387406 (mod 8388608): B = 77298340114 (mod 77309411328), clock 33, endpoint 31376565638 + 31381059609 z. -/
def route1118 : Chain :=
  ⟨⟨77298340114, 77309411328⟩, 33, [], 33⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77298340114 77309411328 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 8387766 (mod 8388608): B = 77301657874 (mod 77309411328), clock 33, endpoint 3486434708 + 3486784401 z. -/
def route1119 : Chain :=
  ⟨⟨77301657874, 77309411328⟩, 33, [], 33⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77301657874 77309411328 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 8388114 (mod 8388608): B = 77304865042 (mod 77309411328), clock 33, endpoint 31379214206 + 31381059609 z. -/
def route1120 : Chain :=
  ⟨⟨77304865042, 77309411328⟩, 33, [], 33⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77304865042 77309411328 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 8388126 (mod 8388608): B = 77304975634 (mod 77309411328), clock 33, endpoint 387398261 + 387420489 z. -/
def route1121 : Chain :=
  ⟨⟨77304975634, 77309411328⟩, 33, [], 33⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77304975634 77309411328 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 8388138 (mod 8388608): B = 77305086226 (mod 77309411328), clock 33, endpoint 10459767998 + 10460353203 z. -/
def route1122 : Chain :=
  ⟨⟨77305086226, 77309411328⟩, 33, [], 33⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77305086226 77309411328 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 8388475 (mod 8388608): B = 77308192018 (mod 77309411328), clock 33, endpoint 10460188226 + 10460353203 z. -/
def route1123 : Chain :=
  ⟨⟨77308192018, 77309411328⟩, 33, [], 33⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77308192018 77309411328 :=
  path (face J) hinv route1123 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth23Z
