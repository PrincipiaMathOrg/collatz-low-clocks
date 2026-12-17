import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6) depth 17: 1065 merged classes

Row (2,6) is `B = 1810 + 36864 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(through UnifiedMergedRow6Depth16 n-feacbe5b1c); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 121, 252, 314, 572, 685, 735, 754, 761, 971, 1026, 1061, 1121, 1290, 1366, 1439, 1508, 1722, 1759, 2005, 2046, 2551, 2553, 2984, 3326, 3512, 3514, 3965, 4118, 4153, 4287, 4703, 5202, 5221, 5278, 5397, 5552, 5832, 6004, 6040, 6258, 6415, 6465, 6479, 6484, 6628, 6714, 6912, 6993, 7132, 7190, 7246, 7305, 7413, 7464, 7586, 7659, 7723, 7810, 8168, 8232, 8245, 8343, 8585, 8677, 8689, 8715, 8832, 9129, 9227, 9337, 9790, 9883, 9998, 10338, 10373, 10476, 10590, 10656, 10928, 11076, 11261, 11391, 11429, 11448, 11489, 11544, 11658, 11751, 11768, 12100, 12343, 12427, 12447, 12565, 12653, 12730, 12959, 13052, 13201, 13749, 13918, 13929, 14208, 14428, 14691, 14959, 15048, 15452, 15483, 15682, 15950, 16022, 16070, 16159, 16297, 16405, 16501, 16593, 16650, 16700, 16865, 16969, 17010, 17091, 17133, 17179, 17200, 17385, 17416, 17611, 17708, 18054, 18398, 18440, 18442, 18506, 18609, 18647, 18679, 18725, 18732, 18855, 18902, 19006, 19137, 19215, 19233, 19441, 19677, 19873, 20137, 20149, 20325, 20423, 20706, 20968, 21186, 21194, 21343, 21384, 21388, 21400, 21412, 21446, 21550, 21560, 21664, 21665, 21719, 21834, 21974, 22002, 22212, 22253, 22295, 22344, 22606, 22644, 22706, 23137, 23192, 23368, 23422, 23605, 23623, 23761, 23925, 24151, 24164, 24191, 24248, 24443, 24452, 24492, 24509, 24614, 24945, 25144, 25277, 25301, 25351, 25426, 25456, 25492, 25630, 25744, 25879, 25906, 26082, 26119, 26450, 26695, 27131, 27141, 27146, 27204, 27302, 27449, 27543, 27601, 27697, 27713, 27864, 27896, 28006, 28072, 28373, 28396, 28417, 28432, 28449, 28658, 29069, 29072, 29140, 29142, 29356, 29450, 29573, 29629, 29982, 30063, 30380, 30411, 30468, 30591, 30936, 31345, 31364, 31557, 31615, 31617, 31895, 31938, 31964, 32157, 32164, 32354, 32408, 32539, 32551, 32557, 32570, 32580, 32862, 32916, 32917, 32956, 33368, 33372, 33802, 33852, 33886, 33902, 34143, 34162, 34369, 34560, 34693, 34801, 34878, 35045, 35058, 35065, 35121, 35122, 35221, 35253, 35310, 35444, 35584, 35642, 35839, 36201, 36366, 36445, 36497, 36649, 36914, 36930, 37053, 37102, 37515, 37572, 37634, 38024, 38124, 38176, 38422, 38953, 38985, 39021, 39079, 39525, 39569, 39621, 39757, 39880, 39984, 40015, 40279, 40302, 40380, 40530, 40610, 40769, 40778, 40784, 40833, 40834, 41230, 41247, 41259, 41288, 41768, 41802, 42254, 42420, 42872, 42981, 43050, 43550, 43586, 43605, 44011, 44018, 44113, 44152, 44225, 44454, 44568, 44604, 44645, 44932, 45010, 45246, 45270, 45487, 45583, 45778, 45814, 45921, 46223, 46292, 46318, 46417, 46449, 46583, 46884, 47033, 47092, 47337, 47485, 47524, 47562, 47581, 47796, 48015, 48016, 48022, 48132, 48296, 48300, 48864, 49036, 49040, 49090, 49094, 49316, 49496, 49729, 49973, 49986, 49993, 50050, 50060, 50105, 50170, 50238, 50398, 50502, 50823, 50824, 50916, 51164, 51199, 51842, 52030, 52094, 52374, 52423, 52426, 52821, 52998, 53178, 53278, 53353, 53369, 53388, 53450, 53737, 54294, 54453, 54574, 54782, 54799, 54800, 54801, 54949, 54962, 55045, 55138, 55207, 55214, 55389, 55422, 55654, 55666, 55735, 55800, 55986, 56100, 56278, 56309, 56683, 56779, 57006, 57085, 57167, 57419, 57431, 57456, 57630, 57645, 57685, 57739, 57909, 58080, 58273, 58287, 58288, 58411, 58654, 58681, 58704, 58709, 58930, 58946, 59080, 59211, 59573, 59664, 59670, 59753, 59925, 59964, 60174, 60239, 60406, 60511, 60688, 60734, 60806, 60868, 61149, 61151, 61169, 61301, 61471, 61473, 61483, 61532, 61568, 61757, 61812, 61943, 62943, 62944, 63038, 63478, 63657, 63790, 63940, 63968, 64017, 64086, 64156, 64157, 64225, 64424, 64549, 64719, 64812, 64867, 64901, 64909, 64952, 65264, 65429, 65618, 65649, 65682, 65942, 65963, 65978, 65995, 66118, 66158, 66222, 66308, 66505, 66648, 66674, 66796, 66900, 66908, 67186, 67390, 67397, 67505, 67879, 67957, 67973, 68183, 68432, 68613, 68881, 69105, 69161, 69230, 69448, 69483, 69727, 69890, 69905, 70109, 70188, 70246, 70292, 70386, 70594, 70646, 70689, 70769, 70788, 70914, 70924, 71028, 71037, 71101, 71121, 71160, 71341, 71370, 71510, 71901, 72121, 72285, 72378, 72441, 72454, 72481, 72497, 72503, 72610, 73008, 73180, 73318, 73351, 73365, 73402, 73442, 73461, 73685, 73687, 73858, 73867, 73996, 74093, 74212, 74366, 74486, 74552, 74621, 74824, 74853, 74861, 74992, 75050, 75385, 75390, 75444, 75570, 75670, 75734, 75927, 76097, 76285, 76455, 76460, 76568, 76625, 76948, 77096, 77097, 77159, 77192, 77193, 77307, 77400, 77478, 77573, 77599, 77740, 77756, 77766, 77832, 77925, 78315, 78477, 78501, 78608, 78624, 78663, 78945, 79153, 79165, 79365, 79371, 79624, 79879, 79966, 80022, 80087, 80263, 80357, 80359, 80418, 80486, 80489, 80577, 80637, 80903, 81046, 81094, 81096, 81150, 81164, 81281, 81345, 81602, 81660, 81720, 81828, 81950, 82085, 82114, 82224, 82233, 82904, 83103, 83111, 83317, 83477, 83543, 83561, 83749, 84271, 84326, 84412, 84541, 84561, 84623, 84657, 84881, 85063, 85109, 85239, 85314, 85342, 85560, 85572, 85574, 85656, 85672, 85716, 85817, 86014, 86165, 86295, 86332, 86376, 86408, 86409, 86766, 87038, 87061, 87209, 87343, 87823, 87882, 88101, 88161, 88162, 88311, 88334, 88370, 88622, 89036, 89304, 89511, 89520, 89575, 89576, 89614, 89781, 89813, 89897, 90123, 90146, 90498, 90529, 90544, 90692, 90793, 90876, 90937, 91007, 91273, 91424, 91553, 92101, 92297, 92308, 92320, 92328, 92554, 92760, 92799, 92800, 92806, 92853, 92967, 93080, 93258, 93591, 93796, 93824, 93855, 93997, 94081, 94100, 94212, 94268, 94325, 94456, 94497, 94513, 94673, 94813, 94983, 95115, 95120, 95159, 95191, 95285, 95457, 95474, 95492, 95819, 95964, 96221, 96305, 96481, 96485, 96868, 97039, 97104, 97158, 97268, 97292, 97361, 97378, 97528, 97782, 97836, 98257, 98471, 98539, 98728, 98772, 98792, 98831, 98847, 99019, 99195, 99218, 99463, 99530, 99551, 99563, 99565, 99566, 99772, 100038, 100132, 100167, 100438, 100496, 100810, 100977, 100996, 101009, 101062, 101185, 101197, 101319, 101341, 101564, 101632, 101764, 101771, 101789, 101844, 101970, 102015, 102072, 102184, 102751, 103298, 103316, 103664, 103685, 103785, 103880, 104049, 104052, 104116, 104342, 104376, 104408, 104583, 104674, 104789, 104958, 105444, 105503, 105521, 105698, 105721, 105966, 106069, 106352, 106481, 106485, 106670, 106768, 106843, 106927, 106953, 106990, 107056, 107274, 107275, 107444, 107688, 107695, 107822, 108048, 108171, 108235, 108300, 108464, 108473, 108805, 108893, 109252, 109253, 109341, 109478, 109911, 110027, 110048, 110402, 110726, 110780, 110931, 111007, 111137, 111149, 111328, 111413, 111744, 111903, 111967, 112361, 112760, 112852, 112990, 112993, 113268, 113637, 113643, 113759, 114268, 114317, 114391, 114395, 114398, 114401, 114629, 114642, 114738, 114881, 115060, 115378, 115698, 115924, 115985, 116108, 116163, 116232, 116370, 116421, 116473, 116490, 116805, 116879, 116894, 117131, 117170, 117238, 117265, 117286, 117574, 117681, 117717, 117847, 117903, 118123, 118471, 118669, 118818, 118884, 118891, 119044, 119128, 119204, 119367, 119432, 119442, 119470, 119511, 119693, 119712, 119753, 119863, 119941, 120454, 120509, 120649, 120847, 120863, 120906, 121351, 121409, 121470, 121506, 121976, 122093, 122148, 122184, 122210, 122609, 123283, 123369, 123504, 123532, 123608, 123618, 123860, 123922, 123937, 123954, 124389, 124487, 124669, 124702, 124806, 124839, 125367, 125380, 125464, 125830, 125870, 126142, 126256, 126341, 126388, 126441, 126508, 126840, 126843, 126846, 126869, 126894, 127014, 127064, 127412, 127442, 127756, 127864, 128075, 128086, 128144, 128301, 128565, 128621, 128648, 128728, 128779, 128913, 128988, 128996, 129005, 129080, 129099, 129110, 129196, 129319, 129645, 129666, 129815, 129836, 129838, 129893, 130014, 130023, 130087, 130306, 130440, 130456, 130601, 130626, 130747 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 29, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1065/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-6 class `n = 106 (mod 128)` (excluded largest
subclasses: none). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow6Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 121 (mod 131072): B = 4462354 (mod 4831838208), clock 29, endpoint 357797 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨4462354, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4462354 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 252 (mod 131072): B = 9291538 (mod 4831838208), clock 29, endpoint 745004 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨9291538, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9291538 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 314 (mod 131072): B = 11577106 (mod 4831838208), clock 29, endpoint 928262 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨11577106, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11577106 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 572 (mod 131072): B = 21088018 (mod 4831838208), clock 29, endpoint 5072564 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨21088018, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21088018 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 685 (mod 131072): B = 25253650 (mod 4831838208), clock 29, endpoint 2024858 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨25253650, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25253650 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 735 (mod 131072): B = 27096850 (mod 4831838208), clock 29, endpoint 2172647 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨27096850, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27096850 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 754 (mod 131072): B = 27797266 (mod 4831838208), clock 29, endpoint 2228807 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨27797266, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27797266 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 761 (mod 131072): B = 28055314 (mod 4831838208), clock 29, endpoint 2249498 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨28055314, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28055314 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 971 (mod 131072): B = 35796754 (mod 4831838208), clock 29, endpoint 956738 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨35796754, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35796754 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1026 (mod 131072): B = 37824274 (mod 4831838208), clock 29, endpoint 1010927 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨37824274, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37824274 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1061 (mod 131072): B = 39114514 (mod 4831838208), clock 29, endpoint 28226090 + 3486784401 z. -/
def route10 : Chain :=
  ⟨⟨39114514, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39114514 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1121 (mod 131072): B = 41326354 (mod 4831838208), clock 29, endpoint 1104527 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨41326354, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41326354 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1290 (mod 131072): B = 47556370 (mod 4831838208), clock 29, endpoint 1271036 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨47556370, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47556370 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1366 (mod 131072): B = 50358034 (mod 4831838208), clock 29, endpoint 12113246 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨50358034, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50358034 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1439 (mod 131072): B = 53049106 (mod 4831838208), clock 29, endpoint 4253519 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨53049106, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53049106 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1508 (mod 131072): B = 55592722 (mod 4831838208), clock 29, endpoint 4457468 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨55592722, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55592722 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1722 (mod 131072): B = 63481618 (mod 4831838208), clock 29, endpoint 5090006 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨63481618, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63481618 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1759 (mod 131072): B = 64845586 (mod 4831838208), clock 29, endpoint 15598109 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨64845586, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64845586 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2005 (mod 131072): B = 73914130 (mod 4831838208), clock 29, endpoint 5926493 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨73914130, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73914130 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2046 (mod 131072): B = 75425554 (mod 4831838208), clock 29, endpoint 2015894 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨75425554, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75425554 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2551 (mod 131072): B = 94041874 (mod 4831838208), clock 29, endpoint 22621052 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨94041874, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94041874 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2553 (mod 131072): B = 94115602 (mod 4831838208), clock 29, endpoint 2515421 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨94115602, 4831838208⟩, 29, [], 29⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94115602 4831838208 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2984 (mod 131072): B = 110003986 (mod 4831838208), clock 29, endpoint 26460614 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨110003986, 4831838208⟩, 29, [], 29⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110003986 4831838208 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3326 (mod 131072): B = 122611474 (mod 4831838208), clock 29, endpoint 3277028 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨122611474, 4831838208⟩, 29, [], 29⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122611474 4831838208 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3512 (mod 131072): B = 129468178 (mod 4831838208), clock 29, endpoint 31142576 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨129468178, 4831838208⟩, 29, [], 29⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129468178 4831838208 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3514 (mod 131072): B = 129541906 (mod 4831838208), clock 29, endpoint 3462257 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨129541906, 4831838208⟩, 29, [], 29⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129541906 4831838208 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3965 (mod 131072): B = 146167570 (mod 4831838208), clock 29, endpoint 11719829 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨146167570, 4831838208⟩, 29, [], 29⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146167570 4831838208 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4118 (mod 131072): B = 151807762 (mod 4831838208), clock 29, endpoint 4057355 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨151807762, 4831838208⟩, 29, [], 29⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151807762 4831838208 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4153 (mod 131072): B = 153098002 (mod 4831838208), clock 29, endpoint 12275516 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨153098002, 4831838208⟩, 29, [], 29⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153098002 4831838208 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4287 (mod 131072): B = 158037778 (mod 4831838208), clock 29, endpoint 4223864 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨158037778, 4831838208⟩, 29, [], 29⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158037778 4831838208 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4703 (mod 131072): B = 173373202 (mod 4831838208), clock 29, endpoint 4633733 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨173373202, 4831838208⟩, 29, [], 29⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173373202 4831838208 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5202 (mod 131072): B = 191768338 (mod 4831838208), clock 29, endpoint 15376133 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨191768338, 4831838208⟩, 29, [], 29⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191768338 4831838208 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5221 (mod 131072): B = 192468754 (mod 4831838208), clock 29, endpoint 15432293 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨192468754, 4831838208⟩, 29, [], 29⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192468754 4831838208 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5278 (mod 131072): B = 194570002 (mod 4831838208), clock 29, endpoint 1733420 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨194570002, 4831838208⟩, 29, [], 29⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194570002 4831838208 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5397 (mod 131072): B = 198956818 (mod 4831838208), clock 29, endpoint 15952511 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨198956818, 4831838208⟩, 29, [], 29⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198956818 4831838208 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5552 (mod 131072): B = 204670738 (mod 4831838208), clock 29, endpoint 5470220 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨204670738, 4831838208⟩, 29, [], 29⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 204670738 4831838208 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5832 (mod 131072): B = 214992658 (mod 4831838208), clock 29, endpoint 17238278 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨214992658, 4831838208⟩, 29, [], 29⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214992658 4831838208 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6004 (mod 131072): B = 221333266 (mod 4831838208), clock 29, endpoint 5915558 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨221333266, 4831838208⟩, 29, [], 29⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221333266 4831838208 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6040 (mod 131072): B = 222660370 (mod 4831838208), clock 29, endpoint 5951027 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨222660370, 4831838208⟩, 29, [], 29⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222660370 4831838208 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6258 (mod 131072): B = 230696722 (mod 4831838208), clock 29, endpoint 18497441 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨230696722, 4831838208⟩, 29, [], 29⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230696722 4831838208 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6415 (mod 131072): B = 236484370 (mod 4831838208), clock 29, endpoint 18961499 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨236484370, 4831838208⟩, 29, [], 29⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236484370 4831838208 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6465 (mod 131072): B = 238327570 (mod 4831838208), clock 29, endpoint 19109288 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨238327570, 4831838208⟩, 29, [], 29⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238327570 4831838208 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6479 (mod 131072): B = 238843666 (mod 4831838208), clock 29, endpoint 57452006 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨238843666, 4831838208⟩, 29, [], 29⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238843666 4831838208 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6484 (mod 131072): B = 239027986 (mod 4831838208), clock 29, endpoint 19165448 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨239027986, 4831838208⟩, 29, [], 29⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239027986 4831838208 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6628 (mod 131072): B = 244336402 (mod 4831838208), clock 29, endpoint 58773242 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨244336402, 4831838208⟩, 29, [], 29⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244336402 4831838208 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6714 (mod 131072): B = 247506706 (mod 4831838208), clock 29, endpoint 19845278 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨247506706, 4831838208⟩, 29, [], 29⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247506706 4831838208 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6912 (mod 131072): B = 254805778 (mod 4831838208), clock 29, endpoint 6810176 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨254805778, 4831838208⟩, 29, [], 29⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254805778 4831838208 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6993 (mod 131072): B = 257791762 (mod 4831838208), clock 29, endpoint 20669942 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨257791762, 4831838208⟩, 29, [], 29⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257791762 4831838208 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7132 (mod 131072): B = 262915858 (mod 4831838208), clock 29, endpoint 63242390 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨262915858, 4831838208⟩, 29, [], 29⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262915858 4831838208 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7190 (mod 131072): B = 265053970 (mod 4831838208), clock 29, endpoint 21252233 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨265053970, 4831838208⟩, 29, [], 29⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265053970 4831838208 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7246 (mod 131072): B = 267118354 (mod 4831838208), clock 29, endpoint 7139252 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨267118354, 4831838208⟩, 29, [], 29⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267118354 4831838208 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7305 (mod 131072): B = 269293330 (mod 4831838208), clock 29, endpoint 7197383 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨269293330, 4831838208⟩, 29, [], 29⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269293330 4831838208 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7413 (mod 131072): B = 273274642 (mod 4831838208), clock 29, endpoint 591607010 + 10460353203 z. -/
def route52 : Chain :=
  ⟨⟨273274642, 4831838208⟩, 29, [], 29⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273274642 4831838208 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7464 (mod 131072): B = 275154706 (mod 4831838208), clock 29, endpoint 22062116 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨275154706, 4831838208⟩, 29, [], 29⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275154706 4831838208 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7586 (mod 131072): B = 279652114 (mod 4831838208), clock 29, endpoint 7474241 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨279652114, 4831838208⟩, 29, [], 29⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279652114 4831838208 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7659 (mod 131072): B = 282343186 (mod 4831838208), clock 29, endpoint 22638494 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨282343186, 4831838208⟩, 29, [], 29⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282343186 4831838208 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7723 (mod 131072): B = 284702482 (mod 4831838208), clock 29, endpoint 68482991 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨284702482, 4831838208⟩, 29, [], 29⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284702482 4831838208 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7810 (mod 131072): B = 287909650 (mod 4831838208), clock 29, endpoint 69254453 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨287909650, 4831838208⟩, 29, [], 29⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287909650 4831838208 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 8168 (mod 131072): B = 301106962 (mod 4831838208), clock 29, endpoint 24142988 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨301106962, 4831838208⟩, 29, [], 29⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301106962 4831838208 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 8232 (mod 131072): B = 303466258 (mod 4831838208), clock 29, endpoint 72996473 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨303466258, 4831838208⟩, 29, [], 29⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303466258 4831838208 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 8245 (mod 131072): B = 303945490 (mod 4831838208), clock 29, endpoint 8123528 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨303945490, 4831838208⟩, 29, [], 29⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303945490 4831838208 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8343 (mod 131072): B = 307558162 (mod 4831838208), clock 29, endpoint 73980749 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨307558162, 4831838208⟩, 29, [], 29⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307558162 4831838208 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 8585 (mod 131072): B = 316479250 (mod 4831838208), clock 29, endpoint 8458517 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨316479250, 4831838208⟩, 29, [], 29⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316479250 4831838208 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 8677 (mod 131072): B = 319870738 (mod 4831838208), clock 29, endpoint 25647482 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨319870738, 4831838208⟩, 29, [], 29⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319870738 4831838208 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 8689 (mod 131072): B = 320313106 (mod 4831838208), clock 29, endpoint 25682951 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨320313106, 4831838208⟩, 29, [], 29⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320313106 4831838208 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 8715 (mod 131072): B = 321271570 (mod 4831838208), clock 29, endpoint 25759802 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨321271570, 4831838208⟩, 29, [], 29⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321271570 4831838208 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 8832 (mod 131072): B = 325584658 (mod 4831838208), clock 29, endpoint 8701877 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨325584658, 4831838208⟩, 29, [], 29⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325584658 4831838208 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 9129 (mod 131072): B = 336533266 (mod 4831838208), clock 29, endpoint 26983496 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨336533266, 4831838208⟩, 29, [], 29⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336533266 4831838208 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 9227 (mod 131072): B = 340145938 (mod 4831838208), clock 29, endpoint 9091055 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨340145938, 4831838208⟩, 29, [], 29⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340145938 4831838208 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 9337 (mod 131072): B = 344200978 (mod 4831838208), clock 29, endpoint 82794899 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨344200978, 4831838208⟩, 29, [], 29⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344200978 4831838208 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 9790 (mod 131072): B = 360900370 (mod 4831838208), clock 29, endpoint 28937270 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨360900370, 4831838208⟩, 29, [], 29⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360900370 4831838208 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 9883 (mod 131072): B = 364328722 (mod 4831838208), clock 29, endpoint 29212157 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨364328722, 4831838208⟩, 29, [], 29⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364328722 4831838208 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 9998 (mod 131072): B = 368568082 (mod 4831838208), clock 29, endpoint 9850691 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨368568082, 4831838208⟩, 29, [], 29⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368568082 4831838208 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 10338 (mod 131072): B = 381101842 (mod 4831838208), clock 29, endpoint 10185680 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨381101842, 4831838208⟩, 29, [], 29⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381101842 4831838208 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 10373 (mod 131072): B = 382392082 (mod 4831838208), clock 29, endpoint 30660491 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨382392082, 4831838208⟩, 29, [], 29⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382392082 4831838208 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 10476 (mod 131072): B = 386189074 (mod 4831838208), clock 29, endpoint 3440549 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨386189074, 4831838208⟩, 29, [], 29⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386189074 4831838208 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 10590 (mod 131072): B = 390391570 (mod 4831838208), clock 29, endpoint 3477989 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨390391570, 4831838208⟩, 29, [], 29⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390391570 4831838208 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 10656 (mod 131072): B = 392824594 (mod 4831838208), clock 29, endpoint 31496978 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨392824594, 4831838208⟩, 29, [], 29⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392824594 4831838208 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 10928 (mod 131072): B = 402851602 (mod 4831838208), clock 29, endpoint 3588995 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨402851602, 4831838208⟩, 29, [], 29⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402851602 4831838208 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 11076 (mod 131072): B = 408307474 (mod 4831838208), clock 29, endpoint 98215220 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨408307474, 4831838208⟩, 29, [], 29⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408307474 4831838208 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 11261 (mod 131072): B = 415127314 (mod 4831838208), clock 29, endpoint 11095076 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨415127314, 4831838208⟩, 29, [], 29⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415127314 4831838208 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 11391 (mod 131072): B = 419919634 (mod 4831838208), clock 29, endpoint 33669479 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨419919634, 4831838208⟩, 29, [], 29⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419919634 4831838208 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 11429 (mod 131072): B = 421320466 (mod 4831838208), clock 29, endpoint 33781799 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨421320466, 4831838208⟩, 29, [], 29⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421320466 4831838208 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 11448 (mod 131072): B = 422020882 (mod 4831838208), clock 29, endpoint 33837959 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨422020882, 4831838208⟩, 29, [], 29⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422020882 4831838208 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 11489 (mod 131072): B = 423532306 (mod 4831838208), clock 29, endpoint 11319716 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨423532306, 4831838208⟩, 29, [], 29⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423532306 4831838208 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 11544 (mod 131072): B = 425559826 (mod 4831838208), clock 29, endpoint 11373905 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨425559826, 4831838208⟩, 29, [], 29⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425559826 4831838208 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 11658 (mod 131072): B = 429762322 (mod 4831838208), clock 29, endpoint 11486225 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨429762322, 4831838208⟩, 29, [], 29⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429762322 4831838208 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 11751 (mod 131072): B = 433190674 (mod 4831838208), clock 29, endpoint 11577854 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨433190674, 4831838208⟩, 29, [], 29⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433190674 4831838208 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 11768 (mod 131072): B = 433817362 (mod 4831838208), clock 29, endpoint 104351429 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨433817362, 4831838208⟩, 29, [], 29⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433817362 4831838208 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 12100 (mod 131072): B = 446056210 (mod 4831838208), clock 29, endpoint 321886163 + 3486784401 z. -/
def route89 : Chain :=
  ⟨⟨446056210, 4831838208⟩, 29, [], 29⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446056210 4831838208 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 12343 (mod 131072): B = 455014162 (mod 4831838208), clock 29, endpoint 109450154 + 1162261467 z. -/
def route90 : Chain :=
  ⟨⟨455014162, 4831838208⟩, 29, [], 29⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455014162 4831838208 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 12427 (mod 131072): B = 458110738 (mod 4831838208), clock 29, endpoint 110195012 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨458110738, 4831838208⟩, 29, [], 29⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458110738 4831838208 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 12447 (mod 131072): B = 458848018 (mod 4831838208), clock 29, endpoint 36790787 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨458848018, 4831838208⟩, 29, [], 29⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458848018 4831838208 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 12565 (mod 131072): B = 463197970 (mod 4831838208), clock 29, endpoint 111418706 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨463197970, 4831838208⟩, 29, [], 29⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463197970 4831838208 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 12653 (mod 131072): B = 466442002 (mod 4831838208), clock 29, endpoint 112199033 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨466442002, 4831838208⟩, 29, [], 29⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466442002 4831838208 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 12730 (mod 131072): B = 469280530 (mod 4831838208), clock 29, endpoint 37627274 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨469280530, 4831838208⟩, 29, [], 29⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 469280530 4831838208 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 12959 (mod 131072): B = 477722386 (mod 4831838208), clock 29, endpoint 12768050 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨477722386, 4831838208⟩, 29, [], 29⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477722386 4831838208 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 13052 (mod 131072): B = 481150738 (mod 4831838208), clock 29, endpoint 12859679 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨481150738, 4831838208⟩, 29, [], 29⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481150738 4831838208 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 13201 (mod 131072): B = 486643474 (mod 4831838208), clock 29, endpoint 39019448 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨486643474, 4831838208⟩, 29, [], 29⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486643474 4831838208 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 13749 (mod 131072): B = 506844946 (mod 4831838208), clock 29, endpoint 13546406 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨506844946, 4831838208⟩, 29, [], 29⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506844946 4831838208 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 13918 (mod 131072): B = 513074962 (mod 4831838208), clock 29, endpoint 123416237 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨513074962, 4831838208⟩, 29, [], 29⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513074962 4831838208 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 13929 (mod 131072): B = 513480466 (mod 4831838208), clock 29, endpoint 41171258 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨513480466, 4831838208⟩, 29, [], 29⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 513480466 4831838208 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 14208 (mod 131072): B = 523765522 (mod 4831838208), clock 29, endpoint 4666214 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨523765522, 4831838208⟩, 29, [], 29⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523765522 4831838208 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 14428 (mod 131072): B = 531875602 (mod 4831838208), clock 29, endpoint 42646196 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨531875602, 4831838208⟩, 29, [], 29⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531875602 4831838208 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 14691 (mod 131072): B = 541570834 (mod 4831838208), clock 29, endpoint 14474522 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨541570834, 4831838208⟩, 29, [], 29⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541570834 4831838208 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 14959 (mod 131072): B = 551450386 (mod 4831838208), clock 29, endpoint 44215715 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨551450386, 4831838208⟩, 29, [], 29⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551450386 4831838208 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 15048 (mod 131072): B = 554731282 (mod 4831838208), clock 29, endpoint 133436342 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨554731282, 4831838208⟩, 29, [], 29⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554731282 4831838208 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 15452 (mod 131072): B = 569624338 (mod 4831838208), clock 29, endpoint 5074769 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨569624338, 4831838208⟩, 29, [], 29⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569624338 4831838208 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 15483 (mod 131072): B = 570767122 (mod 4831838208), clock 29, endpoint 15254849 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨570767122, 4831838208⟩, 29, [], 29⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570767122 4831838208 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 15682 (mod 131072): B = 578103058 (mod 4831838208), clock 29, endpoint 46352747 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨578103058, 4831838208⟩, 29, [], 29⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578103058 4831838208 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 15950 (mod 131072): B = 587982610 (mod 4831838208), clock 29, endpoint 47144897 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨587982610, 4831838208⟩, 29, [], 29⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587982610 4831838208 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 16022 (mod 131072): B = 590636818 (mod 4831838208), clock 29, endpoint 5261969 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨590636818, 4831838208⟩, 29, [], 29⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590636818 4831838208 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 16070 (mod 131072): B = 592406290 (mod 4831838208), clock 29, endpoint 15833198 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨592406290, 4831838208⟩, 29, [], 29⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592406290 4831838208 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 16159 (mod 131072): B = 595687186 (mod 4831838208), clock 29, endpoint 143287967 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨595687186, 4831838208⟩, 29, [], 29⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595687186 4831838208 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 16297 (mod 131072): B = 600774418 (mod 4831838208), clock 29, endpoint 144511661 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨600774418, 4831838208⟩, 29, [], 29⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600774418 4831838208 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 16405 (mod 131072): B = 604755730 (mod 4831838208), clock 29, endpoint 48489779 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨604755730, 4831838208⟩, 29, [], 29⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 604755730 4831838208 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 16501 (mod 131072): B = 608294674 (mod 4831838208), clock 29, endpoint 16257845 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨608294674, 4831838208⟩, 29, [], 29⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608294674 4831838208 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 16593 (mod 131072): B = 611686162 (mod 4831838208), clock 29, endpoint 49045466 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨611686162, 4831838208⟩, 29, [], 29⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 611686162 4831838208 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 16650 (mod 131072): B = 613787410 (mod 4831838208), clock 29, endpoint 49213946 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨613787410, 4831838208⟩, 29, [], 29⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613787410 4831838208 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 16700 (mod 131072): B = 615630610 (mod 4831838208), clock 29, endpoint 49361735 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨615630610, 4831838208⟩, 29, [], 29⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 615630610 4831838208 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 16865 (mod 131072): B = 621713170 (mod 4831838208), clock 29, endpoint 5538827 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨621713170, 4831838208⟩, 29, [], 29⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621713170 4831838208 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 16969 (mod 131072): B = 625547026 (mod 4831838208), clock 29, endpoint 4062704060 + 31381059609 z. -/
def route121 : Chain :=
  ⟨⟨625547026, 4831838208⟩, 29, [], 29⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 625547026 4831838208 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 17010 (mod 131072): B = 627058450 (mod 4831838208), clock 29, endpoint 16759343 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨627058450, 4831838208⟩, 29, [], 29⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 627058450 4831838208 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 17091 (mod 131072): B = 630044434 (mod 4831838208), clock 29, endpoint 5613050 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨630044434, 4831838208⟩, 29, [], 29⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630044434 4831838208 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 17133 (mod 131072): B = 631592722 (mod 4831838208), clock 29, endpoint 50641589 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨631592722, 4831838208⟩, 29, [], 29⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 631592722 4831838208 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 17179 (mod 131072): B = 633288466 (mod 4831838208), clock 29, endpoint 16925852 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨633288466, 4831838208⟩, 29, [], 29⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633288466 4831838208 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 17200 (mod 131072): B = 634062610 (mod 4831838208), clock 29, endpoint 16946543 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨634062610, 4831838208⟩, 29, [], 29⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634062610 4831838208 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 17385 (mod 131072): B = 640882450 (mod 4831838208), clock 29, endpoint 51386447 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨640882450, 4831838208⟩, 29, [], 29⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640882450 4831838208 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 17416 (mod 131072): B = 642025234 (mod 4831838208), clock 29, endpoint 51478076 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨642025234, 4831838208⟩, 29, [], 29⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642025234 4831838208 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 17611 (mod 131072): B = 649213714 (mod 4831838208), clock 29, endpoint 52054454 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨649213714, 4831838208⟩, 29, [], 29⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649213714 4831838208 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 17708 (mod 131072): B = 652789522 (mod 4831838208), clock 29, endpoint 52341167 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨652789522, 4831838208⟩, 29, [], 29⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652789522 4831838208 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 18054 (mod 131072): B = 665544466 (mod 4831838208), clock 29, endpoint 5929319 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨665544466, 4831838208⟩, 29, [], 29⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 665544466 4831838208 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 18398 (mod 131072): B = 678225682 (mod 4831838208), clock 29, endpoint 6042296 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨678225682, 4831838208⟩, 29, [], 29⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 678225682 4831838208 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 18440 (mod 131072): B = 679773970 (mod 4831838208), clock 29, endpoint 163514396 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨679773970, 4831838208⟩, 29, [], 29⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679773970 4831838208 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 18442 (mod 131072): B = 679847698 (mod 4831838208), clock 29, endpoint 18170237 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨679847698, 4831838208⟩, 29, [], 29⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 679847698 4831838208 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 18506 (mod 131072): B = 682206994 (mod 4831838208), clock 29, endpoint 6077765 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨682206994, 4831838208⟩, 29, [], 29⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682206994 4831838208 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 18609 (mod 131072): B = 686003986 (mod 4831838208), clock 29, endpoint 1485116795 + 10460353203 z. -/
def route136 : Chain :=
  ⟨⟨686003986, 4831838208⟩, 29, [], 29⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 686003986 4831838208 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 18647 (mod 131072): B = 687404818 (mod 4831838208), clock 29, endpoint 165349937 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨687404818, 4831838208⟩, 29, [], 29⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687404818 4831838208 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 18679 (mod 131072): B = 688584466 (mod 4831838208), clock 29, endpoint 55211231 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨688584466, 4831838208⟩, 29, [], 29⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688584466 4831838208 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 18725 (mod 131072): B = 690280210 (mod 4831838208), clock 29, endpoint 18449066 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨690280210, 4831838208⟩, 29, [], 29⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690280210 4831838208 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 18732 (mod 131072): B = 690538258 (mod 4831838208), clock 29, endpoint 6151988 + 43046721 z. -/
def route140 : Chain :=
  ⟨⟨690538258, 4831838208⟩, 29, [], 29⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690538258 4831838208 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 18855 (mod 131072): B = 695072530 (mod 4831838208), clock 29, endpoint 55731449 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨695072530, 4831838208⟩, 29, [], 29⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695072530 4831838208 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 18902 (mod 131072): B = 696805138 (mod 4831838208), clock 29, endpoint 18623459 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨696805138, 4831838208⟩, 29, [], 29⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 696805138 4831838208 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 19006 (mod 131072): B = 700638994 (mod 4831838208), clock 29, endpoint 168533318 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨700638994, 4831838208⟩, 29, [], 29⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700638994 4831838208 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 19137 (mod 131072): B = 705468178 (mod 4831838208), clock 29, endpoint 169694939 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨705468178, 4831838208⟩, 29, [], 29⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 705468178 4831838208 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 19215 (mod 131072): B = 708343570 (mod 4831838208), clock 29, endpoint 18931844 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨708343570, 4831838208⟩, 29, [], 29⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 708343570 4831838208 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 19233 (mod 131072): B = 709007122 (mod 4831838208), clock 29, endpoint 56848736 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨709007122, 4831838208⟩, 29, [], 29⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709007122 4831838208 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 19441 (mod 131072): B = 716674834 (mod 4831838208), clock 29, endpoint 19154513 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨716674834, 4831838208⟩, 29, [], 29⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716674834 4831838208 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 19677 (mod 131072): B = 725374738 (mod 4831838208), clock 29, endpoint 174483308 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨725374738, 4831838208⟩, 29, [], 29⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 725374738 4831838208 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 19873 (mod 131072): B = 732600082 (mod 4831838208), clock 29, endpoint 58740437 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨732600082, 4831838208⟩, 29, [], 29⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 732600082 4831838208 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 20137 (mod 131072): B = 742332178 (mod 4831838208), clock 29, endpoint 59520764 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨742332178, 4831838208⟩, 29, [], 29⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742332178 4831838208 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 20149 (mod 131072): B = 742774546 (mod 4831838208), clock 29, endpoint 59556233 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨742774546, 4831838208⟩, 29, [], 29⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 742774546 4831838208 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 20325 (mod 131072): B = 749262610 (mod 4831838208), clock 29, endpoint 60076451 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨749262610, 4831838208⟩, 29, [], 29⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 749262610 4831838208 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 20423 (mod 131072): B = 752875282 (mod 4831838208), clock 29, endpoint 20122040 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨752875282, 4831838208⟩, 29, [], 29⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 752875282 4831838208 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 20706 (mod 131072): B = 763307794 (mod 4831838208), clock 29, endpoint 20400869 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨763307794, 4831838208⟩, 29, [], 29⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 763307794 4831838208 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 20968 (mod 131072): B = 772966162 (mod 4831838208), clock 29, endpoint 20659007 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨772966162, 4831838208⟩, 29, [], 29⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772966162 4831838208 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 21186 (mod 131072): B = 781002514 (mod 4831838208), clock 29, endpoint 62621381 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨781002514, 4831838208⟩, 29, [], 29⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781002514 4831838208 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 21194 (mod 131072): B = 781297426 (mod 4831838208), clock 29, endpoint 20881676 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨781297426, 4831838208⟩, 29, [], 29⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781297426 4831838208 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 21343 (mod 131072): B = 786790162 (mod 4831838208), clock 29, endpoint 63085439 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨786790162, 4831838208⟩, 29, [], 29⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 786790162 4831838208 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 21384 (mod 131072): B = 788301586 (mod 4831838208), clock 29, endpoint 21068876 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨788301586, 4831838208⟩, 29, [], 29⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788301586 4831838208 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 21388 (mod 131072): B = 788449042 (mod 4831838208), clock 29, endpoint 21072818 + 129140163 z. -/
def route160 : Chain :=
  ⟨⟨788449042, 4831838208⟩, 29, [], 29⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788449042 4831838208 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 21400 (mod 131072): B = 788891410 (mod 4831838208), clock 29, endpoint 63253919 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨788891410, 4831838208⟩, 29, [], 29⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788891410 4831838208 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 21412 (mod 131072): B = 789333778 (mod 4831838208), clock 29, endpoint 63289388 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨789333778, 4831838208⟩, 29, [], 29⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789333778 4831838208 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 21446 (mod 131072): B = 790587154 (mod 4831838208), clock 29, endpoint 7043321 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨790587154, 4831838208⟩, 29, [], 29⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790587154 4831838208 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 21550 (mod 131072): B = 794421010 (mod 4831838208), clock 29, endpoint 573275576 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨794421010, 4831838208⟩, 29, [], 29⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794421010 4831838208 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 21560 (mod 131072): B = 794789650 (mod 4831838208), clock 29, endpoint 191180531 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨794789650, 4831838208⟩, 29, [], 29⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 794789650 4831838208 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 21664 (mod 131072): B = 798623506 (mod 4831838208), clock 29, endpoint 64034246 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨798623506, 4831838208⟩, 29, [], 29⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798623506 4831838208 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 21665 (mod 131072): B = 798660370 (mod 4831838208), clock 29, endpoint 21345734 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨798660370, 4831838208⟩, 29, [], 29⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798660370 4831838208 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 21719 (mod 131072): B = 800651026 (mod 4831838208), clock 29, endpoint 577771319 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨800651026, 4831838208⟩, 29, [], 29⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800651026 4831838208 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 21834 (mod 131072): B = 804890386 (mod 4831838208), clock 29, endpoint 193610189 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨804890386, 4831838208⟩, 29, [], 29⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 804890386 4831838208 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 21974 (mod 131072): B = 810051346 (mod 4831838208), clock 29, endpoint 2405576 + 14348907 z. -/
def route170 : Chain :=
  ⟨⟨810051346, 4831838208⟩, 29, [], 29⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810051346 4831838208 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 22002 (mod 131072): B = 811083538 (mod 4831838208), clock 29, endpoint 585299702 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨811083538, 4831838208⟩, 29, [], 29⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811083538 4831838208 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 22212 (mod 131072): B = 818824978 (mod 4831838208), clock 29, endpoint 21884672 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨818824978, 4831838208⟩, 29, [], 29⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818824978 4831838208 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 22253 (mod 131072): B = 820336402 (mod 4831838208), clock 29, endpoint 197325605 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨820336402, 4831838208⟩, 29, [], 29⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 820336402 4831838208 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 22295 (mod 131072): B = 821884690 (mod 4831838208), clock 29, endpoint 197698034 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨821884690, 4831838208⟩, 29, [], 29⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821884690 4831838208 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 22344 (mod 131072): B = 823691026 (mod 4831838208), clock 29, endpoint 66044180 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨823691026, 4831838208⟩, 29, [], 29⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823691026 4831838208 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 22606 (mod 131072): B = 833349394 (mod 4831838208), clock 29, endpoint 66818594 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨833349394, 4831838208⟩, 29, [], 29⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 833349394 4831838208 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 22644 (mod 131072): B = 834750226 (mod 4831838208), clock 29, endpoint 66930914 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨834750226, 4831838208⟩, 29, [], 29⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834750226 4831838208 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 22706 (mod 131072): B = 837035794 (mod 4831838208), clock 29, endpoint 67114172 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨837035794, 4831838208⟩, 29, [], 29⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837035794 4831838208 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 23137 (mod 131072): B = 852924178 (mod 4831838208), clock 29, endpoint 22796039 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨852924178, 4831838208⟩, 29, [], 29⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 852924178 4831838208 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 23192 (mod 131072): B = 854951698 (mod 4831838208), clock 29, endpoint 22850228 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨854951698, 4831838208⟩, 29, [], 29⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854951698 4831838208 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 23368 (mod 131072): B = 861439762 (mod 4831838208), clock 29, endpoint 7674545 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨861439762, 4831838208⟩, 29, [], 29⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861439762 4831838208 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 23422 (mod 131072): B = 863430418 (mod 4831838208), clock 29, endpoint 23076839 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨863430418, 4831838208⟩, 29, [], 29⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 863430418 4831838208 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 23605 (mod 131072): B = 870176530 (mod 4831838208), clock 29, endpoint 69771422 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨870176530, 4831838208⟩, 29, [], 29⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870176530 4831838208 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 23623 (mod 131072): B = 870840082 (mod 4831838208), clock 29, endpoint 209473877 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨870840082, 4831838208⟩, 29, [], 29⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870840082 4831838208 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 23761 (mod 131072): B = 875927314 (mod 4831838208), clock 29, endpoint 210697571 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨875927314, 4831838208⟩, 29, [], 29⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875927314 4831838208 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 23925 (mod 131072): B = 881973010 (mod 4831838208), clock 29, endpoint 212151818 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨881973010, 4831838208⟩, 29, [], 29⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 881973010 4831838208 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 24151 (mod 131072): B = 890304274 (mod 4831838208), clock 29, endpoint 214155839 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨890304274, 4831838208⟩, 29, [], 29⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890304274 4831838208 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 24164 (mod 131072): B = 890783506 (mod 4831838208), clock 29, endpoint 71423705 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨890783506, 4831838208⟩, 29, [], 29⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890783506 4831838208 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 24191 (mod 131072): B = 891778834 (mod 4831838208), clock 29, endpoint 23834504 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨891778834, 4831838208⟩, 29, [], 29⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 891778834 4831838208 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 24248 (mod 131072): B = 893880082 (mod 4831838208), clock 29, endpoint 23890664 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨893880082, 4831838208⟩, 29, [], 29⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893880082 4831838208 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 24443 (mod 131072): B = 901068562 (mod 4831838208), clock 29, endpoint 8027597 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨901068562, 4831838208⟩, 29, [], 29⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901068562 4831838208 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 24452 (mod 131072): B = 901400338 (mod 4831838208), clock 29, endpoint 650474732 + 3486784401 z. -/
def route192 : Chain :=
  ⟨⟨901400338, 4831838208⟩, 29, [], 29⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 901400338 4831838208 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 24492 (mod 131072): B = 902874898 (mod 4831838208), clock 29, endpoint 72393203 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨902874898, 4831838208⟩, 29, [], 29⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902874898 4831838208 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 24509 (mod 131072): B = 903501586 (mod 4831838208), clock 29, endpoint 72443450 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨903501586, 4831838208⟩, 29, [], 29⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 903501586 4831838208 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 24614 (mod 131072): B = 907372306 (mod 4831838208), clock 29, endpoint 8083757 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨907372306, 4831838208⟩, 29, [], 29⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907372306 4831838208 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 24945 (mod 131072): B = 919574290 (mod 4831838208), clock 29, endpoint 24577391 + 129140163 z. -/
def route196 : Chain :=
  ⟨⟨919574290, 4831838208⟩, 29, [], 29⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 919574290 4831838208 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 25144 (mod 131072): B = 926910226 (mod 4831838208), clock 29, endpoint 74320373 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨926910226, 4831838208⟩, 29, [], 29⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 926910226 4831838208 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 25277 (mod 131072): B = 931813138 (mod 4831838208), clock 29, endpoint 224140475 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨931813138, 4831838208⟩, 29, [], 29⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 931813138 4831838208 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 25301 (mod 131072): B = 932697874 (mod 4831838208), clock 29, endpoint 74784431 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨932697874, 4831838208⟩, 29, [], 29⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 932697874 4831838208 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 25351 (mod 131072): B = 934541074 (mod 4831838208), clock 29, endpoint 74932220 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨934541074, 4831838208⟩, 29, [], 29⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 934541074 4831838208 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 25426 (mod 131072): B = 937305874 (mod 4831838208), clock 29, endpoint 225461711 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨937305874, 4831838208⟩, 29, [], 29⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 937305874 4831838208 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 25456 (mod 131072): B = 938411794 (mod 4831838208), clock 29, endpoint 25080860 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨938411794, 4831838208⟩, 29, [], 29⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 938411794 4831838208 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 25492 (mod 131072): B = 939738898 (mod 4831838208), clock 29, endpoint 25116329 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨939738898, 4831838208⟩, 29, [], 29⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939738898 4831838208 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 25630 (mod 131072): B = 944826130 (mod 4831838208), clock 29, endpoint 8417432 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨944826130, 4831838208⟩, 29, [], 29⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944826130 4831838208 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 25744 (mod 131072): B = 949028626 (mod 4831838208), clock 29, endpoint 8454872 + 43046721 z. -/
def route205 : Chain :=
  ⟨⟨949028626, 4831838208⟩, 29, [], 29⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 949028626 4831838208 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 25879 (mod 131072): B = 954005266 (mod 4831838208), clock 29, endpoint 76492874 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨954005266, 4831838208⟩, 29, [], 29⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 954005266 4831838208 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 25906 (mod 131072): B = 955000594 (mod 4831838208), clock 29, endpoint 25524227 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨955000594, 4831838208⟩, 29, [], 29⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 955000594 4831838208 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 26082 (mod 131072): B = 961488658 (mod 4831838208), clock 29, endpoint 8565878 + 43046721 z. -/
def route208 : Chain :=
  ⟨⟨961488658, 4831838208⟩, 29, [], 29⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961488658 4831838208 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 26119 (mod 131072): B = 962852626 (mod 4831838208), clock 29, endpoint 231606785 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨962852626, 4831838208⟩, 29, [], 29⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 962852626 4831838208 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 26450 (mod 131072): B = 975054610 (mod 4831838208), clock 29, endpoint 703625636 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨975054610, 4831838208⟩, 29, [], 29⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 975054610 4831838208 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 26695 (mod 131072): B = 984086290 (mod 4831838208), clock 29, endpoint 710143139 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨984086290, 4831838208⟩, 29, [], 29⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 984086290 4831838208 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 27131 (mod 131072): B = 1000158994 (mod 4831838208), clock 29, endpoint 26731172 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨1000158994, 4831838208⟩, 29, [], 29⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000158994 4831838208 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 27141 (mod 131072): B = 1000527634 (mod 4831838208), clock 29, endpoint 240669218 + 1162261467 z. -/
def route213 : Chain :=
  ⟨⟨1000527634, 4831838208⟩, 29, [], 29⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000527634 4831838208 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 27146 (mod 131072): B = 1000711954 (mod 4831838208), clock 29, endpoint 80237852 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨1000711954, 4831838208⟩, 29, [], 29⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000711954 4831838208 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 27204 (mod 131072): B = 1002850066 (mod 4831838208), clock 29, endpoint 723683585 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨1002850066, 4831838208⟩, 29, [], 29⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1002850066 4831838208 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 27302 (mod 131072): B = 1006462738 (mod 4831838208), clock 29, endpoint 26899652 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨1006462738, 4831838208⟩, 29, [], 29⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006462738 4831838208 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 27449 (mod 131072): B = 1011881746 (mod 4831838208), clock 29, endpoint 730201088 + 3486784401 z. -/
def route217 : Chain :=
  ⟨⟨1011881746, 4831838208⟩, 29, [], 29⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1011881746 4831838208 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 27543 (mod 131072): B = 1015346962 (mod 4831838208), clock 29, endpoint 2198105039 + 10460353203 z. -/
def route218 : Chain :=
  ⟨⟨1015346962, 4831838208⟩, 29, [], 29⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015346962 4831838208 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 27601 (mod 131072): B = 1017485074 (mod 4831838208), clock 29, endpoint 81582734 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨1017485074, 4831838208⟩, 29, [], 29⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1017485074 4831838208 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 27697 (mod 131072): B = 1021024018 (mod 4831838208), clock 29, endpoint 27288830 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨1021024018, 4831838208⟩, 29, [], 29⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021024018 4831838208 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 27713 (mod 131072): B = 1021613842 (mod 4831838208), clock 29, endpoint 737224031 + 3486784401 z. -/
def route221 : Chain :=
  ⟨⟨1021613842, 4831838208⟩, 29, [], 29⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1021613842 4831838208 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 27864 (mod 131072): B = 1027180306 (mod 4831838208), clock 29, endpoint 247080314 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨1027180306, 4831838208⟩, 29, [], 29⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1027180306 4831838208 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 27896 (mod 131072): B = 1028359954 (mod 4831838208), clock 29, endpoint 82454690 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨1028359954, 4831838208⟩, 29, [], 29⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028359954 4831838208 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 28006 (mod 131072): B = 1032414994 (mod 4831838208), clock 29, endpoint 9197759 + 43046721 z. -/
def route224 : Chain :=
  ⟨⟨1032414994, 4831838208⟩, 29, [], 29⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1032414994 4831838208 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 28072 (mod 131072): B = 1034848018 (mod 4831838208), clock 29, endpoint 82974908 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨1034848018, 4831838208⟩, 29, [], 29⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034848018 4831838208 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 28373 (mod 131072): B = 1045944082 (mod 4831838208), clock 29, endpoint 251593796 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨1045944082, 4831838208⟩, 29, [], 29⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1045944082 4831838208 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 28396 (mod 131072): B = 1046791954 (mod 4831838208), clock 29, endpoint 27977528 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨1046791954, 4831838208⟩, 29, [], 29⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1046791954 4831838208 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 28417 (mod 131072): B = 1047566098 (mod 4831838208), clock 29, endpoint 83994653 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨1047566098, 4831838208⟩, 29, [], 29⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047566098 4831838208 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 28432 (mod 131072): B = 1048119058 (mod 4831838208), clock 29, endpoint 28012997 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨1048119058, 4831838208⟩, 29, [], 29⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048119058 4831838208 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 28449 (mod 131072): B = 1048745746 (mod 4831838208), clock 29, endpoint 252267716 + 1162261467 z. -/
def route230 : Chain :=
  ⟨⟨1048745746, 4831838208⟩, 29, [], 29⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1048745746 4831838208 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 28658 (mod 131072): B = 1056450322 (mod 4831838208), clock 29, endpoint 28235666 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨1056450322, 4831838208⟩, 29, [], 29⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056450322 4831838208 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 29069 (mod 131072): B = 1071601426 (mod 4831838208), clock 29, endpoint 257765471 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨1071601426, 4831838208⟩, 29, [], 29⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071601426 4831838208 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 29072 (mod 131072): B = 1071712018 (mod 4831838208), clock 29, endpoint 257792078 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨1071712018, 4831838208⟩, 29, [], 29⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071712018 4831838208 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 29140 (mod 131072): B = 1074218770 (mod 4831838208), clock 29, endpoint 86131685 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨1074218770, 4831838208⟩, 29, [], 29⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074218770 4831838208 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 29142 (mod 131072): B = 1074292498 (mod 4831838208), clock 29, endpoint 9570845 + 43046721 z. -/
def route235 : Chain :=
  ⟨⟨1074292498, 4831838208⟩, 29, [], 29⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074292498 4831838208 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 29356 (mod 131072): B = 1082181394 (mod 4831838208), clock 29, endpoint 86770136 + 387420489 z. -/
def route236 : Chain :=
  ⟨⟨1082181394, 4831838208⟩, 29, [], 29⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082181394 4831838208 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 29450 (mod 131072): B = 1085646610 (mod 4831838208), clock 29, endpoint 29015993 + 129140163 z. -/
def route237 : Chain :=
  ⟨⟨1085646610, 4831838208⟩, 29, [], 29⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085646610 4831838208 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 29573 (mod 131072): B = 1090180882 (mod 4831838208), clock 29, endpoint 87411539 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨1090180882, 4831838208⟩, 29, [], 29⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090180882 4831838208 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 29629 (mod 131072): B = 1092245266 (mod 4831838208), clock 29, endpoint 262731188 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨1092245266, 4831838208⟩, 29, [], 29⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1092245266 4831838208 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 29982 (mod 131072): B = 1105258258 (mod 4831838208), clock 29, endpoint 29540153 + 129140163 z. -/
def route240 : Chain :=
  ⟨⟨1105258258, 4831838208⟩, 29, [], 29⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1105258258 4831838208 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 30063 (mod 131072): B = 1108244242 (mod 4831838208), clock 29, endpoint 88859873 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨1108244242, 4831838208⟩, 29, [], 29⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108244242 4831838208 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 30380 (mod 131072): B = 1119930130 (mod 4831838208), clock 29, endpoint 9977429 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨1119930130, 4831838208⟩, 29, [], 29⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1119930130 4831838208 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 30411 (mod 131072): B = 1121072914 (mod 4831838208), clock 29, endpoint 29962829 + 129140163 z. -/
def route243 : Chain :=
  ⟨⟨1121072914, 4831838208⟩, 29, [], 29⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121072914 4831838208 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 30468 (mod 131072): B = 1123174162 (mod 4831838208), clock 29, endpoint 810512687 + 3486784401 z. -/
def route244 : Chain :=
  ⟨⟨1123174162, 4831838208⟩, 29, [], 29⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123174162 4831838208 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 30591 (mod 131072): B = 1127708434 (mod 4831838208), clock 29, endpoint 90420527 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨1127708434, 4831838208⟩, 29, [], 29⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1127708434 4831838208 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 30936 (mod 131072): B = 1140426514 (mod 4831838208), clock 29, endpoint 822962450 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨1140426514, 4831838208⟩, 29, [], 29⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1140426514 4831838208 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 31345 (mod 131072): B = 1155503890 (mod 4831838208), clock 29, endpoint 92649188 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨1155503890, 4831838208⟩, 29, [], 29⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155503890 4831838208 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 31364 (mod 131072): B = 1156204306 (mod 4831838208), clock 29, endpoint 92705348 + 387420489 z. -/
def route248 : Chain :=
  ⟨⟨1156204306, 4831838208⟩, 29, [], 29⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1156204306 4831838208 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 31557 (mod 131072): B = 1163319058 (mod 4831838208), clock 29, endpoint 279827441 + 1162261467 z. -/
def route249 : Chain :=
  ⟨⟨1163319058, 4831838208⟩, 29, [], 29⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1163319058 4831838208 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 31615 (mod 131072): B = 1165457170 (mod 4831838208), clock 29, endpoint 280341749 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨1165457170, 4831838208⟩, 29, [], 29⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165457170 4831838208 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 31617 (mod 131072): B = 1165530898 (mod 4831838208), clock 29, endpoint 31151054 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨1165530898, 4831838208⟩, 29, [], 29⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1165530898 4831838208 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 31895 (mod 131072): B = 1175779090 (mod 4831838208), clock 29, endpoint 282824606 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨1175779090, 4831838208⟩, 29, [], 29⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1175779090 4831838208 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 31938 (mod 131072): B = 1177364242 (mod 4831838208), clock 29, endpoint 31467323 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨1177364242, 4831838208⟩, 29, [], 29⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1177364242 4831838208 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 31964 (mod 131072): B = 1178322706 (mod 4831838208), clock 29, endpoint 10497647 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨1178322706, 4831838208⟩, 29, [], 29⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1178322706 4831838208 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 32157 (mod 131072): B = 1185437458 (mod 4831838208), clock 29, endpoint 855443555 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨1185437458, 4831838208⟩, 29, [], 29⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185437458 4831838208 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 32164 (mod 131072): B = 1185695506 (mod 4831838208), clock 29, endpoint 31689992 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨1185695506, 4831838208⟩, 29, [], 29⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185695506 4831838208 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 32354 (mod 131072): B = 1192699666 (mod 4831838208), clock 29, endpoint 31877192 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨1192699666, 4831838208⟩, 29, [], 29⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192699666 4831838208 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 32408 (mod 131072): B = 1194690322 (mod 4831838208), clock 29, endpoint 95791187 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨1194690322, 4831838208⟩, 29, [], 29⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194690322 4831838208 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 32539 (mod 131072): B = 1199519506 (mod 4831838208), clock 29, endpoint 96178394 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨1199519506, 4831838208⟩, 29, [], 29⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199519506 4831838208 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 32551 (mod 131072): B = 1199961874 (mod 4831838208), clock 29, endpoint 96213863 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨1199961874, 4831838208⟩, 29, [], 29⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1199961874 4831838208 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 32557 (mod 131072): B = 1200183058 (mod 4831838208), clock 29, endpoint 288694793 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨1200183058, 4831838208⟩, 29, [], 29⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200183058 4831838208 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 32570 (mod 131072): B = 1200662290 (mod 4831838208), clock 29, endpoint 96270023 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨1200662290, 4831838208⟩, 29, [], 29⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1200662290 4831838208 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 32580 (mod 131072): B = 1201030930 (mod 4831838208), clock 29, endpoint 288898742 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨1201030930, 4831838208⟩, 29, [], 29⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1201030930 4831838208 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 32862 (mod 131072): B = 1211426578 (mod 4831838208), clock 29, endpoint 97133114 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨1211426578, 4831838208⟩, 29, [], 29⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211426578 4831838208 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 32916 (mod 131072): B = 1213417234 (mod 4831838208), clock 29, endpoint 291878174 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨1213417234, 4831838208⟩, 29, [], 29⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1213417234 4831838208 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 32917 (mod 131072): B = 1213454098 (mod 4831838208), clock 29, endpoint 97295681 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨1213454098, 4831838208⟩, 29, [], 29⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1213454098 4831838208 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 32956 (mod 131072): B = 1214891794 (mod 4831838208), clock 29, endpoint 32470319 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨1214891794, 4831838208⟩, 29, [], 29⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214891794 4831838208 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 33368 (mod 131072): B = 1230079762 (mod 4831838208), clock 29, endpoint 295886216 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨1230079762, 4831838208⟩, 29, [], 29⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230079762 4831838208 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 33372 (mod 131072): B = 1230227218 (mod 4831838208), clock 29, endpoint 32880188 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨1230227218, 4831838208⟩, 29, [], 29⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1230227218 4831838208 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 33802 (mod 131072): B = 1246078738 (mod 4831838208), clock 29, endpoint 99911549 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨1246078738, 4831838208⟩, 29, [], 29⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246078738 4831838208 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 33852 (mod 131072): B = 1247921938 (mod 4831838208), clock 29, endpoint 100059338 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨1247921938, 4831838208⟩, 29, [], 29⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247921938 4831838208 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 33886 (mod 131072): B = 1249175314 (mod 4831838208), clock 29, endpoint 11128871 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨1249175314, 4831838208⟩, 29, [], 29⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249175314 4831838208 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 33902 (mod 131072): B = 1249765138 (mod 4831838208), clock 29, endpoint 100207127 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨1249765138, 4831838208⟩, 29, [], 29⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1249765138 4831838208 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 34143 (mod 131072): B = 1258649362 (mod 4831838208), clock 29, endpoint 33639824 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨1258649362, 4831838208⟩, 29, [], 29⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1258649362 4831838208 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 34162 (mod 131072): B = 1259349778 (mod 4831838208), clock 29, endpoint 33658544 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨1259349778, 4831838208⟩, 29, [], 29⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1259349778 4831838208 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 34369 (mod 131072): B = 1266980626 (mod 4831838208), clock 29, endpoint 33862493 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨1266980626, 4831838208⟩, 29, [], 29⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1266980626 4831838208 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 34560 (mod 131072): B = 1274021650 (mod 4831838208), clock 29, endpoint 102152036 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨1274021650, 4831838208⟩, 29, [], 29⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1274021650 4831838208 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 34693 (mod 131072): B = 1278924562 (mod 4831838208), clock 29, endpoint 307635455 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨1278924562, 4831838208⟩, 29, [], 29⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1278924562 4831838208 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 34801 (mod 131072): B = 1282905874 (mod 4831838208), clock 29, endpoint 102864377 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨1282905874, 4831838208⟩, 29, [], 29⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282905874 4831838208 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 34878 (mod 131072): B = 1285744402 (mod 4831838208), clock 29, endpoint 34363991 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨1285744402, 4831838208⟩, 29, [], 29⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1285744402 4831838208 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 35045 (mod 131072): B = 1291900690 (mod 4831838208), clock 29, endpoint 310756763 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨1291900690, 4831838208⟩, 29, [], 29⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1291900690 4831838208 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 35058 (mod 131072): B = 1292379922 (mod 4831838208), clock 29, endpoint 103624013 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨1292379922, 4831838208⟩, 29, [], 29⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292379922 4831838208 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 35065 (mod 131072): B = 1292637970 (mod 4831838208), clock 29, endpoint 103644704 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨1292637970, 4831838208⟩, 29, [], 29⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292637970 4831838208 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 35121 (mod 131072): B = 1294702354 (mod 4831838208), clock 29, endpoint 311430683 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨1294702354, 4831838208⟩, 29, [], 29⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294702354 4831838208 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 35122 (mod 131072): B = 1294739218 (mod 4831838208), clock 29, endpoint 103813184 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨1294739218, 4831838208⟩, 29, [], 29⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1294739218 4831838208 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 35221 (mod 131072): B = 1298388754 (mod 4831838208), clock 29, endpoint 312317417 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨1298388754, 4831838208⟩, 29, [], 29⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298388754 4831838208 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 35253 (mod 131072): B = 1299568402 (mod 4831838208), clock 29, endpoint 104200391 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨1299568402, 4831838208⟩, 29, [], 29⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1299568402 4831838208 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 35310 (mod 131072): B = 1301669650 (mod 4831838208), clock 29, endpoint 104368871 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨1301669650, 4831838208⟩, 29, [], 29⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1301669650 4831838208 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 35444 (mod 131072): B = 1306609426 (mod 4831838208), clock 29, endpoint 34921649 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨1306609426, 4831838208⟩, 29, [], 29⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1306609426 4831838208 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 35584 (mod 131072): B = 1311770386 (mod 4831838208), clock 29, endpoint 11686529 + 43046721 z. -/
def route290 : Chain :=
  ⟨⟨1311770386, 4831838208⟩, 29, [], 29⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1311770386 4831838208 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 35642 (mod 131072): B = 1313908498 (mod 4831838208), clock 29, endpoint 316050572 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨1313908498, 4831838208⟩, 29, [], 29⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1313908498 4831838208 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 35839 (mod 131072): B = 1321170706 (mod 4831838208), clock 29, endpoint 35310827 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨1321170706, 4831838208⟩, 29, [], 29⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321170706 4831838208 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 36201 (mod 131072): B = 1334515474 (mod 4831838208), clock 29, endpoint 321007421 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨1334515474, 4831838208⟩, 29, [], 29⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334515474 4831838208 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 36366 (mod 131072): B = 1340598034 (mod 4831838208), clock 29, endpoint 107490179 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨1340598034, 4831838208⟩, 29, [], 29⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1340598034 4831838208 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 36445 (mod 131072): B = 1343510290 (mod 4831838208), clock 29, endpoint 323171054 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨1343510290, 4831838208⟩, 29, [], 29⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343510290 4831838208 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 36497 (mod 131072): B = 1345427218 (mod 4831838208), clock 29, endpoint 107877386 + 387420489 z. -/
def route296 : Chain :=
  ⟨⟨1345427218, 4831838208⟩, 29, [], 29⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345427218 4831838208 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 36649 (mod 131072): B = 1351030546 (mod 4831838208), clock 29, endpoint 108326666 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨1351030546, 4831838208⟩, 29, [], 29⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1351030546 4831838208 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 36914 (mod 131072): B = 1360799506 (mod 4831838208), clock 29, endpoint 36369983 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨1360799506, 4831838208⟩, 29, [], 29⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360799506 4831838208 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 36930 (mod 131072): B = 1361389330 (mod 4831838208), clock 29, endpoint 982415162 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨1361389330, 4831838208⟩, 29, [], 29⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1361389330 4831838208 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 37053 (mod 131072): B = 1365923602 (mod 4831838208), clock 29, endpoint 985687211 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨1365923602, 4831838208⟩, 29, [], 29⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365923602 4831838208 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 37102 (mod 131072): B = 1367729938 (mod 4831838208), clock 29, endpoint 36555212 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨1367729938, 4831838208⟩, 29, [], 29⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1367729938 4831838208 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 37515 (mod 131072): B = 1382954770 (mod 4831838208), clock 29, endpoint 110886374 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨1382954770, 4831838208⟩, 29, [], 29⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1382954770 4831838208 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 37572 (mod 131072): B = 1385056018 (mod 4831838208), clock 29, endpoint 111054854 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨1385056018, 4831838208⟩, 29, [], 29⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385056018 4831838208 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 37634 (mod 131072): B = 1387341586 (mod 4831838208), clock 29, endpoint 111238112 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨1387341586, 4831838208⟩, 29, [], 29⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1387341586 4831838208 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 38024 (mod 131072): B = 1401718546 (mod 4831838208), clock 29, endpoint 112390868 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨1401718546, 4831838208⟩, 29, [], 29⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401718546 4831838208 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 38124 (mod 131072): B = 1405404946 (mod 4831838208), clock 29, endpoint 37562150 + 129140163 z. -/
def route306 : Chain :=
  ⟨⟨1405404946, 4831838208⟩, 29, [], 29⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405404946 4831838208 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 38176 (mod 131072): B = 1407321874 (mod 4831838208), clock 29, endpoint 112840148 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨1407321874, 4831838208⟩, 29, [], 29⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1407321874 4831838208 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 38422 (mod 131072): B = 1416390418 (mod 4831838208), clock 29, endpoint 37855757 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨1416390418, 4831838208⟩, 29, [], 29⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416390418 4831838208 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 38953 (mod 131072): B = 1435965202 (mod 4831838208), clock 29, endpoint 345410372 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨1435965202, 4831838208⟩, 29, [], 29⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435965202 4831838208 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 38985 (mod 131072): B = 1437144850 (mod 4831838208), clock 29, endpoint 115231376 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨1437144850, 4831838208⟩, 29, [], 29⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1437144850 4831838208 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 39021 (mod 131072): B = 1438471954 (mod 4831838208), clock 29, endpoint 346013351 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨1438471954, 4831838208⟩, 29, [], 29⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438471954 4831838208 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 39079 (mod 131072): B = 1440610066 (mod 4831838208), clock 29, endpoint 346527659 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨1440610066, 4831838208⟩, 29, [], 29⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440610066 4831838208 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 39525 (mod 131072): B = 1457051410 (mod 4831838208), clock 29, endpoint 116827499 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨1457051410, 4831838208⟩, 29, [], 29⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457051410 4831838208 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 39569 (mod 131072): B = 1458673426 (mod 4831838208), clock 29, endpoint 350872661 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨1458673426, 4831838208⟩, 29, [], 29⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458673426 4831838208 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 39621 (mod 131072): B = 1460590354 (mod 4831838208), clock 29, endpoint 1054001285 + 3486784401 z. -/
def route315 : Chain :=
  ⟨⟨1460590354, 4831838208⟩, 29, [], 29⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1460590354 4831838208 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 39757 (mod 131072): B = 1465603858 (mod 4831838208), clock 29, endpoint 352539722 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨1465603858, 4831838208⟩, 29, [], 29⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465603858 4831838208 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 39880 (mod 131072): B = 1470138130 (mod 4831838208), clock 29, endpoint 13097423 + 43046721 z. -/
def route317 : Chain :=
  ⟨⟨1470138130, 4831838208⟩, 29, [], 29⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1470138130 4831838208 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 39984 (mod 131072): B = 1473971986 (mod 4831838208), clock 29, endpoint 1063657838 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨1473971986, 4831838208⟩, 29, [], 29⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473971986 4831838208 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 40015 (mod 131072): B = 1475114770 (mod 4831838208), clock 29, endpoint 118275833 + 387420489 z. -/
def route319 : Chain :=
  ⟨⟨1475114770, 4831838208⟩, 29, [], 29⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475114770 4831838208 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 40279 (mod 131072): B = 1484846866 (mod 4831838208), clock 29, endpoint 119056160 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨1484846866, 4831838208⟩, 29, [], 29⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1484846866 4831838208 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 40302 (mod 131072): B = 1485694738 (mod 4831838208), clock 29, endpoint 119124143 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨1485694738, 4831838208⟩, 29, [], 29⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485694738 4831838208 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 40380 (mod 131072): B = 1488570130 (mod 4831838208), clock 29, endpoint 358064084 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨1488570130, 4831838208⟩, 29, [], 29⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1488570130 4831838208 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 40530 (mod 131072): B = 1494099730 (mod 4831838208), clock 29, endpoint 359394185 + 1162261467 z. -/
def route323 : Chain :=
  ⟨⟨1494099730, 4831838208⟩, 29, [], 29⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494099730 4831838208 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 40610 (mod 131072): B = 1497048850 (mod 4831838208), clock 29, endpoint 40011509 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨1497048850, 4831838208⟩, 29, [], 29⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1497048850 4831838208 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 40769 (mod 131072): B = 1502910226 (mod 4831838208), clock 29, endpoint 120504494 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨1502910226, 4831838208⟩, 29, [], 29⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1502910226 4831838208 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 40778 (mod 131072): B = 1503242002 (mod 4831838208), clock 29, endpoint 120531098 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨1503242002, 4831838208⟩, 29, [], 29⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503242002 4831838208 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 40784 (mod 131072): B = 1503463186 (mod 4831838208), clock 29, endpoint 13394315 + 43046721 z. -/
def route327 : Chain :=
  ⟨⟨1503463186, 4831838208⟩, 29, [], 29⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1503463186 4831838208 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 40833 (mod 131072): B = 1505269522 (mod 4831838208), clock 29, endpoint 120693665 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨1505269522, 4831838208⟩, 29, [], 29⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505269522 4831838208 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 40834 (mod 131072): B = 1505306386 (mod 4831838208), clock 29, endpoint 40232207 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨1505306386, 4831838208⟩, 29, [], 29⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505306386 4831838208 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 41230 (mod 131072): B = 1519904530 (mod 4831838208), clock 29, endpoint 121867112 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨1519904530, 4831838208⟩, 29, [], 29⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1519904530 4831838208 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 41247 (mod 131072): B = 1520531218 (mod 4831838208), clock 29, endpoint 121917359 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨1520531218, 4831838208⟩, 29, [], 29⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520531218 4831838208 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 41259 (mod 131072): B = 1520973586 (mod 4831838208), clock 29, endpoint 121952828 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨1520973586, 4831838208⟩, 29, [], 29⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1520973586 4831838208 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 41288 (mod 131072): B = 1522042642 (mod 4831838208), clock 29, endpoint 40679516 + 129140163 z. -/
def route333 : Chain :=
  ⟨⟨1522042642, 4831838208⟩, 29, [], 29⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522042642 4831838208 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 41768 (mod 131072): B = 1539737362 (mod 4831838208), clock 29, endpoint 123457322 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨1539737362, 4831838208⟩, 29, [], 29⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1539737362 4831838208 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 41802 (mod 131072): B = 1540990738 (mod 4831838208), clock 29, endpoint 13728647 + 43046721 z. -/
def route335 : Chain :=
  ⟨⟨1540990738, 4831838208⟩, 29, [], 29⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1540990738 4831838208 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 42254 (mod 131072): B = 1557653266 (mod 4831838208), clock 29, endpoint 13877093 + 43046721 z. -/
def route336 : Chain :=
  ⟨⟨1557653266, 4831838208⟩, 29, [], 29⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557653266 4831838208 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 42420 (mod 131072): B = 1563772690 (mod 4831838208), clock 29, endpoint 41794832 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨1563772690, 4831838208⟩, 29, [], 29⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1563772690 4831838208 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 42872 (mod 131072): B = 1580435218 (mod 4831838208), clock 29, endpoint 42240170 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨1580435218, 4831838208⟩, 29, [], 29⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580435218 4831838208 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 42981 (mod 131072): B = 1584453394 (mod 4831838208), clock 29, endpoint 127042688 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨1584453394, 4831838208⟩, 29, [], 29⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1584453394 4831838208 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 43050 (mod 131072): B = 1586997010 (mod 4831838208), clock 29, endpoint 14138516 + 43046721 z. -/
def route340 : Chain :=
  ⟨⟨1586997010, 4831838208⟩, 29, [], 29⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1586997010 4831838208 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 43550 (mod 131072): B = 1605429010 (mod 4831838208), clock 29, endpoint 42908177 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨1605429010, 4831838208⟩, 29, [], 29⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605429010 4831838208 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 43586 (mod 131072): B = 1606756114 (mod 4831838208), clock 29, endpoint 42943646 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨1606756114, 4831838208⟩, 29, [], 29⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606756114 4831838208 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 43605 (mod 131072): B = 1607456530 (mod 4831838208), clock 29, endpoint 42962366 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨1607456530, 4831838208⟩, 29, [], 29⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607456530 4831838208 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 44011 (mod 131072): B = 1622423314 (mod 4831838208), clock 29, endpoint 130087145 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨1622423314, 4831838208⟩, 29, [], 29⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622423314 4831838208 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 44018 (mod 131072): B = 1622681362 (mod 4831838208), clock 29, endpoint 130107836 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨1622681362, 4831838208⟩, 29, [], 29⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622681362 4831838208 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 44113 (mod 131072): B = 1626183442 (mod 4831838208), clock 29, endpoint 130388636 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨1626183442, 4831838208⟩, 29, [], 29⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1626183442 4831838208 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 44152 (mod 131072): B = 1627621138 (mod 4831838208), clock 29, endpoint 43501304 + 129140163 z. -/
def route347 : Chain :=
  ⟨⟨1627621138, 4831838208⟩, 29, [], 29⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627621138 4831838208 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 44225 (mod 131072): B = 1630312210 (mod 4831838208), clock 29, endpoint 130719683 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨1630312210, 4831838208⟩, 29, [], 29⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1630312210 4831838208 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 44454 (mod 131072): B = 1638754066 (mod 4831838208), clock 29, endpoint 43798853 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨1638754066, 4831838208⟩, 29, [], 29⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1638754066 4831838208 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 44568 (mod 131072): B = 1642956562 (mod 4831838208), clock 29, endpoint 43911173 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨1642956562, 4831838208⟩, 29, [], 29⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1642956562 4831838208 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 44604 (mod 131072): B = 1644283666 (mod 4831838208), clock 29, endpoint 43946642 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨1644283666, 4831838208⟩, 29, [], 29⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1644283666 4831838208 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 44645 (mod 131072): B = 1645795090 (mod 4831838208), clock 29, endpoint 395883335 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨1645795090, 4831838208⟩, 29, [], 29⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1645795090 4831838208 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 44932 (mod 131072): B = 1656375058 (mod 4831838208), clock 29, endpoint 398428265 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨1656375058, 4831838208⟩, 29, [], 29⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1656375058 4831838208 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 45010 (mod 131072): B = 1659250450 (mod 4831838208), clock 29, endpoint 133039973 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨1659250450, 4831838208⟩, 29, [], 29⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1659250450 4831838208 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 45246 (mod 131072): B = 1667950354 (mod 4831838208), clock 29, endpoint 44579180 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨1667950354, 4831838208⟩, 29, [], 29⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667950354 4831838208 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 45270 (mod 131072): B = 1668835090 (mod 4831838208), clock 29, endpoint 4955870 + 14348907 z. -/
def route356 : Chain :=
  ⟨⟨1668835090, 4831838208⟩, 29, [], 29⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668835090 4831838208 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 45487 (mod 131072): B = 1676834578 (mod 4831838208), clock 29, endpoint 403349645 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨1676834578, 4831838208⟩, 29, [], 29⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1676834578 4831838208 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 45583 (mod 131072): B = 1680373522 (mod 4831838208), clock 29, endpoint 134733638 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨1680373522, 4831838208⟩, 29, [], 29⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1680373522 4831838208 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 45778 (mod 131072): B = 1687562002 (mod 4831838208), clock 29, endpoint 405930044 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨1687562002, 4831838208⟩, 29, [], 29⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687562002 4831838208 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 45814 (mod 131072): B = 1688889106 (mod 4831838208), clock 29, endpoint 45138809 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨1688889106, 4831838208⟩, 29, [], 29⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1688889106 4831838208 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 45921 (mod 131072): B = 1692833554 (mod 4831838208), clock 29, endpoint 1221594230 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨1692833554, 4831838208⟩, 29, [], 29⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1692833554 4831838208 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 46223 (mod 131072): B = 1703966482 (mod 4831838208), clock 29, endpoint 136625339 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨1703966482, 4831838208⟩, 29, [], 29⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1703966482 4831838208 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 46292 (mod 131072): B = 1706510098 (mod 4831838208), clock 29, endpoint 136829288 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨1706510098, 4831838208⟩, 29, [], 29⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706510098 4831838208 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 46318 (mod 131072): B = 1707468562 (mod 4831838208), clock 29, endpoint 136906139 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨1707468562, 4831838208⟩, 29, [], 29⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1707468562 4831838208 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 46417 (mod 131072): B = 1711118098 (mod 4831838208), clock 29, endpoint 411596282 + 1162261467 z. -/
def route365 : Chain :=
  ⟨⟨1711118098, 4831838208⟩, 29, [], 29⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1711118098 4831838208 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 46449 (mod 131072): B = 1712297746 (mod 4831838208), clock 29, endpoint 137293346 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨1712297746, 4831838208⟩, 29, [], 29⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1712297746 4831838208 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 46583 (mod 131072): B = 1717237522 (mod 4831838208), clock 29, endpoint 45896474 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨1717237522, 4831838208⟩, 29, [], 29⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717237522 4831838208 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 46884 (mod 131072): B = 1728333586 (mod 4831838208), clock 29, endpoint 138579113 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨1728333586, 4831838208⟩, 29, [], 29⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1728333586 4831838208 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 47033 (mod 131072): B = 1733826322 (mod 4831838208), clock 29, endpoint 417058571 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨1733826322, 4831838208⟩, 29, [], 29⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1733826322 4831838208 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 47092 (mod 131072): B = 1736001298 (mod 4831838208), clock 29, endpoint 46397972 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨1736001298, 4831838208⟩, 29, [], 29⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1736001298 4831838208 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 47337 (mod 131072): B = 1745032978 (mod 4831838208), clock 29, endpoint 46639361 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨1745032978, 4831838208⟩, 29, [], 29⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745032978 4831838208 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 47485 (mod 131072): B = 1750488850 (mod 4831838208), clock 29, endpoint 421066613 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨1750488850, 4831838208⟩, 29, [], 29⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1750488850 4831838208 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 47524 (mod 131072): B = 1751926546 (mod 4831838208), clock 29, endpoint 140470814 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨1751926546, 4831838208⟩, 29, [], 29⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751926546 4831838208 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 47562 (mod 131072): B = 1753327378 (mod 4831838208), clock 29, endpoint 140583134 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨1753327378, 4831838208⟩, 29, [], 29⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753327378 4831838208 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 47581 (mod 131072): B = 1754027794 (mod 4831838208), clock 29, endpoint 421917878 + 1162261467 z. -/
def route375 : Chain :=
  ⟨⟨1754027794, 4831838208⟩, 29, [], 29⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1754027794 4831838208 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 47796 (mod 131072): B = 1761953554 (mod 4831838208), clock 29, endpoint 15697199 + 43046721 z. -/
def route376 : Chain :=
  ⟨⟨1761953554, 4831838208⟩, 29, [], 29⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1761953554 4831838208 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 48015 (mod 131072): B = 1770026770 (mod 4831838208), clock 29, endpoint 47307368 + 129140163 z. -/
def route377 : Chain :=
  ⟨⟨1770026770, 4831838208⟩, 29, [], 29⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770026770 4831838208 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 48016 (mod 131072): B = 1770063634 (mod 4831838208), clock 29, endpoint 141925061 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨1770063634, 4831838208⟩, 29, [], 29⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770063634 4831838208 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 48022 (mod 131072): B = 1770284818 (mod 4831838208), clock 29, endpoint 15771422 + 43046721 z. -/
def route379 : Chain :=
  ⟨⟨1770284818, 4831838208⟩, 29, [], 29⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770284818 4831838208 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 48132 (mod 131072): B = 1774339858 (mod 4831838208), clock 29, endpoint 426803789 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨1774339858, 4831838208⟩, 29, [], 29⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774339858 4831838208 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 48296 (mod 131072): B = 1780385554 (mod 4831838208), clock 29, endpoint 428258036 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨1780385554, 4831838208⟩, 29, [], 29⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1780385554 4831838208 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 48300 (mod 131072): B = 1780533010 (mod 4831838208), clock 29, endpoint 47588168 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨1780533010, 4831838208⟩, 29, [], 29⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1780533010 4831838208 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 48864 (mod 131072): B = 1801324306 (mod 4831838208), clock 29, endpoint 48143855 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨1801324306, 4831838208⟩, 29, [], 29⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801324306 4831838208 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 49036 (mod 131072): B = 1807664914 (mod 4831838208), clock 29, endpoint 144939962 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨1807664914, 4831838208⟩, 29, [], 29⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807664914 4831838208 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 49040 (mod 131072): B = 1807812370 (mod 4831838208), clock 29, endpoint 16105754 + 43046721 z. -/
def route385 : Chain :=
  ⟨⟨1807812370, 4831838208⟩, 29, [], 29⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807812370 4831838208 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 49090 (mod 131072): B = 1809655570 (mod 4831838208), clock 29, endpoint 48366524 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨1809655570, 4831838208⟩, 29, [], 29⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809655570 4831838208 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 49094 (mod 131072): B = 1809803026 (mod 4831838208), clock 29, endpoint 48370466 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨1809803026, 4831838208⟩, 29, [], 29⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1809803026 4831838208 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 49316 (mod 131072): B = 1817986834 (mod 4831838208), clock 29, endpoint 48589193 + 129140163 z. -/
def route388 : Chain :=
  ⟨⟨1817986834, 4831838208⟩, 29, [], 29⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817986834 4831838208 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 49496 (mod 131072): B = 1824622354 (mod 4831838208), clock 29, endpoint 146299619 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨1824622354, 4831838208⟩, 29, [], 29⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1824622354 4831838208 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 49729 (mod 131072): B = 1833211666 (mod 4831838208), clock 29, endpoint 146988317 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨1833211666, 4831838208⟩, 29, [], 29⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833211666 4831838208 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 49973 (mod 131072): B = 1842206482 (mod 4831838208), clock 29, endpoint 443128583 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨1842206482, 4831838208⟩, 29, [], 29⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842206482 4831838208 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 49986 (mod 131072): B = 1842685714 (mod 4831838208), clock 29, endpoint 147747953 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨1842685714, 4831838208⟩, 29, [], 29⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842685714 4831838208 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 49993 (mod 131072): B = 1842943762 (mod 4831838208), clock 29, endpoint 147768644 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨1842943762, 4831838208⟩, 29, [], 29⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1842943762 4831838208 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 50050 (mod 131072): B = 1845045010 (mod 4831838208), clock 29, endpoint 147937124 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨1845045010, 4831838208⟩, 29, [], 29⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845045010 4831838208 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 50060 (mod 131072): B = 1845413650 (mod 4831838208), clock 29, endpoint 16440743 + 43046721 z. -/
def route395 : Chain :=
  ⟨⟨1845413650, 4831838208⟩, 29, [], 29⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845413650 4831838208 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 50105 (mod 131072): B = 1847072530 (mod 4831838208), clock 29, endpoint 1332897221 + 3486784401 z. -/
def route396 : Chain :=
  ⟨⟨1847072530, 4831838208⟩, 29, [], 29⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1847072530 4831838208 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 50170 (mod 131072): B = 1849468690 (mod 4831838208), clock 29, endpoint 16476869 + 43046721 z. -/
def route397 : Chain :=
  ⟨⟨1849468690, 4831838208⟩, 29, [], 29⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1849468690 4831838208 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 50238 (mod 131072): B = 1851975442 (mod 4831838208), clock 29, endpoint 148492811 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨1851975442, 4831838208⟩, 29, [], 29⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1851975442 4831838208 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 50398 (mod 131072): B = 1857873682 (mod 4831838208), clock 29, endpoint 16551749 + 43046721 z. -/
def route399 : Chain :=
  ⟨⟨1857873682, 4831838208⟩, 29, [], 29⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1857873682 4831838208 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 50502 (mod 131072): B = 1861707538 (mod 4831838208), clock 29, endpoint 1343458244 + 3486784401 z. -/
def route400 : Chain :=
  ⟨⟨1861707538, 4831838208⟩, 29, [], 29⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861707538 4831838208 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 50823 (mod 131072): B = 1873540882 (mod 4831838208), clock 29, endpoint 450665831 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨1873540882, 4831838208⟩, 29, [], 29⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873540882 4831838208 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 50824 (mod 131072): B = 1873577746 (mod 4831838208), clock 29, endpoint 50074967 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨1873577746, 4831838208⟩, 29, [], 29⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1873577746 4831838208 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 50916 (mod 131072): B = 1876969234 (mod 4831838208), clock 29, endpoint 150496832 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨1876969234, 4831838208⟩, 29, [], 29⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876969234 4831838208 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 51164 (mod 131072): B = 1886111506 (mod 4831838208), clock 29, endpoint 50409956 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨1886111506, 4831838208⟩, 29, [], 29⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886111506 4831838208 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 51199 (mod 131072): B = 1887401746 (mod 4831838208), clock 29, endpoint 151333319 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨1887401746, 4831838208⟩, 29, [], 29⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887401746 4831838208 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 51842 (mod 131072): B = 1911105298 (mod 4831838208), clock 29, endpoint 51077963 + 129140163 z. -/
def route406 : Chain :=
  ⟨⟨1911105298, 4831838208⟩, 29, [], 29⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1911105298 4831838208 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 52030 (mod 131072): B = 1918035730 (mod 4831838208), clock 29, endpoint 51263192 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨1918035730, 4831838208⟩, 29, [], 29⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1918035730 4831838208 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 52094 (mod 131072): B = 1920395026 (mod 4831838208), clock 29, endpoint 17108750 + 43046721 z. -/
def route408 : Chain :=
  ⟨⟨1920395026, 4831838208⟩, 29, [], 29⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920395026 4831838208 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 52374 (mod 131072): B = 1930716946 (mod 4831838208), clock 29, endpoint 51602123 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨1930716946, 4831838208⟩, 29, [], 29⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1930716946 4831838208 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 52423 (mod 131072): B = 1932523282 (mod 4831838208), clock 29, endpoint 4183682339 + 10460353203 z. -/
def route410 : Chain :=
  ⟨⟨1932523282, 4831838208⟩, 29, [], 29⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932523282 4831838208 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 52426 (mod 131072): B = 1932633874 (mod 4831838208), clock 29, endpoint 154960067 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨1932633874, 4831838208⟩, 29, [], 29⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1932633874 4831838208 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 52821 (mod 131072): B = 1947195154 (mod 4831838208), clock 29, endpoint 156127601 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨1947195154, 4831838208⟩, 29, [], 29⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947195154 4831838208 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 52998 (mod 131072): B = 1953720082 (mod 4831838208), clock 29, endpoint 17405642 + 43046721 z. -/
def route413 : Chain :=
  ⟨⟨1953720082, 4831838208⟩, 29, [], 29⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1953720082 4831838208 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 53178 (mod 131072): B = 1960355602 (mod 4831838208), clock 29, endpoint 157182815 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨1960355602, 4831838208⟩, 29, [], 29⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1960355602 4831838208 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 53278 (mod 131072): B = 1964042002 (mod 4831838208), clock 29, endpoint 52492799 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨1964042002, 4831838208⟩, 29, [], 29⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1964042002 4831838208 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 53353 (mod 131072): B = 1966806802 (mod 4831838208), clock 29, endpoint 473100230 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨1966806802, 4831838208⟩, 29, [], 29⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966806802 4831838208 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 53369 (mod 131072): B = 1967396626 (mod 4831838208), clock 29, endpoint 52582457 + 129140163 z. -/
def route417 : Chain :=
  ⟨⟨1967396626, 4831838208⟩, 29, [], 29⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1967396626 4831838208 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 53388 (mod 131072): B = 1968097042 (mod 4831838208), clock 29, endpoint 473410595 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨1968097042, 4831838208⟩, 29, [], 29⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1968097042 4831838208 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 53450 (mod 131072): B = 1970382610 (mod 4831838208), clock 29, endpoint 17554088 + 43046721 z. -/
def route419 : Chain :=
  ⟨⟨1970382610, 4831838208⟩, 29, [], 29⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1970382610 4831838208 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 53737 (mod 131072): B = 1980962578 (mod 4831838208), clock 29, endpoint 158835098 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨1980962578, 4831838208⟩, 29, [], 29⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1980962578 4831838208 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 54294 (mod 131072): B = 2001495826 (mod 4831838208), clock 29, endpoint 53493824 + 129140163 z. -/
def route421 : Chain :=
  ⟨⟨2001495826, 4831838208⟩, 29, [], 29⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001495826 4831838208 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 54453 (mod 131072): B = 2007357202 (mod 4831838208), clock 29, endpoint 160951439 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨2007357202, 4831838208⟩, 29, [], 29⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2007357202 4831838208 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 54574 (mod 131072): B = 2011817746 (mod 4831838208), clock 29, endpoint 161309090 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨2011817746, 4831838208⟩, 29, [], 29⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011817746 4831838208 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 54782 (mod 131072): B = 2019485458 (mod 4831838208), clock 29, endpoint 53974631 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨2019485458, 4831838208⟩, 29, [], 29⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019485458 4831838208 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 54799 (mod 131072): B = 2020112146 (mod 4831838208), clock 29, endpoint 485922422 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨2020112146, 4831838208⟩, 29, [], 29⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020112146 4831838208 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 54800 (mod 131072): B = 2020149010 (mod 4831838208), clock 29, endpoint 161977097 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨2020149010, 4831838208⟩, 29, [], 29⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020149010 4831838208 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 54801 (mod 131072): B = 2020185874 (mod 4831838208), clock 29, endpoint 53993351 + 129140163 z. -/
def route427 : Chain :=
  ⟨⟨2020185874, 4831838208⟩, 29, [], 29⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2020185874 4831838208 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 54949 (mod 131072): B = 2025641746 (mod 4831838208), clock 29, endpoint 487252523 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨2025641746, 4831838208⟩, 29, [], 29⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025641746 4831838208 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 54962 (mod 131072): B = 2026120978 (mod 4831838208), clock 29, endpoint 162455933 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨2026120978, 4831838208⟩, 29, [], 29⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026120978 4831838208 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 55045 (mod 131072): B = 2029180690 (mod 4831838208), clock 29, endpoint 488103788 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨2029180690, 4831838208⟩, 29, [], 29⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029180690 4831838208 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 55138 (mod 131072): B = 2032609042 (mod 4831838208), clock 29, endpoint 1466785361 + 3486784401 z. -/
def route431 : Chain :=
  ⟨⟨2032609042, 4831838208⟩, 29, [], 29⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2032609042 4831838208 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 55207 (mod 131072): B = 2035152658 (mod 4831838208), clock 29, endpoint 163180100 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨2035152658, 4831838208⟩, 29, [], 29⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035152658 4831838208 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 55214 (mod 131072): B = 2035410706 (mod 4831838208), clock 29, endpoint 163200791 + 387420489 z. -/
def route433 : Chain :=
  ⟨⟨2035410706, 4831838208⟩, 29, [], 29⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035410706 4831838208 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 55389 (mod 131072): B = 2041861906 (mod 4831838208), clock 29, endpoint 1473462470 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨2041861906, 4831838208⟩, 29, [], 29⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2041861906 4831838208 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 55422 (mod 131072): B = 2043078418 (mod 4831838208), clock 29, endpoint 491446784 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨2043078418, 4831838208⟩, 29, [], 29⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2043078418 4831838208 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 55654 (mod 131072): B = 2051630866 (mod 4831838208), clock 29, endpoint 54833780 + 129140163 z. -/
def route436 : Chain :=
  ⟨⟨2051630866, 4831838208⟩, 29, [], 29⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2051630866 4831838208 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 55666 (mod 131072): B = 2052073234 (mod 4831838208), clock 29, endpoint 164536805 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨2052073234, 4831838208⟩, 29, [], 29⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2052073234 4831838208 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 55735 (mod 131072): B = 2054616850 (mod 4831838208), clock 29, endpoint 164740754 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨2054616850, 4831838208⟩, 29, [], 29⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2054616850 4831838208 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 55800 (mod 131072): B = 2057013010 (mod 4831838208), clock 29, endpoint 54977627 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨2057013010, 4831838208⟩, 29, [], 29⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2057013010 4831838208 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 55986 (mod 131072): B = 2063869714 (mod 4831838208), clock 29, endpoint 496447967 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨2063869714, 4831838208⟩, 29, [], 29⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063869714 4831838208 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 56100 (mod 131072): B = 2068072210 (mod 4831838208), clock 29, endpoint 497458847 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨2068072210, 4831838208⟩, 29, [], 29⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2068072210 4831838208 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 56278 (mod 131072): B = 2074634002 (mod 4831838208), clock 29, endpoint 18482861 + 43046721 z. -/
def route442 : Chain :=
  ⟨⟨2074634002, 4831838208⟩, 29, [], 29⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074634002 4831838208 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 56309 (mod 131072): B = 2075776786 (mod 4831838208), clock 29, endpoint 55479125 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨2075776786, 4831838208⟩, 29, [], 29⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075776786 4831838208 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 56683 (mod 131072): B = 2089563922 (mod 4831838208), clock 29, endpoint 502628510 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨2089563922, 4831838208⟩, 29, [], 29⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2089563922 4831838208 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 56779 (mod 131072): B = 2093102866 (mod 4831838208), clock 29, endpoint 167826593 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨2093102866, 4831838208⟩, 29, [], 29⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2093102866 4831838208 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 57006 (mod 131072): B = 2101470994 (mod 4831838208), clock 29, endpoint 56165852 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨2101470994, 4831838208⟩, 29, [], 29⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101470994 4831838208 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 57085 (mod 131072): B = 2104383250 (mod 4831838208), clock 29, endpoint 506193185 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨2104383250, 4831838208⟩, 29, [], 29⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2104383250 4831838208 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 57167 (mod 131072): B = 2107406098 (mod 4831838208), clock 29, endpoint 168973436 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨2107406098, 4831838208⟩, 29, [], 29⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107406098 4831838208 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 57419 (mod 131072): B = 2116695826 (mod 4831838208), clock 29, endpoint 169718294 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨2116695826, 4831838208⟩, 29, [], 29⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2116695826 4831838208 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 57431 (mod 131072): B = 2117138194 (mod 4831838208), clock 29, endpoint 169753763 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨2117138194, 4831838208⟩, 29, [], 29⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2117138194 4831838208 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 57456 (mod 131072): B = 2118059794 (mod 4831838208), clock 29, endpoint 4585346759 + 10460353203 z. -/
def route451 : Chain :=
  ⟨⟨2118059794, 4831838208⟩, 29, [], 29⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118059794 4831838208 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 57630 (mod 131072): B = 2124474130 (mod 4831838208), clock 29, endpoint 170341967 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨2124474130, 4831838208⟩, 29, [], 29⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124474130 4831838208 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 57645 (mod 131072): B = 2125027090 (mod 4831838208), clock 29, endpoint 170386301 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨2125027090, 4831838208⟩, 29, [], 29⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125027090 4831838208 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 57685 (mod 131072): B = 2126501650 (mod 4831838208), clock 29, endpoint 170504534 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨2126501650, 4831838208⟩, 29, [], 29⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126501650 4831838208 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 57739 (mod 131072): B = 2128492306 (mod 4831838208), clock 29, endpoint 511992434 + 1162261467 z. -/
def route455 : Chain :=
  ⟨⟨2128492306, 4831838208⟩, 29, [], 29⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128492306 4831838208 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 57909 (mod 131072): B = 2134759186 (mod 4831838208), clock 29, endpoint 171166628 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨2134759186, 4831838208⟩, 29, [], 29⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134759186 4831838208 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 58080 (mod 131072): B = 2141062930 (mod 4831838208), clock 29, endpoint 171672068 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨2141062930, 4831838208⟩, 29, [], 29⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141062930 4831838208 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 58273 (mod 131072): B = 2148177682 (mod 4831838208), clock 29, endpoint 172242533 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨2148177682, 4831838208⟩, 29, [], 29⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148177682 4831838208 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 58287 (mod 131072): B = 2148693778 (mod 4831838208), clock 29, endpoint 516851741 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨2148693778, 4831838208⟩, 29, [], 29⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148693778 4831838208 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 58288 (mod 131072): B = 2148730642 (mod 4831838208), clock 29, endpoint 57428957 + 129140163 z. -/
def route460 : Chain :=
  ⟨⟨2148730642, 4831838208⟩, 29, [], 29⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148730642 4831838208 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 58411 (mod 131072): B = 2153264914 (mod 4831838208), clock 29, endpoint 172650431 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨2153264914, 4831838208⟩, 29, [], 29⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153264914 4831838208 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 58654 (mod 131072): B = 2162222866 (mod 4831838208), clock 29, endpoint 19263188 + 43046721 z. -/
def route462 : Chain :=
  ⟨⟨2162222866, 4831838208⟩, 29, [], 29⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162222866 4831838208 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 58681 (mod 131072): B = 2163218194 (mod 4831838208), clock 29, endpoint 520345478 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨2163218194, 4831838208⟩, 29, [], 29⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163218194 4831838208 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 58704 (mod 131072): B = 2164066066 (mod 4831838208), clock 29, endpoint 57838826 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨2164066066, 4831838208⟩, 29, [], 29⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164066066 4831838208 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 58709 (mod 131072): B = 2164250386 (mod 4831838208), clock 29, endpoint 19281251 + 43046721 z. -/
def route465 : Chain :=
  ⟨⟨2164250386, 4831838208⟩, 29, [], 29⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164250386 4831838208 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 58930 (mod 131072): B = 2172397330 (mod 4831838208), clock 29, endpoint 58061495 + 129140163 z. -/
def route466 : Chain :=
  ⟨⟨2172397330, 4831838208⟩, 29, [], 29⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172397330 4831838208 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 58946 (mod 131072): B = 2172987154 (mod 4831838208), clock 29, endpoint 174231776 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨2172987154, 4831838208⟩, 29, [], 29⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172987154 4831838208 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 59080 (mod 131072): B = 2177926930 (mod 4831838208), clock 29, endpoint 58209284 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨2177926930, 4831838208⟩, 29, [], 29⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177926930 4831838208 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 59211 (mod 131072): B = 2182756114 (mod 4831838208), clock 29, endpoint 58338353 + 129140163 z. -/
def route469 : Chain :=
  ⟨⟨2182756114, 4831838208⟩, 29, [], 29⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2182756114 4831838208 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 59573 (mod 131072): B = 2196100882 (mod 4831838208), clock 29, endpoint 528255155 + 1162261467 z. -/
def route470 : Chain :=
  ⟨⟨2196100882, 4831838208⟩, 29, [], 29⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2196100882 4831838208 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 59664 (mod 131072): B = 2199455506 (mod 4831838208), clock 29, endpoint 176354030 + 387420489 z. -/
def route471 : Chain :=
  ⟨⟨2199455506, 4831838208⟩, 29, [], 29⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199455506 4831838208 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 59670 (mod 131072): B = 2199676690 (mod 4831838208), clock 29, endpoint 19596863 + 43046721 z. -/
def route472 : Chain :=
  ⟨⟨2199676690, 4831838208⟩, 29, [], 29⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199676690 4831838208 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 59753 (mod 131072): B = 2202736402 (mod 4831838208), clock 29, endpoint 529851278 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨2202736402, 4831838208⟩, 29, [], 29⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202736402 4831838208 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 59925 (mod 131072): B = 2209077010 (mod 4831838208), clock 29, endpoint 531376463 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨2209077010, 4831838208⟩, 29, [], 29⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209077010 4831838208 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 59964 (mod 131072): B = 2210514706 (mod 4831838208), clock 29, endpoint 177240764 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨2210514706, 4831838208⟩, 29, [], 29⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210514706 4831838208 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 60174 (mod 131072): B = 2218256146 (mod 4831838208), clock 29, endpoint 59287160 + 129140163 z. -/
def route476 : Chain :=
  ⟨⟨2218256146, 4831838208⟩, 29, [], 29⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218256146 4831838208 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 60239 (mod 131072): B = 2220652306 (mod 4831838208), clock 29, endpoint 534160811 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨2220652306, 4831838208⟩, 29, [], 29⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220652306 4831838208 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 60406 (mod 131072): B = 2226808594 (mod 4831838208), clock 29, endpoint 59515742 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨2226808594, 4831838208⟩, 29, [], 29⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2226808594 4831838208 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 60511 (mod 131072): B = 2230679314 (mod 4831838208), clock 29, endpoint 178857578 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨2230679314, 4831838208⟩, 29, [], 29⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230679314 4831838208 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 60688 (mod 131072): B = 2237204242 (mod 4831838208), clock 29, endpoint 19931195 + 43046721 z. -/
def route480 : Chain :=
  ⟨⟨2237204242, 4831838208⟩, 29, [], 29⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237204242 4831838208 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 60734 (mod 131072): B = 2238899986 (mod 4831838208), clock 29, endpoint 179516717 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨2238899986, 4831838208⟩, 29, [], 29⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2238899986 4831838208 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 60806 (mod 131072): B = 2241554194 (mod 4831838208), clock 29, endpoint 19969949 + 43046721 z. -/
def route482 : Chain :=
  ⟨⟨2241554194, 4831838208⟩, 29, [], 29⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241554194 4831838208 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 60868 (mod 131072): B = 2243839762 (mod 4831838208), clock 29, endpoint 179912792 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨2243839762, 4831838208⟩, 29, [], 29⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2243839762 4831838208 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 61149 (mod 131072): B = 2254198546 (mod 4831838208), clock 29, endpoint 542230100 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨2254198546, 4831838208⟩, 29, [], 29⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254198546 4831838208 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 61151 (mod 131072): B = 2254272274 (mod 4831838208), clock 29, endpoint 180749279 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨2254272274, 4831838208⟩, 29, [], 29⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254272274 4831838208 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 61169 (mod 131072): B = 2254935826 (mod 4831838208), clock 29, endpoint 542407448 + 1162261467 z. -/
def route486 : Chain :=
  ⟨⟨2254935826, 4831838208⟩, 29, [], 29⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254935826 4831838208 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 61301 (mod 131072): B = 2259801874 (mod 4831838208), clock 29, endpoint 1630733816 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨2259801874, 4831838208⟩, 29, [], 29⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259801874 4831838208 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 61471 (mod 131072): B = 2266068754 (mod 4831838208), clock 29, endpoint 545085389 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨2266068754, 4831838208⟩, 29, [], 29⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266068754 4831838208 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 61473 (mod 131072): B = 2266142482 (mod 4831838208), clock 29, endpoint 60567014 + 129140163 z. -/
def route489 : Chain :=
  ⟨⟨2266142482, 4831838208⟩, 29, [], 29⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266142482 4831838208 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 61483 (mod 131072): B = 2266511122 (mod 4831838208), clock 29, endpoint 545191796 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨2266511122, 4831838208⟩, 29, [], 29⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266511122 4831838208 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 61532 (mod 131072): B = 2268317458 (mod 4831838208), clock 29, endpoint 60625145 + 129140163 z. -/
def route491 : Chain :=
  ⟨⟨2268317458, 4831838208⟩, 29, [], 29⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2268317458 4831838208 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 61568 (mod 131072): B = 2269644562 (mod 4831838208), clock 29, endpoint 60660614 + 129140163 z. -/
def route492 : Chain :=
  ⟨⟨2269644562, 4831838208⟩, 29, [], 29⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269644562 4831838208 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 61757 (mod 131072): B = 2276611858 (mod 4831838208), clock 29, endpoint 1642864349 + 3486784401 z. -/
def route493 : Chain :=
  ⟨⟨2276611858, 4831838208⟩, 29, [], 29⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276611858 4831838208 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 61812 (mod 131072): B = 2278639378 (mod 4831838208), clock 29, endpoint 182703053 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨2278639378, 4831838208⟩, 29, [], 29⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278639378 4831838208 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 61943 (mod 131072): B = 2283468562 (mod 4831838208), clock 29, endpoint 183090260 + 387420489 z. -/
def route495 : Chain :=
  ⟨⟨2283468562, 4831838208⟩, 29, [], 29⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283468562 4831838208 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 62943 (mod 131072): B = 2320332562 (mod 4831838208), clock 29, endpoint 62015348 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨2320332562, 4831838208⟩, 29, [], 29⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320332562 4831838208 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 62944 (mod 131072): B = 2320369426 (mod 4831838208), clock 29, endpoint 186049001 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨2320369426, 4831838208⟩, 29, [], 29⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320369426 4831838208 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 63038 (mod 131072): B = 2323834642 (mod 4831838208), clock 29, endpoint 62108948 + 129140163 z. -/
def route498 : Chain :=
  ⟨⟨2323834642, 4831838208⟩, 29, [], 29⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323834642 4831838208 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 63478 (mod 131072): B = 2340054802 (mod 4831838208), clock 29, endpoint 6949163 + 14348907 z. -/
def route499 : Chain :=
  ⟨⟨2340054802, 4831838208⟩, 29, [], 29⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340054802 4831838208 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 63657 (mod 131072): B = 2346653458 (mod 4831838208), clock 29, endpoint 564469418 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨2346653458, 4831838208⟩, 29, [], 29⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2346653458 4831838208 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 63790 (mod 131072): B = 2351556370 (mod 4831838208), clock 29, endpoint 565648778 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨2351556370, 4831838208⟩, 29, [], 29⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351556370 4831838208 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 63940 (mod 131072): B = 2357085970 (mod 4831838208), clock 29, endpoint 566978879 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨2357085970, 4831838208⟩, 29, [], 29⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357085970 4831838208 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 63968 (mod 131072): B = 2358118162 (mod 4831838208), clock 29, endpoint 21008414 + 43046721 z. -/
def route503 : Chain :=
  ⟨⟨2358118162, 4831838208⟩, 29, [], 29⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358118162 4831838208 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 64017 (mod 131072): B = 2359924498 (mod 4831838208), clock 29, endpoint 189220556 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨2359924498, 4831838208⟩, 29, [], 29⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2359924498 4831838208 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 64086 (mod 131072): B = 2362468114 (mod 4831838208), clock 29, endpoint 21047168 + 43046721 z. -/
def route505 : Chain :=
  ⟨⟨2362468114, 4831838208⟩, 29, [], 29⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362468114 4831838208 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 64156 (mod 131072): B = 2365048594 (mod 4831838208), clock 29, endpoint 7023386 + 14348907 z. -/
def route506 : Chain :=
  ⟨⟨2365048594, 4831838208⟩, 29, [], 29⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365048594 4831838208 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 64157 (mod 131072): B = 2365085458 (mod 4831838208), clock 29, endpoint 1706709278 + 3486784401 z. -/
def route507 : Chain :=
  ⟨⟨2365085458, 4831838208⟩, 29, [], 29⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365085458 4831838208 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 64225 (mod 131072): B = 2367592210 (mod 4831838208), clock 29, endpoint 63278453 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨2367592210, 4831838208⟩, 29, [], 29⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367592210 4831838208 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 64424 (mod 131072): B = 2374928146 (mod 4831838208), clock 29, endpoint 190423559 + 387420489 z. -/
def route509 : Chain :=
  ⟨⟨2374928146, 4831838208⟩, 29, [], 29⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2374928146 4831838208 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 64549 (mod 131072): B = 2379536146 (mod 4831838208), clock 29, endpoint 572379095 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨2379536146, 4831838208⟩, 29, [], 29⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379536146 4831838208 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 64719 (mod 131072): B = 2385803026 (mod 4831838208), clock 29, endpoint 191295515 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨2385803026, 4831838208⟩, 29, [], 29⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385803026 4831838208 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 64812 (mod 131072): B = 2389231378 (mod 4831838208), clock 29, endpoint 63856802 + 129140163 z. -/
def route512 : Chain :=
  ⟨⟨2389231378, 4831838208⟩, 29, [], 29⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389231378 4831838208 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 64867 (mod 131072): B = 2391258898 (mod 4831838208), clock 29, endpoint 63910991 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨2391258898, 4831838208⟩, 29, [], 29⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2391258898 4831838208 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 64901 (mod 131072): B = 2392512274 (mod 4831838208), clock 29, endpoint 575500403 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨2392512274, 4831838208⟩, 29, [], 29⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392512274 4831838208 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 64909 (mod 131072): B = 2392807186 (mod 4831838208), clock 29, endpoint 575571341 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨2392807186, 4831838208⟩, 29, [], 29⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392807186 4831838208 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 64952 (mod 131072): B = 2394392338 (mod 4831838208), clock 29, endpoint 191984213 + 387420489 z. -/
def route516 : Chain :=
  ⟨⟨2394392338, 4831838208⟩, 29, [], 29⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394392338 4831838208 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 65264 (mod 131072): B = 2405893906 (mod 4831838208), clock 29, endpoint 64302140 + 129140163 z. -/
def route517 : Chain :=
  ⟨⟨2405893906, 4831838208⟩, 29, [], 29⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2405893906 4831838208 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 65429 (mod 131072): B = 2411976466 (mod 4831838208), clock 29, endpoint 580182365 + 1162261467 z. -/
def route518 : Chain :=
  ⟨⟨2411976466, 4831838208⟩, 29, [], 29⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411976466 4831838208 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 65618 (mod 131072): B = 2418943762 (mod 4831838208), clock 29, endpoint 193952765 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨2418943762, 4831838208⟩, 29, [], 29⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418943762 4831838208 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 65649 (mod 131072): B = 2420086546 (mod 4831838208), clock 29, endpoint 194044394 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨2420086546, 4831838208⟩, 29, [], 29⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420086546 4831838208 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 65682 (mod 131072): B = 2421303058 (mod 4831838208), clock 29, endpoint 582425804 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨2421303058, 4831838208⟩, 29, [], 29⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2421303058 4831838208 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 65942 (mod 131072): B = 2430887698 (mod 4831838208), clock 29, endpoint 64970147 + 129140163 z. -/
def route522 : Chain :=
  ⟨⟨2430887698, 4831838208⟩, 29, [], 29⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430887698 4831838208 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 65963 (mod 131072): B = 2431661842 (mod 4831838208), clock 29, endpoint 194972510 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨2431661842, 4831838208⟩, 29, [], 29⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431661842 4831838208 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 65978 (mod 131072): B = 2432214802 (mod 4831838208), clock 29, endpoint 65005616 + 129140163 z. -/
def route524 : Chain :=
  ⟨⟨2432214802, 4831838208⟩, 29, [], 29⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2432214802 4831838208 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 65995 (mod 131072): B = 2432841490 (mod 4831838208), clock 29, endpoint 585201287 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨2432841490, 4831838208⟩, 29, [], 29⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2432841490 4831838208 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 66118 (mod 131072): B = 2437375762 (mod 4831838208), clock 29, endpoint 21714518 + 43046721 z. -/
def route526 : Chain :=
  ⟨⟨2437375762, 4831838208⟩, 29, [], 29⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2437375762 4831838208 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 66158 (mod 131072): B = 2438850322 (mod 4831838208), clock 29, endpoint 195548888 + 387420489 z. -/
def route527 : Chain :=
  ⟨⟨2438850322, 4831838208⟩, 29, [], 29⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438850322 4831838208 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 66222 (mod 131072): B = 2441209618 (mod 4831838208), clock 29, endpoint 195738059 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨2441209618, 4831838208⟩, 29, [], 29⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441209618 4831838208 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 66308 (mod 131072): B = 2444379922 (mod 4831838208), clock 29, endpoint 1763930297 + 3486784401 z. -/
def route529 : Chain :=
  ⟨⟨2444379922, 4831838208⟩, 29, [], 29⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444379922 4831838208 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 66505 (mod 131072): B = 2451642130 (mod 4831838208), clock 29, endpoint 196574546 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨2451642130, 4831838208⟩, 29, [], 29⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2451642130 4831838208 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 66648 (mod 131072): B = 2456913682 (mod 4831838208), clock 29, endpoint 196997222 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨2456913682, 4831838208⟩, 29, [], 29⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2456913682 4831838208 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 66674 (mod 131072): B = 2457872146 (mod 4831838208), clock 29, endpoint 197074073 + 387420489 z. -/
def route532 : Chain :=
  ⟨⟨2457872146, 4831838208⟩, 29, [], 29⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457872146 4831838208 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 66796 (mod 131072): B = 2462369554 (mod 4831838208), clock 29, endpoint 21937187 + 43046721 z. -/
def route533 : Chain :=
  ⟨⟨2462369554, 4831838208⟩, 29, [], 29⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2462369554 4831838208 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 66900 (mod 131072): B = 2466203410 (mod 4831838208), clock 29, endpoint 197742080 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨2466203410, 4831838208⟩, 29, [], 29⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466203410 4831838208 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 66908 (mod 131072): B = 2466498322 (mod 4831838208), clock 29, endpoint 21973970 + 43046721 z. -/
def route535 : Chain :=
  ⟨⟨2466498322, 4831838208⟩, 29, [], 29⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466498322 4831838208 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 67186 (mod 131072): B = 2476746514 (mod 4831838208), clock 29, endpoint 66195812 + 129140163 z. -/
def route536 : Chain :=
  ⟨⟨2476746514, 4831838208⟩, 29, [], 29⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476746514 4831838208 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 67390 (mod 131072): B = 2484266770 (mod 4831838208), clock 29, endpoint 199190414 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨2484266770, 4831838208⟩, 29, [], 29⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484266770 4831838208 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 67397 (mod 131072): B = 2484524818 (mod 4831838208), clock 29, endpoint 597633311 + 1162261467 z. -/
def route538 : Chain :=
  ⟨⟨2484524818, 4831838208⟩, 29, [], 29⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484524818 4831838208 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 67505 (mod 131072): B = 2488506130 (mod 4831838208), clock 29, endpoint 66510110 + 129140163 z. -/
def route539 : Chain :=
  ⟨⟨2488506130, 4831838208⟩, 29, [], 29⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488506130 4831838208 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 67879 (mod 131072): B = 2502293266 (mod 4831838208), clock 29, endpoint 601907375 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨2502293266, 4831838208⟩, 29, [], 29⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2502293266 4831838208 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 67957 (mod 131072): B = 2505168658 (mod 4831838208), clock 29, endpoint 66955448 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨2505168658, 4831838208⟩, 29, [], 29⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2505168658 4831838208 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 67973 (mod 131072): B = 2505758482 (mod 4831838208), clock 29, endpoint 1808222717 + 3486784401 z. -/
def route542 : Chain :=
  ⟨⟨2505758482, 4831838208⟩, 29, [], 29⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2505758482 4831838208 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 68183 (mod 131072): B = 2513499922 (mod 4831838208), clock 29, endpoint 67178117 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨2513499922, 4831838208⟩, 29, [], 29⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2513499922 4831838208 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 68432 (mod 131072): B = 2522679058 (mod 4831838208), clock 29, endpoint 67423448 + 129140163 z. -/
def route544 : Chain :=
  ⟨⟨2522679058, 4831838208⟩, 29, [], 29⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2522679058 4831838208 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 68613 (mod 131072): B = 2529351442 (mod 4831838208), clock 29, endpoint 608416010 + 1162261467 z. -/
def route545 : Chain :=
  ⟨⟨2529351442, 4831838208⟩, 29, [], 29⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2529351442 4831838208 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 68881 (mod 131072): B = 2539230994 (mod 4831838208), clock 29, endpoint 203597489 + 387420489 z. -/
def route546 : Chain :=
  ⟨⟨2539230994, 4831838208⟩, 29, [], 29⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539230994 4831838208 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 69105 (mod 131072): B = 2547488530 (mod 4831838208), clock 29, endpoint 204259583 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨2547488530, 4831838208⟩, 29, [], 29⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547488530 4831838208 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 69161 (mod 131072): B = 2549552914 (mod 4831838208), clock 29, endpoint 613275320 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨2549552914, 4831838208⟩, 29, [], 29⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2549552914 4831838208 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 69230 (mod 131072): B = 2552096530 (mod 4831838208), clock 29, endpoint 613887167 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨2552096530, 4831838208⟩, 29, [], 29⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552096530 4831838208 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 69448 (mod 131072): B = 2560132882 (mod 4831838208), clock 29, endpoint 68424473 + 129140163 z. -/
def route550 : Chain :=
  ⟨⟨2560132882, 4831838208⟩, 29, [], 29⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2560132882 4831838208 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 69483 (mod 131072): B = 2561423122 (mod 4831838208), clock 29, endpoint 616130606 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨2561423122, 4831838208⟩, 29, [], 29⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2561423122 4831838208 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 69727 (mod 131072): B = 2570417938 (mod 4831838208), clock 29, endpoint 618294242 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨2570417938, 4831838208⟩, 29, [], 29⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570417938 4831838208 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 69890 (mod 131072): B = 2576426770 (mod 4831838208), clock 29, endpoint 206579873 + 387420489 z. -/
def route553 : Chain :=
  ⟨⟨2576426770, 4831838208⟩, 29, [], 29⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576426770 4831838208 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 69905 (mod 131072): B = 2576979730 (mod 4831838208), clock 29, endpoint 22958246 + 43046721 z. -/
def route554 : Chain :=
  ⟨⟨2576979730, 4831838208⟩, 29, [], 29⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576979730 4831838208 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 70109 (mod 131072): B = 2584499986 (mod 4831838208), clock 29, endpoint 1865044703 + 3486784401 z. -/
def route555 : Chain :=
  ⟨⟨2584499986, 4831838208⟩, 29, [], 29⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2584499986 4831838208 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 70188 (mod 131072): B = 2587412242 (mod 4831838208), clock 29, endpoint 23051189 + 43046721 z. -/
def route556 : Chain :=
  ⟨⟨2587412242, 4831838208⟩, 29, [], 29⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587412242 4831838208 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 70246 (mod 131072): B = 2589550354 (mod 4831838208), clock 29, endpoint 69210713 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨2589550354, 4831838208⟩, 29, [], 29⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589550354 4831838208 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 70292 (mod 131072): B = 2591246098 (mod 4831838208), clock 29, endpoint 1869912884 + 3486784401 z. -/
def route558 : Chain :=
  ⟨⟨2591246098, 4831838208⟩, 29, [], 29⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2591246098 4831838208 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 70386 (mod 131072): B = 2594711314 (mod 4831838208), clock 29, endpoint 624137825 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨2594711314, 4831838208⟩, 29, [], 29⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594711314 4831838208 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 70594 (mod 131072): B = 2602379026 (mod 4831838208), clock 29, endpoint 208660745 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨2602379026, 4831838208⟩, 29, [], 29⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2602379026 4831838208 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 70646 (mod 131072): B = 2604295954 (mod 4831838208), clock 29, endpoint 23201606 + 43046721 z. -/
def route561 : Chain :=
  ⟨⟨2604295954, 4831838208⟩, 29, [], 29⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604295954 4831838208 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 70689 (mod 131072): B = 2605881106 (mod 4831838208), clock 29, endpoint 208941545 + 387420489 z. -/
def route562 : Chain :=
  ⟨⟨2605881106, 4831838208⟩, 29, [], 29⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2605881106 4831838208 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 70769 (mod 131072): B = 2608830226 (mod 4831838208), clock 29, endpoint 627534020 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨2608830226, 4831838208⟩, 29, [], 29⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2608830226 4831838208 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 70788 (mod 131072): B = 2609530642 (mod 4831838208), clock 29, endpoint 627702500 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨2609530642, 4831838208⟩, 29, [], 29⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2609530642 4831838208 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 70914 (mod 131072): B = 2614175506 (mod 4831838208), clock 29, endpoint 628819787 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨2614175506, 4831838208⟩, 29, [], 29⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614175506 4831838208 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 70924 (mod 131072): B = 2614544146 (mod 4831838208), clock 29, endpoint 69878720 + 129140163 z. -/
def route566 : Chain :=
  ⟨⟨2614544146, 4831838208⟩, 29, [], 29⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614544146 4831838208 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 71028 (mod 131072): B = 2618378002 (mod 4831838208), clock 29, endpoint 629830667 + 1162261467 z. -/
def route567 : Chain :=
  ⟨⟨2618378002, 4831838208⟩, 29, [], 29⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2618378002 4831838208 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 71037 (mod 131072): B = 2618709778 (mod 4831838208), clock 29, endpoint 629910470 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨2618709778, 4831838208⟩, 29, [], 29⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2618709778 4831838208 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 71101 (mod 131072): B = 2621069074 (mod 4831838208), clock 29, endpoint 630477980 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨2621069074, 4831838208⟩, 29, [], 29⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621069074 4831838208 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 71121 (mod 131072): B = 2621806354 (mod 4831838208), clock 29, endpoint 630655328 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨2621806354, 4831838208⟩, 29, [], 29⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621806354 4831838208 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 71160 (mod 131072): B = 2623244050 (mod 4831838208), clock 29, endpoint 210333719 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨2623244050, 4831838208⟩, 29, [], 29⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623244050 4831838208 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 71341 (mod 131072): B = 2629916434 (mod 4831838208), clock 29, endpoint 210868715 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨2629916434, 4831838208⟩, 29, [], 29⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629916434 4831838208 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 71370 (mod 131072): B = 2630985490 (mod 4831838208), clock 29, endpoint 70318145 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨2630985490, 4831838208⟩, 29, [], 29⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2630985490 4831838208 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 71510 (mod 131072): B = 2636146450 (mod 4831838208), clock 29, endpoint 7828454 + 14348907 z. -/
def route574 : Chain :=
  ⟨⟨2636146450, 4831838208⟩, 29, [], 29⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2636146450 4831838208 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 71901 (mod 131072): B = 2650560274 (mod 4831838208), clock 29, endpoint 637571861 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨2650560274, 4831838208⟩, 29, [], 29⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650560274 4831838208 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 72121 (mod 131072): B = 2658670354 (mod 4831838208), clock 29, endpoint 213174227 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨2658670354, 4831838208⟩, 29, [], 29⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2658670354 4831838208 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 72285 (mod 131072): B = 2664716050 (mod 4831838208), clock 29, endpoint 640976924 + 1162261467 z. -/
def route577 : Chain :=
  ⟨⟨2664716050, 4831838208⟩, 29, [], 29⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2664716050 4831838208 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 72378 (mod 131072): B = 2668144402 (mod 4831838208), clock 29, endpoint 213933863 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨2668144402, 4831838208⟩, 29, [], 29⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2668144402 4831838208 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 72441 (mod 131072): B = 2670466834 (mod 4831838208), clock 29, endpoint 642360233 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨2670466834, 4831838208⟩, 29, [], 29⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2670466834 4831838208 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 72454 (mod 131072): B = 2670946066 (mod 4831838208), clock 29, endpoint 23795390 + 43046721 z. -/
def route580 : Chain :=
  ⟨⟨2670946066, 4831838208⟩, 29, [], 29⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2670946066 4831838208 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 72481 (mod 131072): B = 2671941394 (mod 4831838208), clock 29, endpoint 71412770 + 129140163 z. -/
def route581 : Chain :=
  ⟨⟨2671941394, 4831838208⟩, 29, [], 29⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2671941394 4831838208 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 72497 (mod 131072): B = 2672531218 (mod 4831838208), clock 29, endpoint 1928570411 + 3486784401 z. -/
def route582 : Chain :=
  ⟨⟨2672531218, 4831838208⟩, 29, [], 29⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2672531218 4831838208 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 72503 (mod 131072): B = 2672752402 (mod 4831838208), clock 29, endpoint 642910007 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨2672752402, 4831838208⟩, 29, [], 29⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2672752402 4831838208 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 72610 (mod 131072): B = 2676696850 (mod 4831838208), clock 29, endpoint 5794729328 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨2676696850, 4831838208⟩, 29, [], 29⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2676696850 4831838208 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 73008 (mod 131072): B = 2691368722 (mod 4831838208), clock 29, endpoint 215796008 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨2691368722, 4831838208⟩, 29, [], 29⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2691368722 4831838208 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 73180 (mod 131072): B = 2697709330 (mod 4831838208), clock 29, endpoint 72101468 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨2697709330, 4831838208⟩, 29, [], 29⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2697709330 4831838208 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 73318 (mod 131072): B = 2702796562 (mod 4831838208), clock 29, endpoint 8026382 + 14348907 z. -/
def route587 : Chain :=
  ⟨⟨2702796562, 4831838208⟩, 29, [], 29⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2702796562 4831838208 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 73351 (mod 131072): B = 2704013074 (mod 4831838208), clock 29, endpoint 1951288562 + 3486784401 z. -/
def route588 : Chain :=
  ⟨⟨2704013074, 4831838208⟩, 29, [], 29⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704013074 4831838208 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 73365 (mod 131072): B = 2704529170 (mod 4831838208), clock 29, endpoint 216851222 + 387420489 z. -/
def route589 : Chain :=
  ⟨⟨2704529170, 4831838208⟩, 29, [], 29⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2704529170 4831838208 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 73402 (mod 131072): B = 2705893138 (mod 4831838208), clock 29, endpoint 650881757 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨2705893138, 4831838208⟩, 29, [], 29⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2705893138 4831838208 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 73442 (mod 131072): B = 2707367698 (mod 4831838208), clock 29, endpoint 72359606 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨2707367698, 4831838208⟩, 29, [], 29⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707367698 4831838208 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 73461 (mod 131072): B = 2708068114 (mod 4831838208), clock 29, endpoint 72378326 + 129140163 z. -/
def route592 : Chain :=
  ⟨⟨2708068114, 4831838208⟩, 29, [], 29⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708068114 4831838208 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 73685 (mod 131072): B = 2716325650 (mod 4831838208), clock 29, endpoint 653391218 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨2716325650, 4831838208⟩, 29, [], 29⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716325650 4831838208 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 73687 (mod 131072): B = 2716399378 (mod 4831838208), clock 29, endpoint 72600995 + 129140163 z. -/
def route594 : Chain :=
  ⟨⟨2716399378, 4831838208⟩, 29, [], 29⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2716399378 4831838208 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 73858 (mod 131072): B = 2722703122 (mod 4831838208), clock 29, endpoint 72769475 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨2722703122, 4831838208⟩, 29, [], 29⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2722703122 4831838208 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 73867 (mod 131072): B = 2723034898 (mod 4831838208), clock 29, endpoint 218335025 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨2723034898, 4831838208⟩, 29, [], 29⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2723034898 4831838208 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 73996 (mod 131072): B = 2727790354 (mod 4831838208), clock 29, endpoint 8100605 + 14348907 z. -/
def route597 : Chain :=
  ⟨⟨2727790354, 4831838208⟩, 29, [], 29⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2727790354 4831838208 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 74093 (mod 131072): B = 2731366162 (mod 4831838208), clock 29, endpoint 219003032 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨2731366162, 4831838208⟩, 29, [], 29⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2731366162 4831838208 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 74212 (mod 131072): B = 2735752978 (mod 4831838208), clock 29, endpoint 1974192932 + 3486784401 z. -/
def route599 : Chain :=
  ⟨⟨2735752978, 4831838208⟩, 29, [], 29⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2735752978 4831838208 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 74366 (mod 131072): B = 2741430034 (mod 4831838208), clock 29, endpoint 219809963 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨2741430034, 4831838208⟩, 29, [], 29⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2741430034 4831838208 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 74486 (mod 131072): B = 2745853714 (mod 4831838208), clock 29, endpoint 24462740 + 43046721 z. -/
def route601 : Chain :=
  ⟨⟨2745853714, 4831838208⟩, 29, [], 29⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745853714 4831838208 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 74552 (mod 131072): B = 2748286738 (mod 4831838208), clock 29, endpoint 220359737 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨2748286738, 4831838208⟩, 29, [], 29⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2748286738 4831838208 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 74621 (mod 131072): B = 2750830354 (mod 4831838208), clock 29, endpoint 220563686 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨2750830354, 4831838208⟩, 29, [], 29⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2750830354 4831838208 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 74824 (mod 131072): B = 2758313746 (mod 4831838208), clock 29, endpoint 24573746 + 43046721 z. -/
def route604 : Chain :=
  ⟨⟨2758313746, 4831838208⟩, 29, [], 29⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2758313746 4831838208 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 74853 (mod 131072): B = 2759382802 (mod 4831838208), clock 29, endpoint 663748283 + 1162261467 z. -/
def route605 : Chain :=
  ⟨⟨2759382802, 4831838208⟩, 29, [], 29⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2759382802 4831838208 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 74861 (mod 131072): B = 2759677714 (mod 4831838208), clock 29, endpoint 663819221 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨2759677714, 4831838208⟩, 29, [], 29⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2759677714 4831838208 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 74992 (mod 131072): B = 2764506898 (mod 4831838208), clock 29, endpoint 73886762 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨2764506898, 4831838208⟩, 29, [], 29⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2764506898 4831838208 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 75050 (mod 131072): B = 2766645010 (mod 4831838208), clock 29, endpoint 24647969 + 43046721 z. -/
def route608 : Chain :=
  ⟨⟨2766645010, 4831838208⟩, 29, [], 29⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2766645010 4831838208 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 75385 (mod 131072): B = 2778994450 (mod 4831838208), clock 29, endpoint 74273969 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨2778994450, 4831838208⟩, 29, [], 29⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2778994450 4831838208 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 75390 (mod 131072): B = 2779178770 (mod 4831838208), clock 29, endpoint 24759632 + 43046721 z. -/
def route610 : Chain :=
  ⟨⟨2779178770, 4831838208⟩, 29, [], 29⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779178770 4831838208 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 75444 (mod 131072): B = 2781169426 (mod 4831838208), clock 29, endpoint 74332100 + 129140163 z. -/
def route611 : Chain :=
  ⟨⟨2781169426, 4831838208⟩, 29, [], 29⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2781169426 4831838208 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 75570 (mod 131072): B = 2785814290 (mod 4831838208), clock 29, endpoint 223368725 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨2785814290, 4831838208⟩, 29, [], 29⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785814290 4831838208 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 75670 (mod 131072): B = 2789500690 (mod 4831838208), clock 29, endpoint 74554769 + 129140163 z. -/
def route613 : Chain :=
  ⟨⟨2789500690, 4831838208⟩, 29, [], 29⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2789500690 4831838208 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 75734 (mod 131072): B = 2791859986 (mod 4831838208), clock 29, endpoint 24872609 + 43046721 z. -/
def route614 : Chain :=
  ⟨⟨2791859986, 4831838208⟩, 29, [], 29⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2791859986 4831838208 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 75927 (mod 131072): B = 2798974738 (mod 4831838208), clock 29, endpoint 2019815453 + 3486784401 z. -/
def route615 : Chain :=
  ⟨⟨2798974738, 4831838208⟩, 29, [], 29⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2798974738 4831838208 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 76097 (mod 131072): B = 2805241618 (mod 4831838208), clock 29, endpoint 674779268 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨2805241618, 4831838208⟩, 29, [], 29⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2805241618 4831838208 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 76285 (mod 131072): B = 2812172050 (mod 4831838208), clock 29, endpoint 6088016963 + 10460353203 z. -/
def route617 : Chain :=
  ⟨⟨2812172050, 4831838208⟩, 29, [], 29⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2812172050 4831838208 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 76455 (mod 131072): B = 2818438930 (mod 4831838208), clock 29, endpoint 2033861339 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨2818438930, 4831838208⟩, 29, [], 29⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2818438930 4831838208 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 76460 (mod 131072): B = 2818623250 (mod 4831838208), clock 29, endpoint 75333125 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨2818623250, 4831838208⟩, 29, [], 29⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2818623250 4831838208 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 76568 (mod 131072): B = 2822604562 (mod 4831838208), clock 29, endpoint 6110602112 + 10460353203 z. -/
def route620 : Chain :=
  ⟨⟨2822604562, 4831838208⟩, 29, [], 29⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2822604562 4831838208 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 76625 (mod 131072): B = 2824705810 (mod 4831838208), clock 29, endpoint 679461230 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨2824705810, 4831838208⟩, 29, [], 29⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2824705810 4831838208 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 76948 (mod 131072): B = 2836612882 (mod 4831838208), clock 29, endpoint 75813932 + 129140163 z. -/
def route622 : Chain :=
  ⟨⟨2836612882, 4831838208⟩, 29, [], 29⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2836612882 4831838208 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 77096 (mod 131072): B = 2842068754 (mod 4831838208), clock 29, endpoint 683637752 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨2842068754, 4831838208⟩, 29, [], 29⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842068754 4831838208 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 77097 (mod 131072): B = 2842105618 (mod 4831838208), clock 29, endpoint 227882207 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨2842105618, 4831838208⟩, 29, [], 29⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2842105618 4831838208 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 77159 (mod 131072): B = 2844391186 (mod 4831838208), clock 29, endpoint 228065465 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨2844391186, 4831838208⟩, 29, [], 29⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2844391186 4831838208 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 77192 (mod 131072): B = 2845607698 (mod 4831838208), clock 29, endpoint 228163007 + 387420489 z. -/
def route626 : Chain :=
  ⟨⟨2845607698, 4831838208⟩, 29, [], 29⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2845607698 4831838208 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 77193 (mod 131072): B = 2845644562 (mod 4831838208), clock 29, endpoint 76055321 + 129140163 z. -/
def route627 : Chain :=
  ⟨⟨2845644562, 4831838208⟩, 29, [], 29⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2845644562 4831838208 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 77307 (mod 131072): B = 2849847058 (mod 4831838208), clock 29, endpoint 76167641 + 129140163 z. -/
def route628 : Chain :=
  ⟨⟨2849847058, 4831838208⟩, 29, [], 29⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2849847058 4831838208 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 77400 (mod 131072): B = 2853275410 (mod 4831838208), clock 29, endpoint 76259270 + 129140163 z. -/
def route629 : Chain :=
  ⟨⟨2853275410, 4831838208⟩, 29, [], 29⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2853275410 4831838208 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 77478 (mod 131072): B = 2856150802 (mod 4831838208), clock 29, endpoint 76336121 + 129140163 z. -/
def route630 : Chain :=
  ⟨⟨2856150802, 4831838208⟩, 29, [], 29⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2856150802 4831838208 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 77573 (mod 131072): B = 2859652882 (mod 4831838208), clock 29, endpoint 2063602433 + 3486784401 z. -/
def route631 : Chain :=
  ⟨⟨2859652882, 4831838208⟩, 29, [], 29⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2859652882 4831838208 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 77599 (mod 131072): B = 2860611346 (mod 4831838208), clock 29, endpoint 229366010 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨2860611346, 4831838208⟩, 29, [], 29⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2860611346 4831838208 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 77740 (mod 131072): B = 2865809170 (mod 4831838208), clock 29, endpoint 76594259 + 129140163 z. -/
def route633 : Chain :=
  ⟨⟨2865809170, 4831838208⟩, 29, [], 29⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2865809170 4831838208 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 77756 (mod 131072): B = 2866398994 (mod 4831838208), clock 29, endpoint 2068470614 + 3486784401 z. -/
def route634 : Chain :=
  ⟨⟨2866398994, 4831838208⟩, 29, [], 29⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2866398994 4831838208 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 77766 (mod 131072): B = 2866767634 (mod 4831838208), clock 29, endpoint 25539959 + 43046721 z. -/
def route635 : Chain :=
  ⟨⟨2866767634, 4831838208⟩, 29, [], 29⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2866767634 4831838208 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 77832 (mod 131072): B = 2869200658 (mod 4831838208), clock 29, endpoint 230054708 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨2869200658, 4831838208⟩, 29, [], 29⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2869200658 4831838208 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 77925 (mod 131072): B = 2872629010 (mod 4831838208), clock 29, endpoint 2072966357 + 3486784401 z. -/
def route637 : Chain :=
  ⟨⟨2872629010, 4831838208⟩, 29, [], 29⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2872629010 4831838208 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 78315 (mod 131072): B = 2887005970 (mod 4831838208), clock 29, endpoint 231482351 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨2887005970, 4831838208⟩, 29, [], 29⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2887005970 4831838208 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 78477 (mod 131072): B = 2892977938 (mod 4831838208), clock 29, endpoint 695883563 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨2892977938, 4831838208⟩, 29, [], 29⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2892977938 4831838208 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 78501 (mod 131072): B = 2893862674 (mod 4831838208), clock 29, endpoint 696096380 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨2893862674, 4831838208⟩, 29, [], 29⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2893862674 4831838208 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 78608 (mod 131072): B = 2897807122 (mod 4831838208), clock 29, endpoint 77449466 + 129140163 z. -/
def route641 : Chain :=
  ⟨⟨2897807122, 4831838208⟩, 29, [], 29⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2897807122 4831838208 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 78624 (mod 131072): B = 2898396946 (mod 4831838208), clock 29, endpoint 232395689 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨2898396946, 4831838208⟩, 29, [], 29⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2898396946 4831838208 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 78663 (mod 131072): B = 2899834642 (mod 4831838208), clock 29, endpoint 77503655 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨2899834642, 4831838208⟩, 29, [], 29⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2899834642 4831838208 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 78945 (mod 131072): B = 2910230290 (mod 4831838208), clock 29, endpoint 233344496 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨2910230290, 4831838208⟩, 29, [], 29⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2910230290 4831838208 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 79153 (mod 131072): B = 2917898002 (mod 4831838208), clock 29, endpoint 77986433 + 129140163 z. -/
def route645 : Chain :=
  ⟨⟨2917898002, 4831838208⟩, 29, [], 29⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2917898002 4831838208 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 79165 (mod 131072): B = 2918340370 (mod 4831838208), clock 29, endpoint 2105952902 + 3486784401 z. -/
def route646 : Chain :=
  ⟨⟨2918340370, 4831838208⟩, 29, [], 29⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2918340370 4831838208 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 79365 (mod 131072): B = 2925713170 (mod 4831838208), clock 29, endpoint 703757771 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨2925713170, 4831838208⟩, 29, [], 29⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925713170 4831838208 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 79371 (mod 131072): B = 2925934354 (mod 4831838208), clock 29, endpoint 234603659 + 387420489 z. -/
def route648 : Chain :=
  ⟨⟨2925934354, 4831838208⟩, 29, [], 29⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925934354 4831838208 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 79624 (mod 131072): B = 2935260946 (mod 4831838208), clock 29, endpoint 78450491 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨2935260946, 4831838208⟩, 29, [], 29⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2935260946 4831838208 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 79879 (mod 131072): B = 2944661266 (mod 4831838208), clock 29, endpoint 708315590 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨2944661266, 4831838208⟩, 29, [], 29⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2944661266 4831838208 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 79966 (mod 131072): B = 2947868434 (mod 4831838208), clock 29, endpoint 78787451 + 129140163 z. -/
def route651 : Chain :=
  ⟨⟨2947868434, 4831838208⟩, 29, [], 29⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2947868434 4831838208 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 80022 (mod 131072): B = 2949932818 (mod 4831838208), clock 29, endpoint 236527877 + 387420489 z. -/
def route652 : Chain :=
  ⟨⟨2949932818, 4831838208⟩, 29, [], 29⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2949932818 4831838208 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 80087 (mod 131072): B = 2952328978 (mod 4831838208), clock 29, endpoint 236720000 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨2952328978, 4831838208⟩, 29, [], 29⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2952328978 4831838208 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 80263 (mod 131072): B = 2958817042 (mod 4831838208), clock 29, endpoint 237240218 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨2958817042, 4831838208⟩, 29, [], 29⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2958817042 4831838208 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 80357 (mod 131072): B = 2962282258 (mod 4831838208), clock 29, endpoint 712554185 + 1162261467 z. -/
def route655 : Chain :=
  ⟨⟨2962282258, 4831838208⟩, 29, [], 29⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2962282258 4831838208 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 80359 (mod 131072): B = 2962355986 (mod 4831838208), clock 29, endpoint 79174658 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨2962355986, 4831838208⟩, 29, [], 29⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2962355986 4831838208 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 80418 (mod 131072): B = 2964530962 (mod 4831838208), clock 29, endpoint 79232789 + 129140163 z. -/
def route657 : Chain :=
  ⟨⟨2964530962, 4831838208⟩, 29, [], 29⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2964530962 4831838208 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 80486 (mod 131072): B = 2967037714 (mod 4831838208), clock 29, endpoint 26433263 + 43046721 z. -/
def route658 : Chain :=
  ⟨⟨2967037714, 4831838208⟩, 29, [], 29⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2967037714 4831838208 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 80489 (mod 131072): B = 2967148306 (mod 4831838208), clock 29, endpoint 237908225 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨2967148306, 4831838208⟩, 29, [], 29⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2967148306 4831838208 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 80577 (mod 131072): B = 2970392338 (mod 4831838208), clock 29, endpoint 238168334 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨2970392338, 4831838208⟩, 29, [], 29⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2970392338 4831838208 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 80637 (mod 131072): B = 2972604178 (mod 4831838208), clock 29, endpoint 715037042 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨2972604178, 4831838208⟩, 29, [], 29⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2972604178 4831838208 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 80903 (mod 131072): B = 2982410002 (mod 4831838208), clock 29, endpoint 2152187273 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨2982410002, 4831838208⟩, 29, [], 29⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2982410002 4831838208 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 81046 (mod 131072): B = 2987681554 (mod 4831838208), clock 29, endpoint 26617178 + 43046721 z. -/
def route663 : Chain :=
  ⟨⟨2987681554, 4831838208⟩, 29, [], 29⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2987681554 4831838208 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 81094 (mod 131072): B = 2989451026 (mod 4831838208), clock 29, endpoint 719089427 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨2989451026, 4831838208⟩, 29, [], 29⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989451026 4831838208 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 81096 (mod 131072): B = 2989524754 (mod 4831838208), clock 29, endpoint 79900796 + 129140163 z. -/
def route665 : Chain :=
  ⟨⟨2989524754, 4831838208⟩, 29, [], 29⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2989524754 4831838208 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 81150 (mod 131072): B = 2991515410 (mod 4831838208), clock 29, endpoint 239861999 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨2991515410, 4831838208⟩, 29, [], 29⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991515410 4831838208 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 81164 (mod 131072): B = 2992031506 (mod 4831838208), clock 29, endpoint 26655932 + 43046721 z. -/
def route667 : Chain :=
  ⟨⟨2992031506, 4831838208⟩, 29, [], 29⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2992031506 4831838208 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 81281 (mod 131072): B = 2996344594 (mod 4831838208), clock 29, endpoint 240249206 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨2996344594, 4831838208⟩, 29, [], 29⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2996344594 4831838208 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 81345 (mod 131072): B = 2998703890 (mod 4831838208), clock 29, endpoint 721315127 + 1162261467 z. -/
def route669 : Chain :=
  ⟨⟨2998703890, 4831838208⟩, 29, [], 29⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2998703890 4831838208 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 81602 (mod 131072): B = 3008177938 (mod 4831838208), clock 29, endpoint 241198013 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨3008177938, 4831838208⟩, 29, [], 29⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3008177938 4831838208 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 81660 (mod 131072): B = 3010316050 (mod 4831838208), clock 29, endpoint 80456483 + 129140163 z. -/
def route671 : Chain :=
  ⟨⟨3010316050, 4831838208⟩, 29, [], 29⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3010316050 4831838208 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 81720 (mod 131072): B = 3012527890 (mod 4831838208), clock 29, endpoint 724640384 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨3012527890, 4831838208⟩, 29, [], 29⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3012527890 4831838208 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 81828 (mod 131072): B = 3016509202 (mod 4831838208), clock 29, endpoint 241866020 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨3016509202, 4831838208⟩, 29, [], 29⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3016509202 4831838208 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 81950 (mod 131072): B = 3021006610 (mod 4831838208), clock 29, endpoint 26914070 + 43046721 z. -/
def route674 : Chain :=
  ⟨⟨3021006610, 4831838208⟩, 29, [], 29⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3021006610 4831838208 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 82085 (mod 131072): B = 3025983250 (mod 4831838208), clock 29, endpoint 242625656 + 387420489 z. -/
def route675 : Chain :=
  ⟨⟨3025983250, 4831838208⟩, 29, [], 29⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3025983250 4831838208 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 82114 (mod 131072): B = 3027052306 (mod 4831838208), clock 29, endpoint 80903792 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨3027052306, 4831838208⟩, 29, [], 29⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3027052306 4831838208 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 82224 (mod 131072): B = 3031107346 (mod 4831838208), clock 29, endpoint 729109532 + 1162261467 z. -/
def route677 : Chain :=
  ⟨⟨3031107346, 4831838208⟩, 29, [], 29⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3031107346 4831838208 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 82233 (mod 131072): B = 3031439122 (mod 4831838208), clock 29, endpoint 729189335 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨3031439122, 4831838208⟩, 29, [], 29⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3031439122 4831838208 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 82904 (mod 131072): B = 3056174866 (mod 4831838208), clock 29, endpoint 81682148 + 129140163 z. -/
def route679 : Chain :=
  ⟨⟨3056174866, 4831838208⟩, 29, [], 29⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3056174866 4831838208 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 83103 (mod 131072): B = 3063510802 (mod 4831838208), clock 29, endpoint 245634644 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨3063510802, 4831838208⟩, 29, [], 29⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063510802 4831838208 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 83111 (mod 131072): B = 3063805714 (mod 4831838208), clock 29, endpoint 81886097 + 129140163 z. -/
def route681 : Chain :=
  ⟨⟨3063805714, 4831838208⟩, 29, [], 29⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3063805714 4831838208 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 83317 (mod 131072): B = 3071399698 (mod 4831838208), clock 29, endpoint 246267182 + 387420489 z. -/
def route682 : Chain :=
  ⟨⟨3071399698, 4831838208⟩, 29, [], 29⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3071399698 4831838208 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 83477 (mod 131072): B = 3077297938 (mod 4831838208), clock 29, endpoint 740220320 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨3077297938, 4831838208⟩, 29, [], 29⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3077297938 4831838208 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 83543 (mod 131072): B = 3079730962 (mod 4831838208), clock 29, endpoint 246935189 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨3079730962, 4831838208⟩, 29, [], 29⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079730962 4831838208 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 83561 (mod 131072): B = 3080394514 (mod 4831838208), clock 29, endpoint 740965178 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨3080394514, 4831838208⟩, 29, [], 29⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3080394514 4831838208 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 83749 (mod 131072): B = 3087324946 (mod 4831838208), clock 29, endpoint 6683690153 + 10460353203 z. -/
def route686 : Chain :=
  ⟨⟨3087324946, 4831838208⟩, 29, [], 29⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3087324946 4831838208 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 84271 (mod 131072): B = 3106567954 (mod 4831838208), clock 29, endpoint 249086999 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨3106567954, 4831838208⟩, 29, [], 29⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3106567954 4831838208 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 84326 (mod 131072): B = 3108595474 (mod 4831838208), clock 29, endpoint 27694397 + 43046721 z. -/
def route688 : Chain :=
  ⟨⟨3108595474, 4831838208⟩, 29, [], 29⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108595474 4831838208 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 84412 (mod 131072): B = 3111765778 (mod 4831838208), clock 29, endpoint 83167922 + 129140163 z. -/
def route689 : Chain :=
  ⟨⟨3111765778, 4831838208⟩, 29, [], 29⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3111765778 4831838208 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 84541 (mod 131072): B = 3116521234 (mod 4831838208), clock 29, endpoint 749655182 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨3116521234, 4831838208⟩, 29, [], 29⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3116521234 4831838208 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 84561 (mod 131072): B = 3117258514 (mod 4831838208), clock 29, endpoint 249944177 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨3117258514, 4831838208⟩, 29, [], 29⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3117258514 4831838208 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 84623 (mod 131072): B = 3119544082 (mod 4831838208), clock 29, endpoint 250127435 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨3119544082, 4831838208⟩, 29, [], 29⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3119544082 4831838208 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 84657 (mod 131072): B = 3120797458 (mod 4831838208), clock 29, endpoint 83409311 + 129140163 z. -/
def route693 : Chain :=
  ⟨⟨3120797458, 4831838208⟩, 29, [], 29⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3120797458 4831838208 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 84881 (mod 131072): B = 3129054994 (mod 4831838208), clock 29, endpoint 752670083 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨3129054994, 4831838208⟩, 29, [], 29⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3129054994 4831838208 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 85063 (mod 131072): B = 3135764242 (mod 4831838208), clock 29, endpoint 251427980 + 387420489 z. -/
def route695 : Chain :=
  ⟨⟨3135764242, 4831838208⟩, 29, [], 29⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3135764242 4831838208 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 85109 (mod 131072): B = 3137459986 (mod 4831838208), clock 29, endpoint 83854649 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨3137459986, 4831838208⟩, 29, [], 29⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3137459986 4831838208 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 85239 (mod 131072): B = 3142252306 (mod 4831838208), clock 29, endpoint 251948198 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨3142252306, 4831838208⟩, 29, [], 29⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3142252306 4831838208 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 85314 (mod 131072): B = 3145017106 (mod 4831838208), clock 29, endpoint 756509645 + 1162261467 z. -/
def route698 : Chain :=
  ⟨⟨3145017106, 4831838208⟩, 29, [], 29⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3145017106 4831838208 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 85342 (mod 131072): B = 3146049298 (mod 4831838208), clock 29, endpoint 28028072 + 43046721 z. -/
def route699 : Chain :=
  ⟨⟨3146049298, 4831838208⟩, 29, [], 29⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3146049298 4831838208 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 85560 (mod 131072): B = 3154085650 (mod 4831838208), clock 29, endpoint 252897005 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨3154085650, 4831838208⟩, 29, [], 29⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3154085650 4831838208 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 85572 (mod 131072): B = 3154528018 (mod 4831838208), clock 29, endpoint 252932474 + 387420489 z. -/
def route701 : Chain :=
  ⟨⟨3154528018, 4831838208⟩, 29, [], 29⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3154528018 4831838208 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 85574 (mod 131072): B = 3154601746 (mod 4831838208), clock 29, endpoint 28104266 + 43046721 z. -/
def route702 : Chain :=
  ⟨⟨3154601746, 4831838208⟩, 29, [], 29⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3154601746 4831838208 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 85656 (mod 131072): B = 3157624594 (mod 4831838208), clock 29, endpoint 84393587 + 129140163 z. -/
def route703 : Chain :=
  ⟨⟨3157624594, 4831838208⟩, 29, [], 29⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3157624594 4831838208 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 85672 (mod 131072): B = 3158214418 (mod 4831838208), clock 29, endpoint 2279052470 + 3486784401 z. -/
def route704 : Chain :=
  ⟨⟨3158214418, 4831838208⟩, 29, [], 29⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3158214418 4831838208 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 85716 (mod 131072): B = 3159836434 (mod 4831838208), clock 29, endpoint 760074320 + 1162261467 z. -/
def route705 : Chain :=
  ⟨⟨3159836434, 4831838208⟩, 29, [], 29⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3159836434 4831838208 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 85817 (mod 131072): B = 3163559698 (mod 4831838208), clock 29, endpoint 253656641 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨3163559698, 4831838208⟩, 29, [], 29⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3163559698 4831838208 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 86014 (mod 131072): B = 3170821906 (mod 4831838208), clock 29, endpoint 254238932 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨3170821906, 4831838208⟩, 29, [], 29⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3170821906 4831838208 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 86165 (mod 131072): B = 3176388370 (mod 4831838208), clock 29, endpoint 84895085 + 129140163 z. -/
def route708 : Chain :=
  ⟨⟨3176388370, 4831838208⟩, 29, [], 29⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3176388370 4831838208 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 86295 (mod 131072): B = 3181180690 (mod 4831838208), clock 29, endpoint 255069506 + 387420489 z. -/
def route709 : Chain :=
  ⟨⟨3181180690, 4831838208⟩, 29, [], 29⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181180690 4831838208 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 86332 (mod 131072): B = 3182544658 (mod 4831838208), clock 29, endpoint 765536609 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨3182544658, 4831838208⟩, 29, [], 29⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182544658 4831838208 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 86376 (mod 131072): B = 3184166674 (mod 4831838208), clock 29, endpoint 255308924 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨3184166674, 4831838208⟩, 29, [], 29⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3184166674 4831838208 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 86408 (mod 131072): B = 3185346322 (mod 4831838208), clock 29, endpoint 766210529 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨3185346322, 4831838208⟩, 29, [], 29⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185346322 4831838208 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 86409 (mod 131072): B = 3185383186 (mod 4831838208), clock 29, endpoint 255406466 + 387420489 z. -/
def route713 : Chain :=
  ⟨⟨3185383186, 4831838208⟩, 29, [], 29⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185383186 4831838208 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 86766 (mod 131072): B = 3198543634 (mod 4831838208), clock 29, endpoint 256461680 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨3198543634, 4831838208⟩, 29, [], 29⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3198543634 4831838208 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 87038 (mod 131072): B = 3208570642 (mod 4831838208), clock 29, endpoint 28585073 + 43046721 z. -/
def route715 : Chain :=
  ⟨⟨3208570642, 4831838208⟩, 29, [], 29⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208570642 4831838208 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 87061 (mod 131072): B = 3209418514 (mod 4831838208), clock 29, endpoint 257333636 + 387420489 z. -/
def route716 : Chain :=
  ⟨⟨3209418514, 4831838208⟩, 29, [], 29⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209418514 4831838208 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 87209 (mod 131072): B = 3214874386 (mod 4831838208), clock 29, endpoint 773313275 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨3214874386, 4831838208⟩, 29, [], 29⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3214874386 4831838208 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 87343 (mod 131072): B = 3219814162 (mod 4831838208), clock 29, endpoint 774501500 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨3219814162, 4831838208⟩, 29, [], 29⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3219814162 4831838208 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 87823 (mod 131072): B = 3237508882 (mod 4831838208), clock 29, endpoint 86528648 + 129140163 z. -/
def route719 : Chain :=
  ⟨⟨3237508882, 4831838208⟩, 29, [], 29⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237508882 4831838208 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 87882 (mod 131072): B = 3239683858 (mod 4831838208), clock 29, endpoint 86586779 + 129140163 z. -/
def route720 : Chain :=
  ⟨⟨3239683858, 4831838208⟩, 29, [], 29⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3239683858 4831838208 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 88101 (mod 131072): B = 3247757074 (mod 4831838208), clock 29, endpoint 781222952 + 1162261467 z. -/
def route721 : Chain :=
  ⟨⟨3247757074, 4831838208⟩, 29, [], 29⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3247757074 4831838208 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 88161 (mod 131072): B = 3249968914 (mod 4831838208), clock 29, endpoint 781754996 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨3249968914, 4831838208⟩, 29, [], 29⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3249968914 4831838208 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 88162 (mod 131072): B = 3250005778 (mod 4831838208), clock 29, endpoint 260587955 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨3250005778, 4831838208⟩, 29, [], 29⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3250005778 4831838208 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 88311 (mod 131072): B = 3255498514 (mod 4831838208), clock 29, endpoint 783085097 + 1162261467 z. -/
def route724 : Chain :=
  ⟨⟨3255498514, 4831838208⟩, 29, [], 29⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3255498514 4831838208 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 88334 (mod 131072): B = 3256346386 (mod 4831838208), clock 29, endpoint 87032117 + 129140163 z. -/
def route725 : Chain :=
  ⟨⟨3256346386, 4831838208⟩, 29, [], 29⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3256346386 4831838208 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 88370 (mod 131072): B = 3257673490 (mod 4831838208), clock 29, endpoint 87067586 + 129140163 z. -/
def route726 : Chain :=
  ⟨⟨3257673490, 4831838208⟩, 29, [], 29⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257673490 4831838208 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 88622 (mod 131072): B = 3266963218 (mod 4831838208), clock 29, endpoint 29105291 + 43046721 z. -/
def route727 : Chain :=
  ⟨⟨3266963218, 4831838208⟩, 29, [], 29⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266963218 4831838208 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 89036 (mod 131072): B = 3282224914 (mod 4831838208), clock 29, endpoint 3249029 + 4782969 z. -/
def route728 : Chain :=
  ⟨⟨3282224914, 4831838208⟩, 29, [], 29⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3282224914 4831838208 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 89304 (mod 131072): B = 3292104466 (mod 4831838208), clock 29, endpoint 263963459 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨3292104466, 4831838208⟩, 29, [], 29⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292104466 4831838208 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 89511 (mod 131072): B = 3299735314 (mod 4831838208), clock 29, endpoint 264575306 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨3299735314, 4831838208⟩, 29, [], 29⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3299735314 4831838208 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 89520 (mod 131072): B = 3300067090 (mod 4831838208), clock 29, endpoint 264601910 + 387420489 z. -/
def route731 : Chain :=
  ⟨⟨3300067090, 4831838208⟩, 29, [], 29⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3300067090 4831838208 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 89575 (mod 131072): B = 3302094610 (mod 4831838208), clock 29, endpoint 264764477 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨3302094610, 4831838208⟩, 29, [], 29⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3302094610 4831838208 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 89576 (mod 131072): B = 3302131474 (mod 4831838208), clock 29, endpoint 88255811 + 129140163 z. -/
def route733 : Chain :=
  ⟨⟨3302131474, 4831838208⟩, 29, [], 29⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3302131474 4831838208 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 89614 (mod 131072): B = 3303532306 (mod 4831838208), clock 29, endpoint 88293251 + 129140163 z. -/
def route734 : Chain :=
  ⟨⟨3303532306, 4831838208⟩, 29, [], 29⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3303532306 4831838208 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 89781 (mod 131072): B = 3309688594 (mod 4831838208), clock 29, endpoint 796120103 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨3309688594, 4831838208⟩, 29, [], 29⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309688594 4831838208 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 89813 (mod 131072): B = 3310868242 (mod 4831838208), clock 29, endpoint 265467953 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨3310868242, 4831838208⟩, 29, [], 29⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3310868242 4831838208 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 89897 (mod 131072): B = 3313964818 (mod 4831838208), clock 29, endpoint 88572080 + 129140163 z. -/
def route737 : Chain :=
  ⟨⟨3313964818, 4831838208⟩, 29, [], 29⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3313964818 4831838208 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 90123 (mod 131072): B = 3322296082 (mod 4831838208), clock 29, endpoint 88794749 + 129140163 z. -/
def route738 : Chain :=
  ⟨⟨3322296082, 4831838208⟩, 29, [], 29⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3322296082 4831838208 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 90146 (mod 131072): B = 3323143954 (mod 4831838208), clock 29, endpoint 88817411 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨3323143954, 4831838208⟩, 29, [], 29⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323143954 4831838208 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 90498 (mod 131072): B = 3336120082 (mod 4831838208), clock 29, endpoint 267492665 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨3336120082, 4831838208⟩, 29, [], 29⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3336120082 4831838208 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 90529 (mod 131072): B = 3337262866 (mod 4831838208), clock 29, endpoint 267584294 + 387420489 z. -/
def route741 : Chain :=
  ⟨⟨3337262866, 4831838208⟩, 29, [], 29⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337262866 4831838208 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 90544 (mod 131072): B = 3337815826 (mod 4831838208), clock 29, endpoint 29736515 + 43046721 z. -/
def route742 : Chain :=
  ⟨⟨3337815826, 4831838208⟩, 29, [], 29⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337815826 4831838208 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 90692 (mod 131072): B = 3343271698 (mod 4831838208), clock 29, endpoint 804198260 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨3343271698, 4831838208⟩, 29, [], 29⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3343271698 4831838208 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 90793 (mod 131072): B = 3346994962 (mod 4831838208), clock 29, endpoint 268364621 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨3346994962, 4831838208⟩, 29, [], 29⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346994962 4831838208 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 90876 (mod 131072): B = 3350054674 (mod 4831838208), clock 29, endpoint 268609952 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨3350054674, 4831838208⟩, 29, [], 29⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350054674 4831838208 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 90937 (mod 131072): B = 3352303378 (mod 4831838208), clock 29, endpoint 806370761 + 1162261467 z. -/
def route746 : Chain :=
  ⟨⟨3352303378, 4831838208⟩, 29, [], 29⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3352303378 4831838208 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 91007 (mod 131072): B = 3354883858 (mod 4831838208), clock 29, endpoint 268997159 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨3354883858, 4831838208⟩, 29, [], 29⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354883858 4831838208 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 91273 (mod 131072): B = 3364689682 (mod 4831838208), clock 29, endpoint 269783399 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨3364689682, 4831838208⟩, 29, [], 29⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3364689682 4831838208 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 91424 (mod 131072): B = 3370256146 (mod 4831838208), clock 29, endpoint 90076574 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨3370256146, 4831838208⟩, 29, [], 29⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3370256146 4831838208 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 91553 (mod 131072): B = 3375011602 (mod 4831838208), clock 29, endpoint 811833050 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨3375011602, 4831838208⟩, 29, [], 29⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3375011602 4831838208 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 92101 (mod 131072): B = 3395213074 (mod 4831838208), clock 29, endpoint 816692357 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨3395213074, 4831838208⟩, 29, [], 29⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395213074 4831838208 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 92297 (mod 131072): B = 3402438418 (mod 4831838208), clock 29, endpoint 30312236 + 43046721 z. -/
def route752 : Chain :=
  ⟨⟨3402438418, 4831838208⟩, 29, [], 29⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402438418 4831838208 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 92308 (mod 131072): B = 3402843922 (mod 4831838208), clock 29, endpoint 272842634 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨3402843922, 4831838208⟩, 29, [], 29⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402843922 4831838208 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 92320 (mod 131072): B = 3403286290 (mod 4831838208), clock 29, endpoint 272878103 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨3403286290, 4831838208⟩, 29, [], 29⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3403286290 4831838208 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 92328 (mod 131072): B = 3403581202 (mod 4831838208), clock 29, endpoint 90967250 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨3403581202, 4831838208⟩, 29, [], 29⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3403581202 4831838208 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 92554 (mod 131072): B = 3411912466 (mod 4831838208), clock 29, endpoint 91189919 + 129140163 z. -/
def route756 : Chain :=
  ⟨⟨3411912466, 4831838208⟩, 29, [], 29⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411912466 4831838208 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 92760 (mod 131072): B = 3419506450 (mod 4831838208), clock 29, endpoint 274178648 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨3419506450, 4831838208⟩, 29, [], 29⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3419506450 4831838208 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 92799 (mod 131072): B = 3420944146 (mod 4831838208), clock 29, endpoint 91431308 + 129140163 z. -/
def route758 : Chain :=
  ⟨⟨3420944146, 4831838208⟩, 29, [], 29⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3420944146 4831838208 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 92800 (mod 131072): B = 3420981010 (mod 4831838208), clock 29, endpoint 274296881 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨3420981010, 4831838208⟩, 29, [], 29⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3420981010 4831838208 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 92806 (mod 131072): B = 3421202194 (mod 4831838208), clock 29, endpoint 30479402 + 43046721 z. -/
def route760 : Chain :=
  ⟨⟨3421202194, 4831838208⟩, 29, [], 29⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3421202194 4831838208 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 92853 (mod 131072): B = 3422934802 (mod 4831838208), clock 29, endpoint 2470081817 + 3486784401 z. -/
def route761 : Chain :=
  ⟨⟨3422934802, 4831838208⟩, 29, [], 29⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3422934802 4831838208 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 92967 (mod 131072): B = 3427137298 (mod 4831838208), clock 29, endpoint 274790495 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨3427137298, 4831838208⟩, 29, [], 29⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3427137298 4831838208 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 93080 (mod 131072): B = 3431302930 (mod 4831838208), clock 29, endpoint 825373496 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨3431302930, 4831838208⟩, 29, [], 29⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3431302930 4831838208 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 93258 (mod 131072): B = 3437864722 (mod 4831838208), clock 29, endpoint 30627848 + 43046721 z. -/
def route764 : Chain :=
  ⟨⟨3437864722, 4831838208⟩, 29, [], 29⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3437864722 4831838208 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 93591 (mod 131072): B = 3450140434 (mod 4831838208), clock 29, endpoint 92211635 + 129140163 z. -/
def route765 : Chain :=
  ⟨⟨3450140434, 4831838208⟩, 29, [], 29⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3450140434 4831838208 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 93796 (mod 131072): B = 3457697554 (mod 4831838208), clock 29, endpoint 831722519 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨3457697554, 4831838208⟩, 29, [], 29⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457697554 4831838208 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 93824 (mod 131072): B = 3458729746 (mod 4831838208), clock 29, endpoint 30813734 + 43046721 z. -/
def route767 : Chain :=
  ⟨⟨3458729746, 4831838208⟩, 29, [], 29⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458729746 4831838208 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 93855 (mod 131072): B = 3459872530 (mod 4831838208), clock 29, endpoint 92471744 + 129140163 z. -/
def route768 : Chain :=
  ⟨⟨3459872530, 4831838208⟩, 29, [], 29⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3459872530 4831838208 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 93997 (mod 131072): B = 3465107218 (mod 4831838208), clock 29, endpoint 277834952 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨3465107218, 4831838208⟩, 29, [], 29⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3465107218 4831838208 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 94081 (mod 131072): B = 3468203794 (mod 4831838208), clock 29, endpoint 92694413 + 129140163 z. -/
def route770 : Chain :=
  ⟨⟨3468203794, 4831838208⟩, 29, [], 29⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468203794 4831838208 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 94100 (mod 131072): B = 3468904210 (mod 4831838208), clock 29, endpoint 92713133 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨3468904210, 4831838208⟩, 29, [], 29⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468904210 4831838208 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 94212 (mod 131072): B = 3473032978 (mod 4831838208), clock 29, endpoint 2506234007 + 3486784401 z. -/
def route772 : Chain :=
  ⟨⟨3473032978, 4831838208⟩, 29, [], 29⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3473032978 4831838208 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 94268 (mod 131072): B = 3475097362 (mod 4831838208), clock 29, endpoint 278635970 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨3475097362, 4831838208⟩, 29, [], 29⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475097362 4831838208 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 94325 (mod 131072): B = 3477198610 (mod 4831838208), clock 29, endpoint 278804450 + 387420489 z. -/
def route774 : Chain :=
  ⟨⟨3477198610, 4831838208⟩, 29, [], 29⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477198610 4831838208 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 94456 (mod 131072): B = 3482027794 (mod 4831838208), clock 29, endpoint 279191657 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨3482027794, 4831838208⟩, 29, [], 29⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3482027794 4831838208 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 94497 (mod 131072): B = 3483539218 (mod 4831838208), clock 29, endpoint 93104282 + 129140163 z. -/
def route776 : Chain :=
  ⟨⟨3483539218, 4831838208⟩, 29, [], 29⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483539218 4831838208 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 94513 (mod 131072): B = 3484129042 (mod 4831838208), clock 29, endpoint 279360137 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨3484129042, 4831838208⟩, 29, [], 29⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3484129042 4831838208 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 94673 (mod 131072): B = 3490027282 (mod 4831838208), clock 29, endpoint 839499185 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨3490027282, 4831838208⟩, 29, [], 29⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3490027282 4831838208 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 94813 (mod 131072): B = 3495188242 (mod 4831838208), clock 29, endpoint 2522221841 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨3495188242, 4831838208⟩, 29, [], 29⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3495188242 4831838208 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 94983 (mod 131072): B = 3501455122 (mod 4831838208), clock 29, endpoint 842248064 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨3501455122, 4831838208⟩, 29, [], 29⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3501455122 4831838208 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 95115 (mod 131072): B = 3506321170 (mod 4831838208), clock 29, endpoint 2530255664 + 3486784401 z. -/
def route781 : Chain :=
  ⟨⟨3506321170, 4831838208⟩, 29, [], 29⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3506321170 4831838208 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 95120 (mod 131072): B = 3506505490 (mod 4831838208), clock 29, endpoint 93718100 + 129140163 z. -/
def route782 : Chain :=
  ⟨⟨3506505490, 4831838208⟩, 29, [], 29⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3506505490 4831838208 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 95159 (mod 131072): B = 3507943186 (mod 4831838208), clock 29, endpoint 843808718 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨3507943186, 4831838208⟩, 29, [], 29⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3507943186 4831838208 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 95191 (mod 131072): B = 3509122834 (mod 4831838208), clock 29, endpoint 281364158 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨3509122834, 4831838208⟩, 29, [], 29⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3509122834 4831838208 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 95285 (mod 131072): B = 3512588050 (mod 4831838208), clock 29, endpoint 844926005 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨3512588050, 4831838208⟩, 29, [], 29⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512588050 4831838208 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 95457 (mod 131072): B = 3518928658 (mod 4831838208), clock 29, endpoint 282150398 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨3518928658, 4831838208⟩, 29, [], 29⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3518928658 4831838208 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 95474 (mod 131072): B = 3519555346 (mod 4831838208), clock 29, endpoint 282200645 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨3519555346, 4831838208⟩, 29, [], 29⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519555346 4831838208 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 95492 (mod 131072): B = 3520218898 (mod 4831838208), clock 29, endpoint 846761546 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨3520218898, 4831838208⟩, 29, [], 29⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520218898 4831838208 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 95819 (mod 131072): B = 3532273426 (mod 4831838208), clock 29, endpoint 283220390 + 387420489 z. -/
def route789 : Chain :=
  ⟨⟨3532273426, 4831838208⟩, 29, [], 29⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532273426 4831838208 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 95964 (mod 131072): B = 3537618706 (mod 4831838208), clock 29, endpoint 2552840813 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨3537618706, 4831838208⟩, 29, [], 29⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3537618706 4831838208 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 96221 (mod 131072): B = 3547092754 (mod 4831838208), clock 29, endpoint 284408615 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨3547092754, 4831838208⟩, 29, [], 29⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547092754 4831838208 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 96305 (mod 131072): B = 3550189330 (mod 4831838208), clock 29, endpoint 94885634 + 129140163 z. -/
def route792 : Chain :=
  ⟨⟨3550189330, 4831838208⟩, 29, [], 29⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3550189330 4831838208 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 96481 (mod 131072): B = 3556677394 (mod 4831838208), clock 29, endpoint 31686347 + 43046721 z. -/
def route793 : Chain :=
  ⟨⟨3556677394, 4831838208⟩, 29, [], 29⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556677394 4831838208 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 96485 (mod 131072): B = 3556824850 (mod 4831838208), clock 29, endpoint 285188942 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨3556824850, 4831838208⟩, 29, [], 29⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556824850 4831838208 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 96868 (mod 131072): B = 3570943762 (mod 4831838208), clock 29, endpoint 2576889065 + 3486784401 z. -/
def route795 : Chain :=
  ⟨⟨3570943762, 4831838208⟩, 29, [], 29⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3570943762 4831838208 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 97039 (mod 131072): B = 3577247506 (mod 4831838208), clock 29, endpoint 286826447 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨3577247506, 4831838208⟩, 29, [], 29⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3577247506 4831838208 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 97104 (mod 131072): B = 3579643666 (mod 4831838208), clock 29, endpoint 31890953 + 43046721 z. -/
def route797 : Chain :=
  ⟨⟨3579643666, 4831838208⟩, 29, [], 29⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3579643666 4831838208 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 97158 (mod 131072): B = 3581634322 (mod 4831838208), clock 29, endpoint 95726063 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨3581634322, 4831838208⟩, 29, [], 29⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3581634322 4831838208 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 97268 (mod 131072): B = 3585689362 (mod 4831838208), clock 29, endpoint 95834441 + 129140163 z. -/
def route799 : Chain :=
  ⟨⟨3585689362, 4831838208⟩, 29, [], 29⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585689362 4831838208 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 97292 (mod 131072): B = 3586574098 (mod 4831838208), clock 29, endpoint 10650899 + 14348907 z. -/
def route800 : Chain :=
  ⟨⟨3586574098, 4831838208⟩, 29, [], 29⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586574098 4831838208 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 97361 (mod 131072): B = 3589117714 (mod 4831838208), clock 29, endpoint 95926070 + 129140163 z. -/
def route801 : Chain :=
  ⟨⟨3589117714, 4831838208⟩, 29, [], 29⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3589117714 4831838208 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 97378 (mod 131072): B = 3589744402 (mod 4831838208), clock 29, endpoint 863485373 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨3589744402, 4831838208⟩, 29, [], 29⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3589744402 4831838208 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 97528 (mod 131072): B = 3595274002 (mod 4831838208), clock 29, endpoint 864815474 + 1162261467 z. -/
def route803 : Chain :=
  ⟨⟨3595274002, 4831838208⟩, 29, [], 29⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3595274002 4831838208 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 97782 (mod 131072): B = 3604637458 (mod 4831838208), clock 29, endpoint 32113622 + 43046721 z. -/
def route804 : Chain :=
  ⟨⟨3604637458, 4831838208⟩, 29, [], 29⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3604637458 4831838208 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 97836 (mod 131072): B = 3606628114 (mod 4831838208), clock 29, endpoint 96394070 + 129140163 z. -/
def route805 : Chain :=
  ⟨⟨3606628114, 4831838208⟩, 29, [], 29⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3606628114 4831838208 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 98257 (mod 131072): B = 3622147858 (mod 4831838208), clock 29, endpoint 290426591 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨3622147858, 4831838208⟩, 29, [], 29⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3622147858 4831838208 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 98471 (mod 131072): B = 3630036754 (mod 4831838208), clock 29, endpoint 291059129 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨3630036754, 4831838208⟩, 29, [], 29⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630036754 4831838208 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 98539 (mod 131072): B = 3632543506 (mod 4831838208), clock 29, endpoint 873780365 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨3632543506, 4831838208⟩, 29, [], 29⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3632543506 4831838208 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 98728 (mod 131072): B = 3639510802 (mod 4831838208), clock 29, endpoint 291818765 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨3639510802, 4831838208⟩, 29, [], 29⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3639510802 4831838208 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 98772 (mod 131072): B = 3641132818 (mod 4831838208), clock 29, endpoint 875846459 + 1162261467 z. -/
def route810 : Chain :=
  ⟨⟨3641132818, 4831838208⟩, 29, [], 29⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641132818 4831838208 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 98792 (mod 131072): B = 3641870098 (mod 4831838208), clock 29, endpoint 292007936 + 387420489 z. -/
def route811 : Chain :=
  ⟨⟨3641870098, 4831838208⟩, 29, [], 29⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641870098 4831838208 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 98831 (mod 131072): B = 3643307794 (mod 4831838208), clock 29, endpoint 97374404 + 129140163 z. -/
def route812 : Chain :=
  ⟨⟨3643307794, 4831838208⟩, 29, [], 29⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643307794 4831838208 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 98847 (mod 131072): B = 3643897618 (mod 4831838208), clock 29, endpoint 2629534529 + 3486784401 z. -/
def route813 : Chain :=
  ⟨⟨3643897618, 4831838208⟩, 29, [], 29⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643897618 4831838208 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 99019 (mod 131072): B = 3650238226 (mod 4831838208), clock 29, endpoint 97559633 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨3650238226, 4831838208⟩, 29, [], 29⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3650238226 4831838208 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 99195 (mod 131072): B = 3656726290 (mod 4831838208), clock 29, endpoint 32577680 + 43046721 z. -/
def route815 : Chain :=
  ⟨⟨3656726290, 4831838208⟩, 29, [], 29⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3656726290 4831838208 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 99218 (mod 131072): B = 3657574162 (mod 4831838208), clock 29, endpoint 293267099 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨3657574162, 4831838208⟩, 29, [], 29⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3657574162 4831838208 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 99463 (mod 131072): B = 3666605842 (mod 4831838208), clock 29, endpoint 293991266 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨3666605842, 4831838208⟩, 29, [], 29⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666605842 4831838208 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 99530 (mod 131072): B = 3669075730 (mod 4831838208), clock 29, endpoint 98063102 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨3669075730, 4831838208⟩, 29, [], 29⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3669075730 4831838208 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 99551 (mod 131072): B = 3669849874 (mod 4831838208), clock 29, endpoint 294251375 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨3669849874, 4831838208⟩, 29, [], 29⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3669849874 4831838208 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 99563 (mod 131072): B = 3670292242 (mod 4831838208), clock 29, endpoint 2648581598 + 3486784401 z. -/
def route820 : Chain :=
  ⟨⟨3670292242, 4831838208⟩, 29, [], 29⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3670292242 4831838208 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 99565 (mod 131072): B = 3670365970 (mod 4831838208), clock 29, endpoint 882878267 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨3670365970, 4831838208⟩, 29, [], 29⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3670365970 4831838208 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 99566 (mod 131072): B = 3670402834 (mod 4831838208), clock 29, endpoint 98098571 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨3670402834, 4831838208⟩, 29, [], 29⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3670402834 4831838208 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 99772 (mod 131072): B = 3677996818 (mod 4831838208), clock 29, endpoint 294904604 + 387420489 z. -/
def route823 : Chain :=
  ⟨⟨3677996818, 4831838208⟩, 29, [], 29⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677996818 4831838208 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 100038 (mod 131072): B = 3687802642 (mod 4831838208), clock 29, endpoint 295690844 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨3687802642, 4831838208⟩, 29, [], 29⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3687802642 4831838208 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 100132 (mod 131072): B = 3691267858 (mod 4831838208), clock 29, endpoint 98656229 + 129140163 z. -/
def route825 : Chain :=
  ⟨⟨3691267858, 4831838208⟩, 29, [], 29⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691267858 4831838208 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 100167 (mod 131072): B = 3692558098 (mod 4831838208), clock 29, endpoint 296072138 + 387420489 z. -/
def route826 : Chain :=
  ⟨⟨3692558098, 4831838208⟩, 29, [], 29⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3692558098 4831838208 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 100438 (mod 131072): B = 3702548242 (mod 4831838208), clock 29, endpoint 98957720 + 129140163 z. -/
def route827 : Chain :=
  ⟨⟨3702548242, 4831838208⟩, 29, [], 29⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3702548242 4831838208 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 100496 (mod 131072): B = 3704686354 (mod 4831838208), clock 29, endpoint 33004955 + 43046721 z. -/
def route828 : Chain :=
  ⟨⟨3704686354, 4831838208⟩, 29, [], 29⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704686354 4831838208 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 100810 (mod 131072): B = 3716261650 (mod 4831838208), clock 29, endpoint 99324236 + 129140163 z. -/
def route829 : Chain :=
  ⟨⟨3716261650, 4831838208⟩, 29, [], 29⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716261650 4831838208 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 100977 (mod 131072): B = 3722417938 (mod 4831838208), clock 29, endpoint 895398968 + 1162261467 z. -/
def route830 : Chain :=
  ⟨⟨3722417938, 4831838208⟩, 29, [], 29⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722417938 4831838208 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 100996 (mod 131072): B = 3723118354 (mod 4831838208), clock 29, endpoint 895567448 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨3723118354, 4831838208⟩, 29, [], 29⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723118354 4831838208 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 101009 (mod 131072): B = 3723597586 (mod 4831838208), clock 29, endpoint 298560908 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨3723597586, 4831838208⟩, 29, [], 29⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3723597586 4831838208 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 101062 (mod 131072): B = 3725551378 (mod 4831838208), clock 29, endpoint 33190841 + 43046721 z. -/
def route833 : Chain :=
  ⟨⟨3725551378, 4831838208⟩, 29, [], 29⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3725551378 4831838208 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 101185 (mod 131072): B = 3730085650 (mod 4831838208), clock 29, endpoint 299081126 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨3730085650, 4831838208⟩, 29, [], 29⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3730085650 4831838208 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 101197 (mod 131072): B = 3730528018 (mod 4831838208), clock 29, endpoint 299116595 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨3730528018, 4831838208⟩, 29, [], 29⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3730528018 4831838208 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 101319 (mod 131072): B = 3735025426 (mod 4831838208), clock 29, endpoint 99825734 + 129140163 z. -/
def route836 : Chain :=
  ⟨⟨3735025426, 4831838208⟩, 29, [], 29⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3735025426 4831838208 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 101341 (mod 131072): B = 3735836434 (mod 4831838208), clock 29, endpoint 898626683 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨3735836434, 4831838208⟩, 29, [], 29⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3735836434 4831838208 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 101564 (mod 131072): B = 3744057106 (mod 4831838208), clock 29, endpoint 100067123 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨3744057106, 4831838208⟩, 29, [], 29⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744057106 4831838208 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 101632 (mod 131072): B = 3746563858 (mod 4831838208), clock 29, endpoint 33378041 + 43046721 z. -/
def route839 : Chain :=
  ⟨⟨3746563858, 4831838208⟩, 29, [], 29⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3746563858 4831838208 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 101764 (mod 131072): B = 3751429906 (mod 4831838208), clock 29, endpoint 2707132718 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨3751429906, 4831838208⟩, 29, [], 29⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3751429906 4831838208 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 101771 (mod 131072): B = 3751687954 (mod 4831838208), clock 29, endpoint 100271072 + 129140163 z. -/
def route841 : Chain :=
  ⟨⟨3751687954, 4831838208⟩, 29, [], 29⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3751687954 4831838208 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 101789 (mod 131072): B = 3752351506 (mod 4831838208), clock 29, endpoint 902599256 + 1162261467 z. -/
def route842 : Chain :=
  ⟨⟨3752351506, 4831838208⟩, 29, [], 29⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3752351506 4831838208 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 101844 (mod 131072): B = 3754379026 (mod 4831838208), clock 29, endpoint 2709260885 + 3486784401 z. -/
def route843 : Chain :=
  ⟨⟨3754379026, 4831838208⟩, 29, [], 29⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3754379026 4831838208 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 101970 (mod 131072): B = 3759023890 (mod 4831838208), clock 29, endpoint 301401416 + 387420489 z. -/
def route844 : Chain :=
  ⟨⟨3759023890, 4831838208⟩, 29, [], 29⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759023890 4831838208 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 102015 (mod 131072): B = 3760682770 (mod 4831838208), clock 29, endpoint 301534427 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨3760682770, 4831838208⟩, 29, [], 29⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3760682770 4831838208 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 102072 (mod 131072): B = 3762784018 (mod 4831838208), clock 29, endpoint 301702907 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨3762784018, 4831838208⟩, 29, [], 29⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3762784018 4831838208 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 102184 (mod 131072): B = 3766912786 (mod 4831838208), clock 29, endpoint 302033954 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨3766912786, 4831838208⟩, 29, [], 29⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3766912786 4831838208 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 102751 (mod 131072): B = 3787814674 (mod 4831838208), clock 29, endpoint 101236628 + 129140163 z. -/
def route848 : Chain :=
  ⟨⟨3787814674, 4831838208⟩, 29, [], 29⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3787814674 4831838208 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 103298 (mod 131072): B = 3807979282 (mod 4831838208), clock 29, endpoint 101775566 + 129140163 z. -/
def route849 : Chain :=
  ⟨⟨3807979282, 4831838208⟩, 29, [], 29⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3807979282 4831838208 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 103316 (mod 131072): B = 3808642834 (mod 4831838208), clock 29, endpoint 305379902 + 387420489 z. -/
def route850 : Chain :=
  ⟨⟨3808642834, 4831838208⟩, 29, [], 29⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3808642834 4831838208 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 103664 (mod 131072): B = 3821471506 (mod 4831838208), clock 29, endpoint 34045391 + 43046721 z. -/
def route851 : Chain :=
  ⟨⟨3821471506, 4831838208⟩, 29, [], 29⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3821471506 4831838208 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 103685 (mod 131072): B = 3822245650 (mod 4831838208), clock 29, endpoint 306470585 + 387420489 z. -/
def route852 : Chain :=
  ⟨⟨3822245650, 4831838208⟩, 29, [], 29⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3822245650 4831838208 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 103785 (mod 131072): B = 3825932050 (mod 4831838208), clock 29, endpoint 2760895469 + 3486784401 z. -/
def route853 : Chain :=
  ⟨⟨3825932050, 4831838208⟩, 29, [], 29⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3825932050 4831838208 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 103880 (mod 131072): B = 3829434130 (mod 4831838208), clock 29, endpoint 2763422669 + 3486784401 z. -/
def route854 : Chain :=
  ⟨⟨3829434130, 4831838208⟩, 29, [], 29⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3829434130 4831838208 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 104049 (mod 131072): B = 3835664146 (mod 4831838208), clock 29, endpoint 2767918412 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨3835664146, 4831838208⟩, 29, [], 29⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3835664146 4831838208 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 104052 (mod 131072): B = 3835774738 (mod 4831838208), clock 29, endpoint 102518453 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨3835774738, 4831838208⟩, 29, [], 29⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3835774738 4831838208 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 104116 (mod 131072): B = 3838134034 (mod 4831838208), clock 29, endpoint 34193837 + 43046721 z. -/
def route857 : Chain :=
  ⟨⟨3838134034, 4831838208⟩, 29, [], 29⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3838134034 4831838208 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 104342 (mod 131072): B = 3846465298 (mod 4831838208), clock 29, endpoint 34268060 + 43046721 z. -/
def route858 : Chain :=
  ⟨⟨3846465298, 4831838208⟩, 29, [], 29⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3846465298 4831838208 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 104376 (mod 131072): B = 3847718674 (mod 4831838208), clock 29, endpoint 925539095 + 1162261467 z. -/
def route859 : Chain :=
  ⟨⟨3847718674, 4831838208⟩, 29, [], 29⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3847718674 4831838208 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 104408 (mod 131072): B = 3848898322 (mod 4831838208), clock 29, endpoint 308607617 + 387420489 z. -/
def route860 : Chain :=
  ⟨⟨3848898322, 4831838208⟩, 29, [], 29⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3848898322 4831838208 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 104583 (mod 131072): B = 3855349522 (mod 4831838208), clock 29, endpoint 927374636 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨3855349522, 4831838208⟩, 29, [], 29⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3855349522 4831838208 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 104674 (mod 131072): B = 3858704146 (mod 4831838208), clock 29, endpoint 309393857 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨3858704146, 4831838208⟩, 29, [], 29⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3858704146 4831838208 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 104789 (mod 131072): B = 3862943506 (mod 4831838208), clock 29, endpoint 103244591 + 129140163 z. -/
def route863 : Chain :=
  ⟨⟨3862943506, 4831838208⟩, 29, [], 29⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862943506 4831838208 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 104958 (mod 131072): B = 3869173522 (mod 4831838208), clock 29, endpoint 103411100 + 129140163 z. -/
def route864 : Chain :=
  ⟨⟨3869173522, 4831838208⟩, 29, [], 29⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869173522 4831838208 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 105444 (mod 131072): B = 3887089426 (mod 4831838208), clock 29, endpoint 935009426 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨3887089426, 4831838208⟩, 29, [], 29⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887089426 4831838208 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 105503 (mod 131072): B = 3889264402 (mod 4831838208), clock 29, endpoint 103948067 + 129140163 z. -/
def route866 : Chain :=
  ⟨⟨3889264402, 4831838208⟩, 29, [], 29⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3889264402 4831838208 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 105521 (mod 131072): B = 3889927954 (mod 4831838208), clock 29, endpoint 311897405 + 387420489 z. -/
def route867 : Chain :=
  ⟨⟨3889927954, 4831838208⟩, 29, [], 29⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3889927954 4831838208 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 105698 (mod 131072): B = 3896452882 (mod 4831838208), clock 29, endpoint 34713398 + 43046721 z. -/
def route868 : Chain :=
  ⟨⟨3896452882, 4831838208⟩, 29, [], 29⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3896452882 4831838208 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 105721 (mod 131072): B = 3897300754 (mod 4831838208), clock 29, endpoint 312488561 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨3897300754, 4831838208⟩, 29, [], 29⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3897300754 4831838208 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 105966 (mod 131072): B = 3906332434 (mod 4831838208), clock 29, endpoint 313212728 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨3906332434, 4831838208⟩, 29, [], 29⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3906332434 4831838208 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 106069 (mod 131072): B = 3910129426 (mod 4831838208), clock 29, endpoint 104505725 + 129140163 z. -/
def route871 : Chain :=
  ⟨⟨3910129426, 4831838208⟩, 29, [], 29⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3910129426 4831838208 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 106352 (mod 131072): B = 3920561938 (mod 4831838208), clock 29, endpoint 104784554 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨3920561938, 4831838208⟩, 29, [], 29⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3920561938 4831838208 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 106481 (mod 131072): B = 3925317394 (mod 4831838208), clock 29, endpoint 944204870 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨3925317394, 4831838208⟩, 29, [], 29⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925317394 4831838208 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 106485 (mod 131072): B = 3925464850 (mod 4831838208), clock 29, endpoint 104915594 + 129140163 z. -/
def route874 : Chain :=
  ⟨⟨3925464850, 4831838208⟩, 29, [], 29⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925464850 4831838208 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 106670 (mod 131072): B = 3932284690 (mod 4831838208), clock 29, endpoint 315293600 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨3932284690, 4831838208⟩, 29, [], 29⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3932284690 4831838208 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 106768 (mod 131072): B = 3935897362 (mod 4831838208), clock 29, endpoint 105194423 + 129140163 z. -/
def route876 : Chain :=
  ⟨⟨3935897362, 4831838208⟩, 29, [], 29⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3935897362 4831838208 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 106843 (mod 131072): B = 3938662162 (mod 4831838208), clock 29, endpoint 315804950 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨3938662162, 4831838208⟩, 29, [], 29⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3938662162 4831838208 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 106927 (mod 131072): B = 3941758738 (mod 4831838208), clock 29, endpoint 316053236 + 387420489 z. -/
def route878 : Chain :=
  ⟨⟨3941758738, 4831838208⟩, 29, [], 29⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3941758738 4831838208 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 106953 (mod 131072): B = 3942717202 (mod 4831838208), clock 29, endpoint 316130087 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨3942717202, 4831838208⟩, 29, [], 29⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3942717202 4831838208 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 106990 (mod 131072): B = 3944081170 (mod 4831838208), clock 29, endpoint 948718352 + 1162261467 z. -/
def route880 : Chain :=
  ⟨⟨3944081170, 4831838208⟩, 29, [], 29⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944081170 4831838208 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 107056 (mod 131072): B = 3946514194 (mod 4831838208), clock 29, endpoint 35159393 + 43046721 z. -/
def route881 : Chain :=
  ⟨⟨3946514194, 4831838208⟩, 29, [], 29⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3946514194 4831838208 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 107274 (mod 131072): B = 3954550546 (mod 4831838208), clock 29, endpoint 317078894 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨3954550546, 4831838208⟩, 29, [], 29⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3954550546 4831838208 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 107275 (mod 131072): B = 3954587410 (mod 4831838208), clock 29, endpoint 105693950 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨3954587410, 4831838208⟩, 29, [], 29⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3954587410 4831838208 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 107444 (mod 131072): B = 3960817426 (mod 4831838208), clock 29, endpoint 952744133 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨3960817426, 4831838208⟩, 29, [], 29⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3960817426 4831838208 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 107688 (mod 131072): B = 3969812242 (mod 4831838208), clock 29, endpoint 318302588 + 387420489 z. -/
def route885 : Chain :=
  ⟨⟨3969812242, 4831838208⟩, 29, [], 29⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3969812242 4831838208 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 107695 (mod 131072): B = 3970070290 (mod 4831838208), clock 29, endpoint 954969833 + 1162261467 z. -/
def route886 : Chain :=
  ⟨⟨3970070290, 4831838208⟩, 29, [], 29⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3970070290 4831838208 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 107822 (mod 131072): B = 3974752018 (mod 4831838208), clock 29, endpoint 106232888 + 129140163 z. -/
def route887 : Chain :=
  ⟨⟨3974752018, 4831838208⟩, 29, [], 29⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3974752018 4831838208 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 108048 (mod 131072): B = 3983083282 (mod 4831838208), clock 29, endpoint 106455557 + 129140163 z. -/
def route888 : Chain :=
  ⟨⟨3983083282, 4831838208⟩, 29, [], 29⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3983083282 4831838208 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 108171 (mod 131072): B = 3987617554 (mod 4831838208), clock 29, endpoint 319730231 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨3987617554, 4831838208⟩, 29, [], 29⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3987617554 4831838208 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 108235 (mod 131072): B = 3989976850 (mod 4831838208), clock 29, endpoint 319919402 + 387420489 z. -/
def route890 : Chain :=
  ⟨⟨3989976850, 4831838208⟩, 29, [], 29⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989976850 4831838208 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 108300 (mod 131072): B = 3992373010 (mod 4831838208), clock 29, endpoint 35567948 + 43046721 z. -/
def route891 : Chain :=
  ⟨⟨3992373010, 4831838208⟩, 29, [], 29⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3992373010 4831838208 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 108464 (mod 131072): B = 3998418706 (mod 4831838208), clock 29, endpoint 106865426 + 129140163 z. -/
def route892 : Chain :=
  ⟨⟨3998418706, 4831838208⟩, 29, [], 29⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3998418706 4831838208 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 108473 (mod 131072): B = 3998750482 (mod 4831838208), clock 29, endpoint 320622878 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨3998750482, 4831838208⟩, 29, [], 29⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3998750482 4831838208 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 108805 (mod 131072): B = 4010989330 (mod 4831838208), clock 29, endpoint 964812593 + 1162261467 z. -/
def route894 : Chain :=
  ⟨⟨4010989330, 4831838208⟩, 29, [], 29⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4010989330 4831838208 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 108893 (mod 131072): B = 4014233362 (mod 4831838208), clock 29, endpoint 965592920 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨4014233362, 4831838208⟩, 29, [], 29⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014233362 4831838208 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 109252 (mod 131072): B = 4027467538 (mod 4831838208), clock 29, endpoint 968776301 + 1162261467 z. -/
def route896 : Chain :=
  ⟨⟨4027467538, 4831838208⟩, 29, [], 29⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027467538 4831838208 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 109253 (mod 131072): B = 4027504402 (mod 4831838208), clock 29, endpoint 968785166 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨4027504402, 4831838208⟩, 29, [], 29⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4027504402 4831838208 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 109341 (mod 131072): B = 4030748434 (mod 4831838208), clock 29, endpoint 969565493 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨4030748434, 4831838208⟩, 29, [], 29⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4030748434 4831838208 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 109478 (mod 131072): B = 4035798802 (mod 4831838208), clock 29, endpoint 8737022900 + 10460353203 z. -/
def route899 : Chain :=
  ⟨⟨4035798802, 4831838208⟩, 29, [], 29⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4035798802 4831838208 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 109911 (mod 131072): B = 4051760914 (mod 4831838208), clock 29, endpoint 974619884 + 1162261467 z. -/
def route900 : Chain :=
  ⟨⟨4051760914, 4831838208⟩, 29, [], 29⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4051760914 4831838208 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 110027 (mod 131072): B = 4056037138 (mod 4831838208), clock 29, endpoint 108405389 + 129140163 z. -/
def route901 : Chain :=
  ⟨⟨4056037138, 4831838208⟩, 29, [], 29⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4056037138 4831838208 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 110048 (mod 131072): B = 4056811282 (mod 4831838208), clock 29, endpoint 108426080 + 129140163 z. -/
def route902 : Chain :=
  ⟨⟨4056811282, 4831838208⟩, 29, [], 29⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4056811282 4831838208 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 110402 (mod 131072): B = 4069861138 (mod 4831838208), clock 29, endpoint 326324585 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨4069861138, 4831838208⟩, 29, [], 29⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4069861138 4831838208 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 110726 (mod 131072): B = 4081805074 (mod 4831838208), clock 29, endpoint 109094087 + 129140163 z. -/
def route904 : Chain :=
  ⟨⟨4081805074, 4831838208⟩, 29, [], 29⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4081805074 4831838208 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 110780 (mod 131072): B = 4083795730 (mod 4831838208), clock 29, endpoint 327441872 + 387420489 z. -/
def route905 : Chain :=
  ⟨⟨4083795730, 4831838208⟩, 29, [], 29⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083795730 4831838208 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 110931 (mod 131072): B = 4089362194 (mod 4831838208), clock 29, endpoint 109296065 + 129140163 z. -/
def route906 : Chain :=
  ⟨⟨4089362194, 4831838208⟩, 29, [], 29⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4089362194 4831838208 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 111007 (mod 131072): B = 4092163858 (mod 4831838208), clock 29, endpoint 109370945 + 129140163 z. -/
def route907 : Chain :=
  ⟨⟨4092163858, 4831838208⟩, 29, [], 29⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4092163858 4831838208 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 111137 (mod 131072): B = 4096956178 (mod 4831838208), clock 29, endpoint 328497086 + 387420489 z. -/
def route908 : Chain :=
  ⟨⟨4096956178, 4831838208⟩, 29, [], 29⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4096956178 4831838208 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 111149 (mod 131072): B = 4097398546 (mod 4831838208), clock 29, endpoint 328532555 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨4097398546, 4831838208⟩, 29, [], 29⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4097398546 4831838208 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 111328 (mod 131072): B = 4103997202 (mod 4831838208), clock 29, endpoint 109687214 + 129140163 z. -/
def route910 : Chain :=
  ⟨⟨4103997202, 4831838208⟩, 29, [], 29⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4103997202 4831838208 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 111413 (mod 131072): B = 4107130642 (mod 4831838208), clock 29, endpoint 329312882 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨4107130642, 4831838208⟩, 29, [], 29⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107130642 4831838208 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 111744 (mod 131072): B = 4119332626 (mod 4831838208), clock 29, endpoint 110097083 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨4119332626, 4831838208⟩, 29, [], 29⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4119332626 4831838208 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 111903 (mod 131072): B = 4125194002 (mod 4831838208), clock 29, endpoint 330761216 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨4125194002, 4831838208⟩, 29, [], 29⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4125194002 4831838208 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 111967 (mod 131072): B = 4127553298 (mod 4831838208), clock 29, endpoint 330950387 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨4127553298, 4831838208⟩, 29, [], 29⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4127553298 4831838208 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 112361 (mod 131072): B = 4142077714 (mod 4831838208), clock 29, endpoint 8967104048 + 10460353203 z. -/
def route915 : Chain :=
  ⟨⟨4142077714, 4831838208⟩, 29, [], 29⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4142077714 4831838208 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 112760 (mod 131072): B = 4156786450 (mod 4831838208), clock 29, endpoint 111098108 + 129140163 z. -/
def route916 : Chain :=
  ⟨⟨4156786450, 4831838208⟩, 29, [], 29⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4156786450 4831838208 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 112852 (mod 131072): B = 4160177938 (mod 4831838208), clock 29, endpoint 333566255 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨4160177938, 4831838208⟩, 29, [], 29⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4160177938 4831838208 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 112990 (mod 131072): B = 4165265170 (mod 4831838208), clock 29, endpoint 111324719 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨4165265170, 4831838208⟩, 29, [], 29⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4165265170 4831838208 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 112993 (mod 131072): B = 4165375762 (mod 4831838208), clock 29, endpoint 37109225 + 43046721 z. -/
def route919 : Chain :=
  ⟨⟨4165375762, 4831838208⟩, 29, [], 29⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4165375762 4831838208 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 113268 (mod 131072): B = 4175513362 (mod 4831838208), clock 29, endpoint 334795862 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨4175513362, 4831838208⟩, 29, [], 29⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4175513362 4831838208 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 113637 (mod 131072): B = 4189116178 (mod 4831838208), clock 29, endpoint 335886545 + 387420489 z. -/
def route921 : Chain :=
  ⟨⟨4189116178, 4831838208⟩, 29, [], 29⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189116178 4831838208 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 113643 (mod 131072): B = 4189337362 (mod 4831838208), clock 29, endpoint 1007712839 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨4189337362, 4831838208⟩, 29, [], 29⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4189337362 4831838208 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 113759 (mod 131072): B = 4193613586 (mod 4831838208), clock 29, endpoint 112082384 + 129140163 z. -/
def route923 : Chain :=
  ⟨⟨4193613586, 4831838208⟩, 29, [], 29⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4193613586 4831838208 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 114268 (mod 131072): B = 4212377362 (mod 4831838208), clock 29, endpoint 112583882 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨4212377362, 4831838208⟩, 29, [], 29⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4212377362 4831838208 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 114317 (mod 131072): B = 4214183698 (mod 4831838208), clock 29, endpoint 1013689433 + 1162261467 z. -/
def route925 : Chain :=
  ⟨⟨4214183698, 4831838208⟩, 29, [], 29⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4214183698 4831838208 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 114391 (mod 131072): B = 4216911634 (mod 4831838208), clock 29, endpoint 338115206 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨4216911634, 4831838208⟩, 29, [], 29⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4216911634 4831838208 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 114395 (mod 131072): B = 4217059090 (mod 4831838208), clock 29, endpoint 338127029 + 387420489 z. -/
def route927 : Chain :=
  ⟨⟨4217059090, 4831838208⟩, 29, [], 29⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217059090 4831838208 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 114398 (mod 131072): B = 4217169682 (mod 4831838208), clock 29, endpoint 3043223075 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨4217169682, 4831838208⟩, 29, [], 29⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217169682 4831838208 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 114401 (mod 131072): B = 4217280274 (mod 4831838208), clock 29, endpoint 112714922 + 129140163 z. -/
def route929 : Chain :=
  ⟨⟨4217280274, 4831838208⟩, 29, [], 29⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4217280274 4831838208 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 114629 (mod 131072): B = 4225685266 (mod 4831838208), clock 29, endpoint 3049368140 + 3486784401 z. -/
def route930 : Chain :=
  ⟨⟨4225685266, 4831838208⟩, 29, [], 29⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4225685266 4831838208 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 114642 (mod 131072): B = 4226164498 (mod 4831838208), clock 29, endpoint 1016571323 + 1162261467 z. -/
def route931 : Chain :=
  ⟨⟨4226164498, 4831838208⟩, 29, [], 29⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226164498 4831838208 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 114738 (mod 131072): B = 4229703442 (mod 4831838208), clock 29, endpoint 339140864 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨4229703442, 4831838208⟩, 29, [], 29⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4229703442 4831838208 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 114881 (mod 131072): B = 4234974994 (mod 4831838208), clock 29, endpoint 339563540 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨4234974994, 4831838208⟩, 29, [], 29⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4234974994 4831838208 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 115060 (mod 131072): B = 4241573650 (mod 4831838208), clock 29, endpoint 113364209 + 129140163 z. -/
def route934 : Chain :=
  ⟨⟨4241573650, 4831838208⟩, 29, [], 29⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4241573650 4831838208 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 115378 (mod 131072): B = 4253296402 (mod 4831838208), clock 29, endpoint 341032565 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨4253296402, 4831838208⟩, 29, [], 29⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4253296402 4831838208 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 115698 (mod 131072): B = 4265092882 (mod 4831838208), clock 29, endpoint 1025935247 + 1162261467 z. -/
def route936 : Chain :=
  ⟨⟨4265092882, 4831838208⟩, 29, [], 29⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4265092882 4831838208 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 115924 (mod 131072): B = 4273424146 (mod 4831838208), clock 29, endpoint 1027939268 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨4273424146, 4831838208⟩, 29, [], 29⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4273424146 4831838208 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 115985 (mod 131072): B = 4275672850 (mod 4831838208), clock 29, endpoint 114275576 + 129140163 z. -/
def route938 : Chain :=
  ⟨⟨4275672850, 4831838208⟩, 29, [], 29⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4275672850 4831838208 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 116108 (mod 131072): B = 4280207122 (mod 4831838208), clock 29, endpoint 38132255 + 43046721 z. -/
def route939 : Chain :=
  ⟨⟨4280207122, 4831838208⟩, 29, [], 29⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4280207122 4831838208 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 116163 (mod 131072): B = 4282234642 (mod 4831838208), clock 29, endpoint 38150318 + 43046721 z. -/
def route940 : Chain :=
  ⟨⟨4282234642, 4831838208⟩, 29, [], 29⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4282234642 4831838208 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 116232 (mod 131072): B = 4284778258 (mod 4831838208), clock 29, endpoint 343556804 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨4284778258, 4831838208⟩, 29, [], 29⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4284778258 4831838208 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 116370 (mod 131072): B = 4289865490 (mod 4831838208), clock 29, endpoint 343964702 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨4289865490, 4831838208⟩, 29, [], 29⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4289865490 4831838208 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 116421 (mod 131072): B = 4291745554 (mod 4831838208), clock 29, endpoint 1032346340 + 1162261467 z. -/
def route943 : Chain :=
  ⟨⟨4291745554, 4831838208⟩, 29, [], 29⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4291745554 4831838208 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 116473 (mod 131072): B = 4293662482 (mod 4831838208), clock 29, endpoint 114756383 + 129140163 z. -/
def route944 : Chain :=
  ⟨⟨4293662482, 4831838208⟩, 29, [], 29⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4293662482 4831838208 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 116490 (mod 131072): B = 4294289170 (mod 4831838208), clock 29, endpoint 1032958190 + 1162261467 z. -/
def route945 : Chain :=
  ⟨⟨4294289170, 4831838208⟩, 29, [], 29⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294289170 4831838208 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 116805 (mod 131072): B = 4305901330 (mod 4831838208), clock 29, endpoint 1035751403 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨4305901330, 4831838208⟩, 29, [], 29⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4305901330 4831838208 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 116879 (mod 131072): B = 4308629266 (mod 4831838208), clock 29, endpoint 345469196 + 387420489 z. -/
def route947 : Chain :=
  ⟨⟨4308629266, 4831838208⟩, 29, [], 29⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4308629266 4831838208 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 116894 (mod 131072): B = 4309182226 (mod 4831838208), clock 29, endpoint 38390393 + 43046721 z. -/
def route948 : Chain :=
  ⟨⟨4309182226, 4831838208⟩, 29, [], 29⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4309182226 4831838208 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 117131 (mod 131072): B = 4317918994 (mod 4831838208), clock 29, endpoint 346214054 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨4317918994, 4831838208⟩, 29, [], 29⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317918994 4831838208 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 117170 (mod 131072): B = 4319356690 (mod 4831838208), clock 29, endpoint 115443110 + 129140163 z. -/
def route950 : Chain :=
  ⟨⟨4319356690, 4831838208⟩, 29, [], 29⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319356690 4831838208 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 117238 (mod 131072): B = 4321863442 (mod 4831838208), clock 29, endpoint 38503370 + 43046721 z. -/
def route951 : Chain :=
  ⟨⟨4321863442, 4831838208⟩, 29, [], 29⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4321863442 4831838208 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 117265 (mod 131072): B = 4322858770 (mod 4831838208), clock 29, endpoint 115536710 + 129140163 z. -/
def route952 : Chain :=
  ⟨⟨4322858770, 4831838208⟩, 29, [], 29⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4322858770 4831838208 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 117286 (mod 131072): B = 4323632914 (mod 4831838208), clock 29, endpoint 115557401 + 129140163 z. -/
def route953 : Chain :=
  ⟨⟨4323632914, 4831838208⟩, 29, [], 29⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4323632914 4831838208 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 117574 (mod 131072): B = 4334249746 (mod 4831838208), clock 29, endpoint 38613719 + 43046721 z. -/
def route954 : Chain :=
  ⟨⟨4334249746, 4831838208⟩, 29, [], 29⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4334249746 4831838208 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 117681 (mod 131072): B = 4338194194 (mod 4831838208), clock 29, endpoint 115946579 + 129140163 z. -/
def route955 : Chain :=
  ⟨⟨4338194194, 4831838208⟩, 29, [], 29⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4338194194 4831838208 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 117717 (mod 131072): B = 4339521298 (mod 4831838208), clock 29, endpoint 115982048 + 129140163 z. -/
def route956 : Chain :=
  ⟨⟨4339521298, 4831838208⟩, 29, [], 29⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4339521298 4831838208 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 117847 (mod 131072): B = 4344313618 (mod 4831838208), clock 29, endpoint 348330395 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨4344313618, 4831838208⟩, 29, [], 29⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4344313618 4831838208 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 117903 (mod 131072): B = 4346378002 (mod 4831838208), clock 29, endpoint 1045487756 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨4346378002, 4831838208⟩, 29, [], 29⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4346378002 4831838208 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 118123 (mod 131072): B = 4354488082 (mod 4831838208), clock 29, endpoint 349146191 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨4354488082, 4831838208⟩, 29, [], 29⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4354488082 4831838208 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 118471 (mod 131072): B = 4367316754 (mod 4831838208), clock 29, endpoint 116724935 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨4367316754, 4831838208⟩, 29, [], 29⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4367316754 4831838208 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 118669 (mod 131072): B = 4374615826 (mod 4831838208), clock 29, endpoint 1052280146 + 1162261467 z. -/
def route961 : Chain :=
  ⟨⟨4374615826, 4831838208⟩, 29, [], 29⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4374615826 4831838208 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 118818 (mod 131072): B = 4380108562 (mod 4831838208), clock 29, endpoint 39022274 + 43046721 z. -/
def route962 : Chain :=
  ⟨⟨4380108562, 4831838208⟩, 29, [], 29⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4380108562 4831838208 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 118884 (mod 131072): B = 4382541586 (mod 4831838208), clock 29, endpoint 351395543 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨4382541586, 4831838208⟩, 29, [], 29⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382541586 4831838208 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 118891 (mod 131072): B = 4382799634 (mod 4831838208), clock 29, endpoint 1054248698 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨4382799634, 4831838208⟩, 29, [], 29⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4382799634 4831838208 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 119044 (mod 131072): B = 4388439826 (mod 4831838208), clock 29, endpoint 1055605403 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨4388439826, 4831838208⟩, 29, [], 29⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4388439826 4831838208 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 119128 (mod 131072): B = 4391536402 (mod 4831838208), clock 29, endpoint 1056350261 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨4391536402, 4831838208⟩, 29, [], 29⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4391536402 4831838208 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 119204 (mod 131072): B = 4394338066 (mod 4831838208), clock 29, endpoint 1057024181 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨4394338066, 4831838208⟩, 29, [], 29⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4394338066 4831838208 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 119367 (mod 131072): B = 4400346898 (mod 4831838208), clock 29, endpoint 352823186 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨4400346898, 4831838208⟩, 29, [], 29⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4400346898 4831838208 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 119432 (mod 131072): B = 4402743058 (mod 4831838208), clock 29, endpoint 117671771 + 129140163 z. -/
def route969 : Chain :=
  ⟨⟨4402743058, 4831838208⟩, 29, [], 29⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4402743058 4831838208 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 119442 (mod 131072): B = 4403111698 (mod 4831838208), clock 29, endpoint 1059134609 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨4403111698, 4831838208⟩, 29, [], 29⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4403111698 4831838208 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 119470 (mod 131072): B = 4404143890 (mod 4831838208), clock 29, endpoint 117709211 + 129140163 z. -/
def route971 : Chain :=
  ⟨⟨4404143890, 4831838208⟩, 29, [], 29⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4404143890 4831838208 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 119511 (mod 131072): B = 4405655314 (mod 4831838208), clock 29, endpoint 1059746456 + 1162261467 z. -/
def route972 : Chain :=
  ⟨⟨4405655314, 4831838208⟩, 29, [], 29⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4405655314 4831838208 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 119693 (mod 131072): B = 4412364562 (mod 4831838208), clock 29, endpoint 3184080941 + 3486784401 z. -/
def route973 : Chain :=
  ⟨⟨4412364562, 4831838208⟩, 29, [], 29⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4412364562 4831838208 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 119712 (mod 131072): B = 4413064978 (mod 4831838208), clock 29, endpoint 28661277431 + 31381059609 z. -/
def route974 : Chain :=
  ⟨⟨4413064978, 4831838208⟩, 29, [], 29⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4413064978 4831838208 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 119753 (mod 131072): B = 4414576402 (mod 4831838208), clock 29, endpoint 117988040 + 129140163 z. -/
def route975 : Chain :=
  ⟨⟨4414576402, 4831838208⟩, 29, [], 29⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414576402 4831838208 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 119863 (mod 131072): B = 4418631442 (mod 4831838208), clock 29, endpoint 1062867764 + 1162261467 z. -/
def route976 : Chain :=
  ⟨⟨4418631442, 4831838208⟩, 29, [], 29⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418631442 4831838208 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 119941 (mod 131072): B = 4421506834 (mod 4831838208), clock 29, endpoint 118173269 + 129140163 z. -/
def route977 : Chain :=
  ⟨⟨4421506834, 4831838208⟩, 29, [], 29⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4421506834 4831838208 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 120454 (mod 131072): B = 4440418066 (mod 4831838208), clock 29, endpoint 118678709 + 129140163 z. -/
def route978 : Chain :=
  ⟨⟨4440418066, 4831838208⟩, 29, [], 29⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4440418066 4831838208 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 120509 (mod 131072): B = 4442445586 (mod 4831838208), clock 29, endpoint 1068596072 + 1162261467 z. -/
def route979 : Chain :=
  ⟨⟨4442445586, 4831838208⟩, 29, [], 29⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4442445586 4831838208 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 120649 (mod 131072): B = 4447606546 (mod 4831838208), clock 29, endpoint 356612501 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨4447606546, 4831838208⟩, 29, [], 29⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4447606546 4831838208 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 120847 (mod 131072): B = 4454905618 (mod 4831838208), clock 29, endpoint 119065916 + 129140163 z. -/
def route981 : Chain :=
  ⟨⟨4454905618, 4831838208⟩, 29, [], 29⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4454905618 4831838208 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 120863 (mod 131072): B = 4455495442 (mod 4831838208), clock 29, endpoint 357245039 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨4455495442, 4831838208⟩, 29, [], 29⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455495442 4831838208 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 120906 (mod 131072): B = 4457080594 (mod 4831838208), clock 29, endpoint 119124047 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨4457080594, 4831838208⟩, 29, [], 29⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457080594 4831838208 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 121351 (mod 131072): B = 4473485074 (mod 4831838208), clock 29, endpoint 1076062382 + 1162261467 z. -/
def route984 : Chain :=
  ⟨⟨4473485074, 4831838208⟩, 29, [], 29⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4473485074 4831838208 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 121409 (mod 131072): B = 4475623186 (mod 4831838208), clock 29, endpoint 1076576690 + 1162261467 z. -/
def route985 : Chain :=
  ⟨⟨4475623186, 4831838208⟩, 29, [], 29⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4475623186 4831838208 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 121470 (mod 131072): B = 4477871890 (mod 4831838208), clock 29, endpoint 119679734 + 129140163 z. -/
def route986 : Chain :=
  ⟨⟨4477871890, 4831838208⟩, 29, [], 29⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4477871890 4831838208 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 121506 (mod 131072): B = 4479198994 (mod 4831838208), clock 29, endpoint 119715203 + 129140163 z. -/
def route987 : Chain :=
  ⟨⟨4479198994, 4831838208⟩, 29, [], 29⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4479198994 4831838208 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 121976 (mod 131072): B = 4496525074 (mod 4831838208), clock 29, endpoint 360534827 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨4496525074, 4831838208⟩, 29, [], 29⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4496525074 4831838208 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 122093 (mod 131072): B = 4500838162 (mod 4831838208), clock 29, endpoint 3247925870 + 3486784401 z. -/
def route989 : Chain :=
  ⟨⟨4500838162, 4831838208⟩, 29, [], 29⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4500838162 4831838208 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 122148 (mod 131072): B = 4502865682 (mod 4831838208), clock 29, endpoint 120347741 + 129140163 z. -/
def route990 : Chain :=
  ⟨⟨4502865682, 4831838208⟩, 29, [], 29⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4502865682 4831838208 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 122184 (mod 131072): B = 4504192786 (mod 4831838208), clock 29, endpoint 120383210 + 129140163 z. -/
def route991 : Chain :=
  ⟨⟨4504192786, 4831838208⟩, 29, [], 29⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4504192786 4831838208 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 122210 (mod 131072): B = 4505151250 (mod 4831838208), clock 29, endpoint 40136276 + 43046721 z. -/
def route992 : Chain :=
  ⟨⟨4505151250, 4831838208⟩, 29, [], 29⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4505151250 4831838208 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 122609 (mod 131072): B = 4519859986 (mod 4831838208), clock 29, endpoint 362405837 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨4519859986, 4831838208⟩, 29, [], 29⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4519859986 4831838208 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 123283 (mod 131072): B = 4544706322 (mod 4831838208), clock 29, endpoint 40488671 + 43046721 z. -/
def route994 : Chain :=
  ⟨⟨4544706322, 4831838208⟩, 29, [], 29⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4544706322 4831838208 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 123369 (mod 131072): B = 4547876626 (mod 4831838208), clock 29, endpoint 1093956698 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨4547876626, 4831838208⟩, 29, [], 29⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4547876626 4831838208 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 123504 (mod 131072): B = 4552853266 (mod 4831838208), clock 29, endpoint 121683755 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨4552853266, 4831838208⟩, 29, [], 29⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4552853266 4831838208 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 123532 (mod 131072): B = 4553885458 (mod 4831838208), clock 29, endpoint 13523483 + 14348907 z. -/
def route997 : Chain :=
  ⟨⟨4553885458, 4831838208⟩, 29, [], 29⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4553885458 4831838208 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 123608 (mod 131072): B = 4556687122 (mod 4831838208), clock 29, endpoint 365358665 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨4556687122, 4831838208⟩, 29, [], 29⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4556687122 4831838208 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 123618 (mod 131072): B = 4557055762 (mod 4831838208), clock 29, endpoint 121796075 + 129140163 z. -/
def route999 : Chain :=
  ⟨⟨4557055762, 4831838208⟩, 29, [], 29⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557055762 4831838208 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 123860 (mod 131072): B = 4565976850 (mod 4831838208), clock 29, endpoint 366103523 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨4565976850, 4831838208⟩, 29, [], 29⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4565976850 4831838208 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 123922 (mod 131072): B = 4568262418 (mod 4831838208), clock 29, endpoint 366286781 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨4568262418, 4831838208⟩, 29, [], 29⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4568262418 4831838208 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 123937 (mod 131072): B = 4568815378 (mod 4831838208), clock 29, endpoint 122110373 + 129140163 z. -/
def route1002 : Chain :=
  ⟨⟨4568815378, 4831838208⟩, 29, [], 29⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4568815378 4831838208 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 123954 (mod 131072): B = 4569442066 (mod 4831838208), clock 29, endpoint 1099144100 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨4569442066, 4831838208⟩, 29, [], 29⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569442066 4831838208 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 124389 (mod 131072): B = 4585477906 (mod 4831838208), clock 29, endpoint 122555711 + 129140163 z. -/
def route1004 : Chain :=
  ⟨⟨4585477906, 4831838208⟩, 29, [], 29⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4585477906 4831838208 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 124487 (mod 131072): B = 4589090578 (mod 4831838208), clock 29, endpoint 1103870396 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨4589090578, 4831838208⟩, 29, [], 29⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4589090578 4831838208 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 124669 (mod 131072): B = 4595799826 (mod 4831838208), clock 29, endpoint 3316452761 + 3486784401 z. -/
def route1006 : Chain :=
  ⟨⟨4595799826, 4831838208⟩, 29, [], 29⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595799826 4831838208 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 124702 (mod 131072): B = 4597016338 (mod 4831838208), clock 29, endpoint 40954700 + 43046721 z. -/
def route1007 : Chain :=
  ⟨⟨4597016338, 4831838208⟩, 29, [], 29⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597016338 4831838208 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 124806 (mod 131072): B = 4600850194 (mod 4831838208), clock 29, endpoint 368899697 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨4600850194, 4831838208⟩, 29, [], 29⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4600850194 4831838208 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 124839 (mod 131072): B = 4602066706 (mod 4831838208), clock 29, endpoint 1106991704 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨4602066706, 4831838208⟩, 29, [], 29⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602066706 4831838208 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 125367 (mod 131072): B = 4621530898 (mod 4831838208), clock 29, endpoint 1111673666 + 1162261467 z. -/
def route1010 : Chain :=
  ⟨⟨4621530898, 4831838208⟩, 29, [], 29⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4621530898 4831838208 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 125380 (mod 131072): B = 4622010130 (mod 4831838208), clock 29, endpoint 370596314 + 387420489 z. -/
def route1011 : Chain :=
  ⟨⟨4622010130, 4831838208⟩, 29, [], 29⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622010130 4831838208 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 125464 (mod 131072): B = 4625106706 (mod 4831838208), clock 29, endpoint 123614867 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨4625106706, 4831838208⟩, 29, [], 29⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4625106706 4831838208 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 125830 (mod 131072): B = 4638598930 (mod 4831838208), clock 29, endpoint 41325158 + 43046721 z. -/
def route1013 : Chain :=
  ⟨⟨4638598930, 4831838208⟩, 29, [], 29⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4638598930 4831838208 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 125870 (mod 131072): B = 4640073490 (mod 4831838208), clock 29, endpoint 372044648 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨4640073490, 4831838208⟩, 29, [], 29⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640073490 4831838208 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 126142 (mod 131072): B = 4650100498 (mod 4831838208), clock 29, endpoint 124282874 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨4650100498, 4831838208⟩, 29, [], 29⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650100498 4831838208 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 126256 (mod 131072): B = 4654302994 (mod 4831838208), clock 29, endpoint 124395194 + 129140163 z. -/
def route1016 : Chain :=
  ⟨⟨4654302994, 4831838208⟩, 29, [], 29⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4654302994 4831838208 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 126341 (mod 131072): B = 4657436434 (mod 4831838208), clock 29, endpoint 373436822 + 387420489 z. -/
def route1017 : Chain :=
  ⟨⟨4657436434, 4831838208⟩, 29, [], 29⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4657436434 4831838208 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 126388 (mod 131072): B = 4659169042 (mod 4831838208), clock 29, endpoint 373575746 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨4659169042, 4831838208⟩, 29, [], 29⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4659169042 4831838208 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 126441 (mod 131072): B = 4661122834 (mod 4831838208), clock 29, endpoint 3363591602 + 3486784401 z. -/
def route1019 : Chain :=
  ⟨⟨4661122834, 4831838208⟩, 29, [], 29⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4661122834 4831838208 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 126508 (mod 131072): B = 4663592722 (mod 4831838208), clock 29, endpoint 41547827 + 43046721 z. -/
def route1020 : Chain :=
  ⟨⟨4663592722, 4831838208⟩, 29, [], 29⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4663592722 4831838208 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 126840 (mod 131072): B = 4675831570 (mod 4831838208), clock 29, endpoint 374911760 + 387420489 z. -/
def route1021 : Chain :=
  ⟨⟨4675831570, 4831838208⟩, 29, [], 29⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675831570 4831838208 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 126843 (mod 131072): B = 4675942162 (mod 4831838208), clock 29, endpoint 124973543 + 129140163 z. -/
def route1022 : Chain :=
  ⟨⟨4675942162, 4831838208⟩, 29, [], 29⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4675942162 4831838208 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 126846 (mod 131072): B = 4676052754 (mod 4831838208), clock 29, endpoint 41658833 + 43046721 z. -/
def route1023 : Chain :=
  ⟨⟨4676052754, 4831838208⟩, 29, [], 29⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4676052754 4831838208 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 126869 (mod 131072): B = 4676900626 (mod 4831838208), clock 29, endpoint 374997476 + 387420489 z. -/
def route1024 : Chain :=
  ⟨⟨4676900626, 4831838208⟩, 29, [], 29⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4676900626 4831838208 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 126894 (mod 131072): B = 4677822226 (mod 4831838208), clock 29, endpoint 1125214112 + 1162261467 z. -/
def route1025 : Chain :=
  ⟨⟨4677822226, 4831838208⟩, 29, [], 29⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4677822226 4831838208 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 127014 (mod 131072): B = 4682245906 (mod 4831838208), clock 29, endpoint 125142023 + 129140163 z. -/
def route1026 : Chain :=
  ⟨⟨4682245906, 4831838208⟩, 29, [], 29⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4682245906 4831838208 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 127064 (mod 131072): B = 4684089106 (mod 4831838208), clock 29, endpoint 375573854 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨4684089106, 4831838208⟩, 29, [], 29⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4684089106 4831838208 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 127412 (mod 131072): B = 4696917778 (mod 4831838208), clock 29, endpoint 41844719 + 43046721 z. -/
def route1028 : Chain :=
  ⟨⟨4696917778, 4831838208⟩, 29, [], 29⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4696917778 4831838208 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 127442 (mod 131072): B = 4698023698 (mod 4831838208), clock 29, endpoint 1130073419 + 1162261467 z. -/
def route1029 : Chain :=
  ⟨⟨4698023698, 4831838208⟩, 29, [], 29⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4698023698 4831838208 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 127756 (mod 131072): B = 4709598994 (mod 4831838208), clock 29, endpoint 41957696 + 43046721 z. -/
def route1030 : Chain :=
  ⟨⟨4709598994, 4831838208⟩, 29, [], 29⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4709598994 4831838208 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 127864 (mod 131072): B = 4713580306 (mod 4831838208), clock 29, endpoint 41993165 + 43046721 z. -/
def route1031 : Chain :=
  ⟨⟨4713580306, 4831838208⟩, 29, [], 29⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4713580306 4831838208 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 128075 (mod 131072): B = 4721358610 (mod 4831838208), clock 29, endpoint 378562151 + 387420489 z. -/
def route1032 : Chain :=
  ⟨⟨4721358610, 4831838208⟩, 29, [], 29⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721358610 4831838208 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 128086 (mod 131072): B = 4721764114 (mod 4831838208), clock 29, endpoint 378594668 + 387420489 z. -/
def route1033 : Chain :=
  ⟨⟨4721764114, 4831838208⟩, 29, [], 29⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4721764114 4831838208 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 128144 (mod 131072): B = 4723902226 (mod 4831838208), clock 29, endpoint 126255368 + 129140163 z. -/
def route1034 : Chain :=
  ⟨⟨4723902226, 4831838208⟩, 29, [], 29⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4723902226 4831838208 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 128301 (mod 131072): B = 4729689874 (mod 4831838208), clock 29, endpoint 379230158 + 387420489 z. -/
def route1035 : Chain :=
  ⟨⟨4729689874, 4831838208⟩, 29, [], 29⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4729689874 4831838208 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 128565 (mod 131072): B = 4739421970 (mod 4831838208), clock 29, endpoint 380010485 + 387420489 z. -/
def route1036 : Chain :=
  ⟨⟨4739421970, 4831838208⟩, 29, [], 29⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4739421970 4831838208 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 128621 (mod 131072): B = 4741486354 (mod 4831838208), clock 29, endpoint 1140528026 + 1162261467 z. -/
def route1037 : Chain :=
  ⟨⟨4741486354, 4831838208⟩, 29, [], 29⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4741486354 4831838208 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 128648 (mod 131072): B = 4742481682 (mod 4831838208), clock 29, endpoint 380255816 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨4742481682, 4831838208⟩, 29, [], 29⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4742481682 4831838208 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 128728 (mod 131072): B = 4745430802 (mod 4831838208), clock 29, endpoint 1141476833 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨4745430802, 4831838208⟩, 29, [], 29⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4745430802 4831838208 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 128779 (mod 131072): B = 4747310866 (mod 4831838208), clock 29, endpoint 380643023 + 387420489 z. -/
def route1040 : Chain :=
  ⟨⟨4747310866, 4831838208⟩, 29, [], 29⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4747310866 4831838208 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 128913 (mod 131072): B = 4752250642 (mod 4831838208), clock 29, endpoint 127013033 + 129140163 z. -/
def route1041 : Chain :=
  ⟨⟨4752250642, 4831838208⟩, 29, [], 29⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4752250642 4831838208 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 128988 (mod 131072): B = 4755015442 (mod 4831838208), clock 29, endpoint 381260783 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨4755015442, 4831838208⟩, 29, [], 29⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4755015442 4831838208 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 128996 (mod 131072): B = 4755310354 (mod 4831838208), clock 29, endpoint 1143853283 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨4755310354, 4831838208⟩, 29, [], 29⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4755310354 4831838208 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 129005 (mod 131072): B = 4755642130 (mod 4831838208), clock 29, endpoint 381311030 + 387420489 z. -/
def route1044 : Chain :=
  ⟨⟨4755642130, 4831838208⟩, 29, [], 29⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4755642130 4831838208 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 129080 (mod 131072): B = 4758406930 (mod 4831838208), clock 29, endpoint 1144598141 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨4758406930, 4831838208⟩, 29, [], 29⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4758406930 4831838208 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 129099 (mod 131072): B = 4759107346 (mod 4831838208), clock 29, endpoint 1144766621 + 1162261467 z. -/
def route1046 : Chain :=
  ⟨⟨4759107346, 4831838208⟩, 29, [], 29⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4759107346 4831838208 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 129110 (mod 131072): B = 4759512850 (mod 4831838208), clock 29, endpoint 42402377 + 43046721 z. -/
def route1047 : Chain :=
  ⟨⟨4759512850, 4831838208⟩, 29, [], 29⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4759512850 4831838208 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 129196 (mod 131072): B = 4762683154 (mod 4831838208), clock 29, endpoint 127291862 + 129140163 z. -/
def route1048 : Chain :=
  ⟨⟨4762683154, 4831838208⟩, 29, [], 29⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4762683154 4831838208 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 129319 (mod 131072): B = 4767217426 (mod 4831838208), clock 29, endpoint 382239146 + 387420489 z. -/
def route1049 : Chain :=
  ⟨⟨4767217426, 4831838208⟩, 29, [], 29⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4767217426 4831838208 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 129645 (mod 131072): B = 4779235090 (mod 4831838208), clock 29, endpoint 3448824581 + 3486784401 z. -/
def route1050 : Chain :=
  ⟨⟨4779235090, 4831838208⟩, 29, [], 29⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4779235090 4831838208 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 129666 (mod 131072): B = 4780009234 (mod 4831838208), clock 29, endpoint 383264804 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨4780009234, 4831838208⟩, 29, [], 29⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4780009234 4831838208 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 129815 (mod 131072): B = 4785501970 (mod 4831838208), clock 29, endpoint 1151115644 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨4785501970, 4831838208⟩, 29, [], 29⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4785501970 4831838208 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 129836 (mod 131072): B = 4786276114 (mod 4831838208), clock 29, endpoint 1151301863 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨4786276114, 4831838208⟩, 29, [], 29⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786276114 4831838208 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 129838 (mod 131072): B = 4786349842 (mod 4831838208), clock 29, endpoint 127924400 + 129140163 z. -/
def route1054 : Chain :=
  ⟨⟨4786349842, 4831838208⟩, 29, [], 29⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4786349842 4831838208 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 129893 (mod 131072): B = 4788377362 (mod 4831838208), clock 29, endpoint 127978589 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨4788377362, 4831838208⟩, 29, [], 29⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4788377362 4831838208 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 130014 (mod 131072): B = 4792837906 (mod 4831838208), clock 29, endpoint 42699269 + 43046721 z. -/
def route1056 : Chain :=
  ⟨⟨4792837906, 4831838208⟩, 29, [], 29⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4792837906 4831838208 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 130023 (mod 131072): B = 4793169682 (mod 4831838208), clock 29, endpoint 384320018 + 387420489 z. -/
def route1057 : Chain :=
  ⟨⟨4793169682, 4831838208⟩, 29, [], 29⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4793169682 4831838208 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 130087 (mod 131072): B = 4795528978 (mod 4831838208), clock 29, endpoint 1153527563 + 1162261467 z. -/
def route1058 : Chain :=
  ⟨⟨4795528978, 4831838208⟩, 29, [], 29⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795528978 4831838208 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 130306 (mod 131072): B = 4803602194 (mod 4831838208), clock 29, endpoint 385156505 + 387420489 z. -/
def route1059 : Chain :=
  ⟨⟨4803602194, 4831838208⟩, 29, [], 29⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4803602194 4831838208 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 130440 (mod 131072): B = 4808541970 (mod 4831838208), clock 29, endpoint 128517527 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨4808541970, 4831838208⟩, 29, [], 29⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4808541970 4831838208 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 130456 (mod 131072): B = 4809131794 (mod 4831838208), clock 29, endpoint 3470398850 + 3486784401 z. -/
def route1061 : Chain :=
  ⟨⟨4809131794, 4831838208⟩, 29, [], 29⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4809131794 4831838208 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 130601 (mod 131072): B = 4814477074 (mod 4831838208), clock 29, endpoint 386028461 + 387420489 z. -/
def route1062 : Chain :=
  ⟨⟨4814477074, 4831838208⟩, 29, [], 29⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4814477074 4831838208 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 130626 (mod 131072): B = 4815398674 (mod 4831838208), clock 29, endpoint 1158307067 + 1162261467 z. -/
def route1063 : Chain :=
  ⟨⟨4815398674, 4831838208⟩, 29, [], 29⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815398674 4831838208 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 130747 (mod 131072): B = 4819859218 (mod 4831838208), clock 29, endpoint 42940001 + 43046721 z. -/
def route1064 : Chain :=
  ⟨⟨4819859218, 4831838208⟩, 29, [], 29⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4819859218 4831838208 :=
  path (face J) hinv route1064 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6Depth17
