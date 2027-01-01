import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depth 17: 1021 merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow7Depth16 and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 43, 61, 460, 530, 571, 609, 744, 794, 851, 1021, 1022, 1087, 1199, 1347, 1462, 1484, 1605, 1693, 1744, 1837, 2038, 2189, 2266, 2335, 2500, 2530, 2814, 3000, 3172, 3349, 3433, 3501, 3567, 3718, 4076, 4196, 4207, 4338, 4470, 4709, 4755, 4955, 5149, 5209, 5264, 5319, 5320, 5528, 5546, 5884, 5999, 6167, 6430, 6813, 6933, 7281, 7304, 7471, 7507, 7647, 7994, 8073, 8165, 8325, 8503, 8541, 8667, 8811, 8880, 8937, 9034, 9069, 9106, 9277, 9278, 9408, 9427, 9458, 9504, 9712, 9957, 10125, 10144, 10331, 10410, 10910, 10920, 10977, 11146, 11330, 11419, 11434, 11614, 11664, 11678, 11802, 11909, 11936, 11993, 12053, 12057, 12123, 12141, 12235, 12387, 12547, 12783, 13573, 13784, 13787, 13971, 13983, 14026, 14536, 14723, 14764, 15031, 15120, 15197, 15216, 15385, 15403, 15666, 16070, 16081, 16119, 16131, 16353, 16501, 16570, 16891, 16922, 17117, 17193, 17195, 17282, 17307, 17363, 17525, 17925, 17930, 17968, 18097, 18235, 18494, 18703, 18720, 18721, 18929, 18989, 19059, 19128, 19295, 19361, 19476, 19630, 19963, 20114, 20598, 20682, 20862, 21153, 21209, 21251, 21616, 21832, 21867, 21886, 22116, 22623, 22625, 22658, 22856, 22867, 23001, 23130, 23186, 23356, 23534, 23563, 23980, 24152, 24188, 24414, 24659, 24830, 24859, 24901, 24939, 25053, 25058, 25072, 25389, 25392, 25790, 26064, 26090, 26166, 26186, 26411, 26466, 26768, 26814, 26818, 26837, 26985, 27089, 27103, 27145, 27146, 27185, 27346, 27432, 27468, 27578, 27637, 27937, 28034, 28069, 28087, 28483, 28539, 28844, 28938, 29042, 29058, 29076, 29416, 29447, 29528, 29589, 29701, 29787, 29835, 29868, 29877, 30089, 30148, 30255, 30557, 30650, 31159, 31164, 31184, 31429, 31518, 31555, 31556, 31559, 31794, 31800, 31896, 32349, 32365, 32536, 32598, 32629, 32667, 32808, 33251, 33321, 33405, 33428, 33649, 33857, 33875, 34052, 34187, 34328, 34329, 34335, 34439, 34496, 34609, 34810, 35211, 35348, 35353, 35517, 35800, 35893, 35947, 35976, 36002, 36042, 36173, 36411, 36506, 36720, 36789, 36946, 36983, 37021, 37363, 37589, 37750, 37834, 37972, 38005, 38343, 38397, 38628, 38664, 38687, 38890, 38908, 39019, 39080, 39258, 39342, 39368, 39734, 39786, 40093, 40360, 40376, 40724, 40776, 40869, 40891, 40892, 40941, 41080, 41095, 41112, 41293, 41470, 41488, 41565, 41567, 41746, 41765, 41860, 41979, 42167, 42301, 42469, 42591, 42607, 42865, 42997, 43300, 43326, 43543, 43601, 44004, 44114, 44259, 44280, 44410, 44485, 44524, 44734, 44805, 45017, 45053, 45071, 45202, 45214, 45239, 45409, 45807, 45968, 46125, 46599, 46955, 46996, 47032, 47050, 47115, 47163, 47172, 47331, 47501, 47557, 47559, 47702, 47952, 47954, 47991, 48050, 48124, 48302, 48502, 48544, 48559, 48694, 48946, 48987, 49090, 49197, 49210, 49351, 49424, 49763, 49935, 50181, 50276, 50357, 50486, 50557, 50930, 50954, 50959, 50990, 51063, 51088, 51101, 51440, 51517, 51556, 51578, 51698, 51742, 51744, 51949, 52083, 52091, 52255, 52309, 52666, 52949, 53175, 53309, 53432, 53451, 53495, 53496, 53508, 53557, 53762, 54006, 54270, 54289, 54419, 54667, 54739, 54741, 55021, 55023, 55418, 55420, 55474, 55514, 55675, 55702, 55816, 55920, 55939, 56221, 56290, 56341, 56410, 56444, 56455, 56724, 56815, 56888, 57324, 57514, 57761, 57776, 58020, 58220, 58247, 58394, 58565, 58568, 58584, 58700, 58794, 58820, 59103, 59162, 59210, 59376, 59671, 59698, 59724, 59931, 60225, 60406, 60413, 60425, 60456, 60651, 60795, 60960, 60961, 61040, 61076, 61225, 61299, 61317, 61525, 61637, 61657, 61983, 62100, 62148, 62205, 62392, 62429, 62526, 62690, 62752, 62768, 62938, 62951, 63279, 63333, 63505, 63629, 63713, 63714, 63862, 64018, 64466, 65089, 65243, 66113, 66242, 66267, 66293, 66335, 66339, 66628, 66770, 66993, 67162, 67178, 67219, 67236, 67359, 67463, 67532, 67594, 67870, 68369, 68485, 68595, 68879, 68936, 69105, 69157, 69347, 69365, 69393, 69421, 69424, 69564, 69573, 69619, 69691, 70177, 70377, 70603, 70848, 70867, 70936, 70951, 71170, 71177, 71367, 71421, 71482, 71616, 71652, 71733, 71930, 71969, 71985, 71991, 72252, 72325, 72495, 72642, 72894, 72956, 73079, 73087, 73091, 73581, 73731, 73860, 74136, 74234, 74312, 74341, 74364, 74457, 74806, 74863, 74928, 75058, 75154, 75325, 75510, 75723, 75805, 75887, 75889, 75948, 76213, 76219, 76585, 76823, 76888, 77037, 77058, 77228, 77243, 77413, 77644, 78211, 78212, 78270, 78331, 78433, 78557, 78619, 78641, 78831, 78875, 79623, 79637, 79659, 79791, 79845, 79926, 80394, 80542, 80584, 80592, 80638, 80781, 80800, 80815, 81092, 81170, 81278, 81296, 81371, 81433, 81554, 81824, 82116, 82522, 82571, 82618, 82765, 83043, 83070, 83108, 83307, 83352, 83581, 83595, 83792, 84033, 84049, 84145, 84368, 84542, 84635, 84768, 84784, 84791, 85105, 85144, 85396, 85612, 85897, 86002, 86105, 86131, 86146, 86537, 86576, 86747, 86775, 86800, 86809, 86897, 87083, 87123, 87145, 87253, 87539, 87570, 87575, 87649, 87810, 88007, 88019, 88329, 88389, 88634, 88671, 88726, 88749, 88760, 88835, 88840, 89018, 89118, 89128, 89147, 89194, 89404, 89458, 89527, 89822, 89854, 90017, 90230, 90655, 90997, 91041, 91122, 91173, 91210, 91248, 91474, 91533, 91608, 91780, 91816, 91965, 92042, 92156, 92456, 92850, 92995, 93022, 93240, 93378, 93466, 93476, 93795, 93944, 93985, 94001, 94008, 94047, 94211, 94320, 94547, 94710, 94813, 94945, 94951, 95034, 95113, 95246, 95471, 95543, 95709, 95774, 95792, 95793, 95853, 95969, 96117, 96450, 96694, 96699, 96752, 96795, 96849, 96922, 96978, 97039, 97327, 97527, 97693, 97745, 97762, 98166, 98319, 98400, 98461, 98468, 98586, 98628, 98735, 98771, 98938, 99099, 99221, 99299, 99429, 99501, 99506, 99637, 99830, 99881, 100202, 100260, 100298, 100314, 100324, 100459, 100525, 100807, 100824, 100825, 100917, 101166, 101189, 101408, 101426, 101508, 102174, 102181, 102237, 102238, 102293, 102524, 102928, 102935, 102953, 103012, 103031, 103173, 103192, 103368, 103652, 103884, 104075, 104168, 104216, 104442, 104765, 104914, 105009, 105083, 105152, 105331, 105557, 105630, 105699, 105804, 105860, 105925, 106421, 106461, 106679, 106744, 106762, 106884, 106893, 106970, 106989, 107160, 107189, 107326, 107628, 107722, 107900, 107952, 108120, 108130, 108159, 108271, 108293, 108306, 108496, 108890, 108913, 108964, 109122, 109144, 109155, 109362, 109431, 109698, 109801, 110041, 110625, 110637, 110747, 110869, 110947, 111134, 111180, 111268, 111378, 111400, 111623, 111941, 112075, 112193, 112378, 112424, 112455, 112481, 112880, 112887, 113005, 113125, 113250, 113389, 113473, 113848, 113889, 114131, 114172, 114208, 114457, 114563, 114677, 114679, 114866, 115026, 115473, 115581, 115620, 115699, 115770, 115845, 115978, 116034, 116244, 116279, 116413, 116527, 116658, 116674, 116714, 116753, 116826, 117169, 117714, 118184, 118323, 118610, 118636, 118693, 118842, 118875, 119316, 119405, 119678, 120011, 120067, 120080, 120475, 120482, 120711, 120840, 120841, 121067, 121075, 121330, 121672, 121695, 121821, 122064, 122088, 122330, 122428, 122490, 122499, 122596, 122878, 123048, 123054, 123077, 123083, 123103, 123202, 123425, 123497, 123620, 123800, 123877, 124072, 124122, 124309, 124402, 124459, 124469, 124629, 124669, 125137, 125178, 125445, 125553, 125571, 125599, 125602, 125630, 125656, 125874, 126074, 126895, 127064, 127175, 127347, 127402, 127544, 127573, 128135, 128148, 128196, 128379, 128648, 128794, 129303, 129334, 129380, 129381, 129602, 129931, 130032, 130038, 130180, 130805, 130832, 131024 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 30, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1021/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-7 class `n = 28 (mod 64)` (further depth-17
minimal classes excluded as largest subclasses are listed in the note). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 43 (mod 131072): B = 3227410 (mod 9663676416), clock 30, endpoint 43130 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨3227410, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227410 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 61 (mod 131072): B = 4554514 (mod 9663676416), clock 30, endpoint 182594 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨4554514, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4554514 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 460 (mod 131072): B = 33971986 (mod 9663676416), clock 30, endpoint 1361954 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨33971986, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33971986 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 530 (mod 131072): B = 39132946 (mod 9663676416), clock 30, endpoint 14119697 + 3486784401 z. -/
def route3 : Chain :=
  ⟨⟨39132946, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39132946 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 571 (mod 131072): B = 42155794 (mod 9663676416), clock 30, endpoint 15210380 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨42155794, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42155794 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 609 (mod 131072): B = 44957458 (mod 9663676416), clock 30, endpoint 600788 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨44957458, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44957458 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 744 (mod 131072): B = 54910738 (mod 9663676416), clock 30, endpoint 733799 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨54910738, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54910738 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 794 (mod 131072): B = 58597138 (mod 9663676416), clock 30, endpoint 21142640 + 3486784401 z. -/
def route7 : Chain :=
  ⟨⟨58597138, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58597138 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 851 (mod 131072): B = 62799634 (mod 9663676416), clock 30, endpoint 22658960 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨62799634, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62799634 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1021 (mod 131072): B = 75333394 (mod 9663676416), clock 30, endpoint 9060437 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨75333394, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75333394 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1022 (mod 131072): B = 75407122 (mod 9663676416), clock 30, endpoint 3023102 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨75407122, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75407122 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1087 (mod 131072): B = 80199442 (mod 9663676416), clock 30, endpoint 357248 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨80199442, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80199442 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1199 (mod 131072): B = 88456978 (mod 9663676416), clock 30, endpoint 394031 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨88456978, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88456978 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1347 (mod 131072): B = 99368722 (mod 9663676416), clock 30, endpoint 11951192 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨99368722, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99368722 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1462 (mod 131072): B = 107847442 (mod 9663676416), clock 30, endpoint 12970937 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨107847442, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107847442 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1484 (mod 131072): B = 109469458 (mod 9663676416), clock 30, endpoint 487631 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨109469458, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109469458 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1605 (mod 131072): B = 118390546 (mod 9663676416), clock 30, endpoint 4746323 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨118390546, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118390546 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1693 (mod 131072): B = 124878610 (mod 9663676416), clock 30, endpoint 5006432 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨124878610, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124878610 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1744 (mod 131072): B = 128638738 (mod 9663676416), clock 30, endpoint 15471530 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨128638738, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128638738 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1837 (mod 131072): B = 135495442 (mod 9663676416), clock 30, endpoint 16296194 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨135495442, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135495442 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2038 (mod 131072): B = 150314770 (mod 9663676416), clock 30, endpoint 54235595 + 3486784401 z. -/
def route20 : Chain :=
  ⟨⟨150314770, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150314770 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2189 (mod 131072): B = 161447698 (mod 9663676416), clock 30, endpoint 19417502 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨161447698, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161447698 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2266 (mod 131072): B = 167124754 (mod 9663676416), clock 30, endpoint 6700097 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨167124754, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167124754 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2335 (mod 131072): B = 172211986 (mod 9663676416), clock 30, endpoint 767117 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨172211986, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172211986 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2500 (mod 131072): B = 184377106 (mod 9663676416), clock 30, endpoint 821306 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨184377106, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184377106 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2530 (mod 131072): B = 186588946 (mod 9663676416), clock 30, endpoint 22441268 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨186588946, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186588946 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2814 (mod 131072): B = 207527698 (mod 9663676416), clock 30, endpoint 2773289 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨207527698, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207527698 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3000 (mod 131072): B = 221241106 (mod 9663676416), clock 30, endpoint 26608925 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨221241106, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221241106 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3172 (mod 131072): B = 233922322 (mod 9663676416), clock 30, endpoint 9378038 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨233922322, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233922322 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3349 (mod 131072): B = 246972178 (mod 9663676416), clock 30, endpoint 29703629 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨246972178, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246972178 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3433 (mod 131072): B = 253165330 (mod 9663676416), clock 30, endpoint 30448487 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨253165330, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253165330 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3501 (mod 131072): B = 258178834 (mod 9663676416), clock 30, endpoint 31051466 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨258178834, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258178834 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3567 (mod 131072): B = 263044882 (mod 9663676416), clock 30, endpoint 10545572 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨263044882, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263044882 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3718 (mod 131072): B = 274177810 (mod 9663676416), clock 30, endpoint 3663965 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨274177810, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274177810 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4076 (mod 131072): B = 300572434 (mod 9663676416), clock 30, endpoint 12050066 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨300572434, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300572434 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4196 (mod 131072): B = 309419794 (mod 9663676416), clock 30, endpoint 1378307 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨309419794, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309419794 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4207 (mod 131072): B = 310230802 (mod 9663676416), clock 30, endpoint 12437273 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨310230802, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310230802 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4338 (mod 131072): B = 319889170 (mod 9663676416), clock 30, endpoint 12824480 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨319889170, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319889170 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4470 (mod 131072): B = 329621266 (mod 9663676416), clock 30, endpoint 39643931 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨329621266, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329621266 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4709 (mod 131072): B = 347242258 (mod 9663676416), clock 30, endpoint 13921076 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨347242258, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347242258 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4755 (mod 131072): B = 350633746 (mod 9663676416), clock 30, endpoint 4685681 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨350633746, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350633746 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4955 (mod 131072): B = 365379346 (mod 9663676416), clock 30, endpoint 131833784 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨365379346, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365379346 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5149 (mod 131072): B = 379682578 (mod 9663676416), clock 30, endpoint 15221621 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨379682578, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379682578 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5209 (mod 131072): B = 384106258 (mod 9663676416), clock 30, endpoint 5132990 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨384106258, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384106258 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5264 (mod 131072): B = 388161298 (mod 9663676416), clock 30, endpoint 5187179 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨388161298, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388161298 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5319 (mod 131072): B = 392216338 (mod 9663676416), clock 30, endpoint 47172314 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨392216338, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392216338 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5320 (mod 131072): B = 392290066 (mod 9663676416), clock 30, endpoint 15727061 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨392290066, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392290066 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5528 (mod 131072): B = 407625490 (mod 9663676416), clock 30, endpoint 5447288 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨407625490, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407625490 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5546 (mod 131072): B = 408952594 (mod 9663676416), clock 30, endpoint 16395068 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨408952594, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408952594 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5884 (mod 131072): B = 433872658 (mod 9663676416), clock 30, endpoint 156547100 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨433872658, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433872658 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5999 (mod 131072): B = 442351378 (mod 9663676416), clock 30, endpoint 5911346 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨442351378, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442351378 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6167 (mod 131072): B = 454737682 (mod 9663676416), clock 30, endpoint 18230609 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨454737682, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454737682 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6430 (mod 131072): B = 474128146 (mod 9663676416), clock 30, endpoint 57023939 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨474128146, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474128146 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6813 (mod 131072): B = 502365970 (mod 9663676416), clock 30, endpoint 60420134 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨502365970, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502365970 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6933 (mod 131072): B = 511213330 (mod 9663676416), clock 30, endpoint 20494739 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨511213330, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511213330 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7281 (mod 131072): B = 536870674 (mod 9663676416), clock 30, endpoint 7174451 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨536870674, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536870674 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7304 (mod 131072): B = 538566418 (mod 9663676416), clock 30, endpoint 7197113 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨538566418, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 538566418 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7471 (mod 131072): B = 550878994 (mod 9663676416), clock 30, endpoint 7361651 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨550878994, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550878994 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7507 (mod 131072): B = 553533202 (mod 9663676416), clock 30, endpoint 7397120 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨553533202, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553533202 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 7647 (mod 131072): B = 563855122 (mod 9663676416), clock 30, endpoint 2511686 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨563855122, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563855122 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7994 (mod 131072): B = 589438738 (mod 9663676416), clock 30, endpoint 212677427 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨589438738, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589438738 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8073 (mod 131072): B = 595263250 (mod 9663676416), clock 30, endpoint 7954778 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨595263250, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595263250 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 8165 (mod 131072): B = 602046226 (mod 9663676416), clock 30, endpoint 24136265 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨602046226, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602046226 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 8325 (mod 131072): B = 613842706 (mod 9663676416), clock 30, endpoint 73827569 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨613842706, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613842706 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 8503 (mod 131072): B = 626966290 (mod 9663676416), clock 30, endpoint 226217873 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨626966290, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626966290 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 8541 (mod 131072): B = 629767954 (mod 9663676416), clock 30, endpoint 227228753 + 3486784401 z. -/
def route65 : Chain :=
  ⟨⟨629767954, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629767954 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 8667 (mod 131072): B = 639057682 (mod 9663676416), clock 30, endpoint 25620068 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨639057682, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639057682 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 8811 (mod 131072): B = 649674514 (mod 9663676416), clock 30, endpoint 78137102 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨649674514, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649674514 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 8880 (mod 131072): B = 654761746 (mod 9663676416), clock 30, endpoint 708740543 + 10460353203 z. -/
def route68 : Chain :=
  ⟨⟨654761746, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654761746 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 8937 (mod 131072): B = 658964242 (mod 9663676416), clock 30, endpoint 79254389 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨658964242, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658964242 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 9034 (mod 131072): B = 666115858 (mod 9663676416), clock 30, endpoint 8901614 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨666115858, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 666115858 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 9069 (mod 131072): B = 668696338 (mod 9663676416), clock 30, endpoint 26808293 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨668696338, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 668696338 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 9106 (mod 131072): B = 671424274 (mod 9663676416), clock 30, endpoint 726776732 + 10460353203 z. -/
def route72 : Chain :=
  ⟨⟨671424274, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 671424274 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 9277 (mod 131072): B = 684031762 (mod 9663676416), clock 30, endpoint 82269290 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨684031762, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684031762 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 9278 (mod 131072): B = 684105490 (mod 9663676416), clock 30, endpoint 27426053 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨684105490, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 684105490 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 9408 (mod 131072): B = 693690130 (mod 9663676416), clock 30, endpoint 83430911 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨693690130, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693690130 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 9427 (mod 131072): B = 695090962 (mod 9663676416), clock 30, endpoint 83599391 + 1162261467 z. -/
def route76 : Chain :=
  ⟨⟨695090962, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 695090962 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 9458 (mod 131072): B = 697376530 (mod 9663676416), clock 30, endpoint 83874278 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨697376530, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 697376530 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 9504 (mod 131072): B = 700768018 (mod 9663676416), clock 30, endpoint 28094060 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨700768018, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 700768018 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 9712 (mod 131072): B = 716103442 (mod 9663676416), clock 30, endpoint 9569621 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨716103442, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 716103442 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 9957 (mod 131072): B = 734166802 (mod 9663676416), clock 30, endpoint 9811010 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨734166802, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734166802 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 10125 (mod 131072): B = 746553106 (mod 9663676416), clock 30, endpoint 29929601 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨746553106, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 746553106 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 10144 (mod 131072): B = 747953938 (mod 9663676416), clock 30, endpoint 29985761 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨747953938, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 747953938 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 10331 (mod 131072): B = 761741074 (mod 9663676416), clock 30, endpoint 824539277 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨761741074, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 761741074 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 10410 (mod 131072): B = 767565586 (mod 9663676416), clock 30, endpoint 30772001 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨767565586, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767565586 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 10910 (mod 131072): B = 804429586 (mod 9663676416), clock 30, endpoint 32249891 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨804429586, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 804429586 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 10920 (mod 131072): B = 805166866 (mod 9663676416), clock 30, endpoint 10759817 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨805166866, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805166866 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 10977 (mod 131072): B = 809369362 (mod 9663676416), clock 30, endpoint 10815977 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨809369362, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 809369362 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 11146 (mod 131072): B = 821829394 (mod 9663676416), clock 30, endpoint 10982486 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨821829394, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 821829394 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 11330 (mod 131072): B = 835395346 (mod 9663676416), clock 30, endpoint 904265633 + 10460353203 z. -/
def route89 : Chain :=
  ⟨⟨835395346, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835395346 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 11419 (mod 131072): B = 841957138 (mod 9663676416), clock 30, endpoint 911368379 + 10460353203 z. -/
def route90 : Chain :=
  ⟨⟨841957138, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841957138 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 11434 (mod 131072): B = 843063058 (mod 9663676416), clock 30, endpoint 3755414 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨843063058, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843063058 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 11614 (mod 131072): B = 856334098 (mod 9663676416), clock 30, endpoint 34330763 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨856334098, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 856334098 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 11664 (mod 131072): B = 860020498 (mod 9663676416), clock 30, endpoint 34478552 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨860020498, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860020498 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 11678 (mod 131072): B = 861052690 (mod 9663676416), clock 30, endpoint 103559798 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨861052690, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861052690 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 11802 (mod 131072): B = 870194962 (mod 9663676416), clock 30, endpoint 34886450 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨870194962, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 870194962 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 11909 (mod 131072): B = 878083858 (mod 9663676416), clock 30, endpoint 35202719 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨878083858, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 878083858 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 11936 (mod 131072): B = 880074514 (mod 9663676416), clock 30, endpoint 11760842 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨880074514, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 880074514 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 11993 (mod 131072): B = 884277010 (mod 9663676416), clock 30, endpoint 11817002 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨884277010, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884277010 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 12053 (mod 131072): B = 888700690 (mod 9663676416), clock 30, endpoint 106885055 + 1162261467 z. -/
def route99 : Chain :=
  ⟨⟨888700690, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888700690 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 12057 (mod 131072): B = 888995602 (mod 9663676416), clock 30, endpoint 3960020 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨888995602, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 888995602 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 12123 (mod 131072): B = 893861650 (mod 9663676416), clock 30, endpoint 322517306 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨893861650, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893861650 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 12141 (mod 131072): B = 895188754 (mod 9663676416), clock 30, endpoint 107665382 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨895188754, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895188754 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 12235 (mod 131072): B = 902119186 (mod 9663676416), clock 30, endpoint 325496738 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨902119186, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 902119186 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 12387 (mod 131072): B = 913325842 (mod 9663676416), clock 30, endpoint 36615584 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨913325842, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913325842 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 12547 (mod 131072): B = 925122322 (mod 9663676416), clock 30, endpoint 111265526 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨925122322, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925122322 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 12783 (mod 131072): B = 942522130 (mod 9663676416), clock 30, endpoint 113358224 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨942522130, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 942522130 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 13573 (mod 131072): B = 1000767250 (mod 9663676416), clock 30, endpoint 1083270854 + 10460353203 z. -/
def route107 : Chain :=
  ⟨⟨1000767250, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1000767250 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 13784 (mod 131072): B = 1016323858 (mod 9663676416), clock 30, endpoint 13581605 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨1016323858, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016323858 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 13787 (mod 131072): B = 1016545042 (mod 9663676416), clock 30, endpoint 122261042 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨1016545042, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016545042 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 13971 (mod 131072): B = 1030110994 (mod 9663676416), clock 30, endpoint 41297546 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨1030110994, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030110994 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 13983 (mod 131072): B = 1030995730 (mod 9663676416), clock 30, endpoint 4592558 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨1030995730, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030995730 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 14026 (mod 131072): B = 1034166034 (mod 9663676416), clock 30, endpoint 373141019 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨1034166034, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1034166034 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 14536 (mod 131072): B = 1071767314 (mod 9663676416), clock 30, endpoint 128902691 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨1071767314, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1071767314 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 14723 (mod 131072): B = 1085554450 (mod 9663676416), clock 30, endpoint 391682648 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨1085554450, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1085554450 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 14764 (mod 131072): B = 1088577298 (mod 9663676416), clock 30, endpoint 14547161 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨1088577298, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1088577298 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 15031 (mod 131072): B = 1108262674 (mod 9663676416), clock 30, endpoint 133292027 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨1108262674, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108262674 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 15120 (mod 131072): B = 1114824466 (mod 9663676416), clock 30, endpoint 44693741 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨1114824466, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1114824466 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 15197 (mod 131072): B = 1120501522 (mod 9663676416), clock 30, endpoint 14973779 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨1120501522, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1120501522 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 15216 (mod 131072): B = 1121902354 (mod 9663676416), clock 30, endpoint 14992499 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨1121902354, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1121902354 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 15385 (mod 131072): B = 1134362386 (mod 9663676416), clock 30, endpoint 136431074 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨1134362386, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1134362386 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 15403 (mod 131072): B = 1135689490 (mod 9663676416), clock 30, endpoint 45530228 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨1135689490, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1135689490 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 15666 (mod 131072): B = 1155079954 (mod 9663676416), clock 30, endpoint 138922796 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨1155079954, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155079954 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 16070 (mod 131072): B = 1184866066 (mod 9663676416), clock 30, endpoint 5277971 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨1184866066, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184866066 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 16081 (mod 131072): B = 1185677074 (mod 9663676416), clock 30, endpoint 47534249 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨1185677074, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1185677074 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 16119 (mod 131072): B = 1188478738 (mod 9663676416), clock 30, endpoint 47646569 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨1188478738, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188478738 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 16131 (mod 131072): B = 1189363474 (mod 9663676416), clock 30, endpoint 47682038 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨1189363474, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1189363474 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 16353 (mod 131072): B = 1205731090 (mod 9663676416), clock 30, endpoint 5370914 + 43046721 z. -/
def route127 : Chain :=
  ⟨⟨1205731090, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205731090 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 16501 (mod 131072): B = 1216642834 (mod 9663676416), clock 30, endpoint 146327033 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨1216642834, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216642834 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 16570 (mod 131072): B = 1221730066 (mod 9663676416), clock 30, endpoint 1322449922 + 10460353203 z. -/
def route129 : Chain :=
  ⟨⟨1221730066, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1221730066 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 16891 (mod 131072): B = 1245396754 (mod 9663676416), clock 30, endpoint 149785301 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨1245396754, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1245396754 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 16922 (mod 131072): B = 1247682322 (mod 9663676416), clock 30, endpoint 150060188 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨1247682322, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1247682322 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 17117 (mod 131072): B = 1262059282 (mod 9663676416), clock 30, endpoint 151789322 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨1262059282, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1262059282 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 17193 (mod 131072): B = 1267662610 (mod 9663676416), clock 30, endpoint 152463242 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨1267662610, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1267662610 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 17195 (mod 131072): B = 1267810066 (mod 9663676416), clock 30, endpoint 16942331 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨1267810066, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1267810066 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 17282 (mod 131072): B = 1274224402 (mod 9663676416), clock 30, endpoint 153252434 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨1274224402, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1274224402 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 17307 (mod 131072): B = 1276067602 (mod 9663676416), clock 30, endpoint 460422353 + 3486784401 z. -/
def route136 : Chain :=
  ⟨⟨1276067602, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1276067602 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 17363 (mod 131072): B = 1280196370 (mod 9663676416), clock 30, endpoint 51323564 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨1280196370, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1280196370 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 17525 (mod 131072): B = 1292140306 (mod 9663676416), clock 30, endpoint 466221602 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨1292140306, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292140306 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 17925 (mod 131072): B = 1321631506 (mod 9663676416), clock 30, endpoint 158954141 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨1321631506, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321631506 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 17930 (mod 131072): B = 1322000146 (mod 9663676416), clock 30, endpoint 17666498 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨1322000146, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1322000146 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 17968 (mod 131072): B = 1324801810 (mod 9663676416), clock 30, endpoint 17703938 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨1324801810, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1324801810 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 18097 (mod 131072): B = 1334312722 (mod 9663676416), clock 30, endpoint 1444313936 + 10460353203 z. -/
def route142 : Chain :=
  ⟨⟨1334312722, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1334312722 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 18235 (mod 131072): B = 1344487186 (mod 9663676416), clock 30, endpoint 161703020 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨1344487186, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1344487186 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 18494 (mod 131072): B = 1363582738 (mod 9663676416), clock 30, endpoint 163999667 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨1363582738, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1363582738 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 18703 (mod 131072): B = 1378991890 (mod 9663676416), clock 30, endpoint 18428105 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨1378991890, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1378991890 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 18720 (mod 131072): B = 1380245266 (mod 9663676416), clock 30, endpoint 166003688 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨1380245266, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380245266 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 18721 (mod 131072): B = 1380318994 (mod 9663676416), clock 30, endpoint 55337519 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨1380318994, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1380318994 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 18929 (mod 131072): B = 1395654418 (mod 9663676416), clock 30, endpoint 18650774 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨1395654418, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1395654418 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 18989 (mod 131072): B = 1400078098 (mod 9663676416), clock 30, endpoint 168389003 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨1400078098, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1400078098 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 19059 (mod 131072): B = 1405239058 (mod 9663676416), clock 30, endpoint 507029159 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨1405239058, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1405239058 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 19128 (mod 131072): B = 1410326290 (mod 9663676416), clock 30, endpoint 56540522 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨1410326290, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1410326290 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 19295 (mod 131072): B = 1422638866 (mod 9663676416), clock 30, endpoint 6337127 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨1422638866, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1422638866 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 19361 (mod 131072): B = 1427504914 (mod 9663676416), clock 30, endpoint 57229220 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨1427504914, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427504914 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 19476 (mod 131072): B = 1435983634 (mod 9663676416), clock 30, endpoint 19189712 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨1435983634, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435983634 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 19630 (mod 131072): B = 1447337746 (mod 9663676416), clock 30, endpoint 19341443 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨1447337746, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447337746 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 19963 (mod 131072): B = 1471889170 (mod 9663676416), clock 30, endpoint 531077411 + 3486784401 z. -/
def route156 : Chain :=
  ⟨⟨1471889170, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1471889170 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 20114 (mod 131072): B = 1483022098 (mod 9663676416), clock 30, endpoint 178364774 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨1483022098, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1483022098 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 20598 (mod 131072): B = 1518706450 (mod 9663676416), clock 30, endpoint 60885524 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨1518706450, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518706450 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 20682 (mod 131072): B = 1524899602 (mod 9663676416), clock 30, endpoint 20377937 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨1524899602, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524899602 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 20862 (mod 131072): B = 1538170642 (mod 9663676416), clock 30, endpoint 61665851 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨1538170642, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1538170642 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 21153 (mod 131072): B = 1559625490 (mod 9663676416), clock 30, endpoint 20841995 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨1559625490, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559625490 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 21209 (mod 131072): B = 1563754258 (mod 9663676416), clock 30, endpoint 62691509 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨1563754258, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1563754258 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 21251 (mod 131072): B = 1566850834 (mod 9663676416), clock 30, endpoint 188446952 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨1566850834, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1566850834 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 21616 (mod 131072): B = 1593761554 (mod 9663676416), clock 30, endpoint 63894512 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨1593761554, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593761554 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 21832 (mod 131072): B = 1609686802 (mod 9663676416), clock 30, endpoint 64532963 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨1609686802, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609686802 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 21867 (mod 131072): B = 1612267282 (mod 9663676416), clock 30, endpoint 193909241 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨1612267282, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1612267282 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 21886 (mod 131072): B = 1613668114 (mod 9663676416), clock 30, endpoint 194077721 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨1613668114, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1613668114 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 22116 (mod 131072): B = 1630625554 (mod 9663676416), clock 30, endpoint 21790802 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨1630625554, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1630625554 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 22623 (mod 131072): B = 1668005650 (mod 9663676416), clock 30, endpoint 200612963 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨1668005650, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668005650 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 22625 (mod 131072): B = 1668153106 (mod 9663676416), clock 30, endpoint 22292300 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨1668153106, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668153106 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 22658 (mod 131072): B = 1670586130 (mod 9663676416), clock 30, endpoint 602769944 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨1670586130, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1670586130 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 22856 (mod 131072): B = 1685184274 (mod 9663676416), clock 30, endpoint 7506632 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨1685184274, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685184274 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 22867 (mod 131072): B = 1685995282 (mod 9663676416), clock 30, endpoint 67592198 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨1685995282, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1685995282 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 23001 (mod 131072): B = 1695874834 (mod 9663676416), clock 30, endpoint 22662758 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨1695874834, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1695874834 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 23130 (mod 131072): B = 1705385746 (mod 9663676416), clock 30, endpoint 205108706 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨1705385746, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1705385746 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 23186 (mod 131072): B = 1709514514 (mod 9663676416), clock 30, endpoint 616815830 + 3486784401 z. -/
def route176 : Chain :=
  ⟨⟨1709514514, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1709514514 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 23356 (mod 131072): B = 1722048274 (mod 9663676416), clock 30, endpoint 1864014545 + 10460353203 z. -/
def route177 : Chain :=
  ⟨⟨1722048274, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1722048274 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 23534 (mod 131072): B = 1735171858 (mod 9663676416), clock 30, endpoint 7729301 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨1735171858, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1735171858 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 23563 (mod 131072): B = 1737309970 (mod 9663676416), clock 30, endpoint 208948268 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨1737309970, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1737309970 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 23980 (mod 131072): B = 1768054546 (mod 9663676416), clock 30, endpoint 70881986 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨1768054546, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1768054546 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 24152 (mod 131072): B = 1780735762 (mod 9663676416), clock 30, endpoint 23796794 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨1780735762, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1780735762 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 24188 (mod 131072): B = 1783389970 (mod 9663676416), clock 30, endpoint 23832263 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨1783389970, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1783389970 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 24414 (mod 131072): B = 1800052498 (mod 9663676416), clock 30, endpoint 24054932 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨1800052498, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1800052498 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 24659 (mod 131072): B = 1818115858 (mod 9663676416), clock 30, endpoint 24296321 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨1818115858, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1818115858 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 24830 (mod 131072): B = 1830723346 (mod 9663676416), clock 30, endpoint 24464801 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨1830723346, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1830723346 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 24859 (mod 131072): B = 1832861458 (mod 9663676416), clock 30, endpoint 661321064 + 3486784401 z. -/
def route186 : Chain :=
  ⟨⟨1832861458, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832861458 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 24901 (mod 131072): B = 1835958034 (mod 9663676416), clock 30, endpoint 662438351 + 3486784401 z. -/
def route187 : Chain :=
  ⟨⟨1835958034, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1835958034 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 24939 (mod 131072): B = 1838759698 (mod 9663676416), clock 30, endpoint 663449231 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨1838759698, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1838759698 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 25053 (mod 131072): B = 1847164690 (mod 9663676416), clock 30, endpoint 74053541 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨1847164690, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1847164690 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 25058 (mod 131072): B = 1847533330 (mod 9663676416), clock 30, endpoint 666614873 + 3486784401 z. -/
def route190 : Chain :=
  ⟨⟨1847533330, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1847533330 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 25072 (mod 131072): B = 1848565522 (mod 9663676416), clock 30, endpoint 74109701 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨1848565522, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1848565522 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 25389 (mod 131072): B = 1871937298 (mod 9663676416), clock 30, endpoint 225140051 + 1162261467 z. -/
def route192 : Chain :=
  ⟨⟨1871937298, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1871937298 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 25392 (mod 131072): B = 1872158482 (mod 9663676416), clock 30, endpoint 225166655 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨1872158482, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1872158482 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 25790 (mod 131072): B = 1901502226 (mod 9663676416), clock 30, endpoint 76231955 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨1901502226, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1901502226 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 26064 (mod 131072): B = 1921703698 (mod 9663676416), clock 30, endpoint 77041838 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨1921703698, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921703698 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 26090 (mod 131072): B = 1923620626 (mod 9663676416), clock 30, endpoint 77118689 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨1923620626, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1923620626 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 26166 (mod 131072): B = 1929223954 (mod 9663676416), clock 30, endpoint 232029983 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨1929223954, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1929223954 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 26186 (mod 131072): B = 1930698514 (mod 9663676416), clock 30, endpoint 25800815 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨1930698514, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1930698514 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 26411 (mod 131072): B = 1947287314 (mod 9663676416), clock 30, endpoint 78067496 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨1947287314, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947287314 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 26466 (mod 131072): B = 1951342354 (mod 9663676416), clock 30, endpoint 78230063 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨1951342354, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1951342354 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 26768 (mod 131072): B = 1973608210 (mod 9663676416), clock 30, endpoint 79122710 + 387420489 z. -/
def route201 : Chain :=
  ⟨⟨1973608210, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973608210 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 26814 (mod 131072): B = 1976999698 (mod 9663676416), clock 30, endpoint 8806520 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨1976999698, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1976999698 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 26818 (mod 131072): B = 1977294610 (mod 9663676416), clock 30, endpoint 79270499 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨1977294610, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1977294610 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 26837 (mod 131072): B = 1978695442 (mod 9663676416), clock 30, endpoint 79326659 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨1978695442, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1978695442 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 26985 (mod 131072): B = 1989607186 (mod 9663676416), clock 30, endpoint 239292344 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨1989607186, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989607186 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 27089 (mod 131072): B = 1997274898 (mod 9663676416), clock 30, endpoint 80071517 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨1997274898, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1997274898 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 27103 (mod 131072): B = 1998307090 (mod 9663676416), clock 30, endpoint 8901434 + 43046721 z. -/
def route207 : Chain :=
  ⟨⟨1998307090, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1998307090 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 27145 (mod 131072): B = 2001403666 (mod 9663676416), clock 30, endpoint 240711122 + 1162261467 z. -/
def route208 : Chain :=
  ⟨⟨2001403666, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001403666 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 27146 (mod 131072): B = 2001477394 (mod 9663676416), clock 30, endpoint 80239997 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨2001477394, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2001477394 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 27185 (mod 131072): B = 2004352786 (mod 9663676416), clock 30, endpoint 26785091 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨2004352786, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004352786 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 27346 (mod 131072): B = 2016222994 (mod 9663676416), clock 30, endpoint 80831153 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨2016222994, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2016222994 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 27432 (mod 131072): B = 2022563602 (mod 9663676416), clock 30, endpoint 27028451 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨2022563602, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2022563602 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 27468 (mod 131072): B = 2025217810 (mod 9663676416), clock 30, endpoint 27063920 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨2025217810, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2025217810 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 27578 (mod 131072): B = 2033327890 (mod 9663676416), clock 30, endpoint 244550684 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨2033327890, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2033327890 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 27637 (mod 131072): B = 2037677842 (mod 9663676416), clock 30, endpoint 27230429 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨2037677842, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2037677842 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 27937 (mod 131072): B = 2059796242 (mod 9663676416), clock 30, endpoint 247734065 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨2059796242, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2059796242 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 28034 (mod 131072): B = 2066947858 (mod 9663676416), clock 30, endpoint 248594195 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨2066947858, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2066947858 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 28069 (mod 131072): B = 2069528338 (mod 9663676416), clock 30, endpoint 82968185 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨2069528338, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2069528338 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 28087 (mod 131072): B = 2070855442 (mod 9663676416), clock 30, endpoint 249064166 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨2070855442, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070855442 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 28483 (mod 131072): B = 2100051730 (mod 9663676416), clock 30, endpoint 84191879 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨2100051730, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2100051730 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 28539 (mod 131072): B = 2104180498 (mod 9663676416), clock 30, endpoint 253072208 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨2104180498, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2104180498 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 28844 (mod 131072): B = 2126667538 (mod 9663676416), clock 30, endpoint 85258919 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨2126667538, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126667538 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 28938 (mod 131072): B = 2133597970 (mod 9663676416), clock 30, endpoint 28512254 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨2133597970, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2133597970 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 29042 (mod 131072): B = 2141265682 (mod 9663676416), clock 30, endpoint 85844162 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨2141265682, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141265682 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 29058 (mod 131072): B = 2142445330 (mod 9663676416), clock 30, endpoint 773023088 + 3486784401 z. -/
def route225 : Chain :=
  ⟨⟨2142445330, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142445330 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 29076 (mod 131072): B = 2143772434 (mod 9663676416), clock 30, endpoint 9549407 + 43046721 z. -/
def route226 : Chain :=
  ⟨⟨2143772434, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143772434 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 29416 (mod 131072): B = 2168839954 (mod 9663676416), clock 30, endpoint 9661070 + 43046721 z. -/
def route227 : Chain :=
  ⟨⟨2168839954, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2168839954 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 29447 (mod 131072): B = 2171125522 (mod 9663676416), clock 30, endpoint 29013752 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨2171125522, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171125522 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 29528 (mod 131072): B = 2177097490 (mod 9663676416), clock 30, endpoint 9697853 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨2177097490, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177097490 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 29589 (mod 131072): B = 2181594898 (mod 9663676416), clock 30, endpoint 87460976 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨2181594898, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181594898 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 29701 (mod 131072): B = 2189852434 (mod 9663676416), clock 30, endpoint 790128209 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨2189852434, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2189852434 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 29787 (mod 131072): B = 2196193042 (mod 9663676416), clock 30, endpoint 264138662 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨2196193042, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2196193042 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 29835 (mod 131072): B = 2199731986 (mod 9663676416), clock 30, endpoint 793692884 + 3486784401 z. -/
def route233 : Chain :=
  ⟨⟨2199731986, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199731986 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 29868 (mod 131072): B = 2202165010 (mod 9663676416), clock 30, endpoint 9809516 + 43046721 z. -/
def route234 : Chain :=
  ⟨⟨2202165010, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202165010 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 29877 (mod 131072): B = 2202828562 (mod 9663676416), clock 30, endpoint 794810171 + 3486784401 z. -/
def route235 : Chain :=
  ⟨⟨2202828562, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202828562 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 30089 (mod 131072): B = 2218458898 (mod 9663676416), clock 30, endpoint 29646290 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨2218458898, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218458898 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 30148 (mod 131072): B = 2222808850 (mod 9663676416), clock 30, endpoint 29704421 + 129140163 z. -/
def route237 : Chain :=
  ⟨⟨2222808850, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2222808850 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 30255 (mod 131072): B = 2230697746 (mod 9663676416), clock 30, endpoint 804865754 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨2230697746, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230697746 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 30557 (mod 131072): B = 2252963602 (mod 9663676416), clock 30, endpoint 90322175 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨2252963602, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252963602 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 30650 (mod 131072): B = 2259820306 (mod 9663676416), clock 30, endpoint 815373560 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨2259820306, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259820306 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 31159 (mod 131072): B = 2297347858 (mod 9663676416), clock 30, endpoint 828914006 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨2297347858, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297347858 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 31164 (mod 131072): B = 2297716498 (mod 9663676416), clock 30, endpoint 30705446 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨2297716498, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297716498 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 31184 (mod 131072): B = 2299191058 (mod 9663676416), clock 30, endpoint 276526352 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨2299191058, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2299191058 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 31429 (mod 131072): B = 2317254418 (mod 9663676416), clock 30, endpoint 278698853 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨2317254418, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317254418 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 31518 (mod 131072): B = 2323816210 (mod 9663676416), clock 30, endpoint 93162683 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨2323816210, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323816210 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 31555 (mod 131072): B = 2326544146 (mod 9663676416), clock 30, endpoint 279816140 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨2326544146, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326544146 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 31556 (mod 131072): B = 2326617874 (mod 9663676416), clock 30, endpoint 839475029 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨2326617874, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326617874 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 31559 (mod 131072): B = 2326839058 (mod 9663676416), clock 30, endpoint 31094624 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨2326839058, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326839058 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 31794 (mod 131072): B = 2344165138 (mod 9663676416), clock 30, endpoint 93978479 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨2344165138, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344165138 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 31800 (mod 131072): B = 2344607506 (mod 9663676416), clock 30, endpoint 281988641 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨2344607506, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344607506 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 31896 (mod 131072): B = 2351685394 (mod 9663676416), clock 30, endpoint 94279970 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨2351685394, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351685394 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 32349 (mod 131072): B = 2385084178 (mod 9663676416), clock 30, endpoint 31872980 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨2385084178, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385084178 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 32365 (mod 131072): B = 2386263826 (mod 9663676416), clock 30, endpoint 860996081 + 3486784401 z. -/
def route253 : Chain :=
  ⟨⟨2386263826, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2386263826 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 32536 (mod 131072): B = 2398871314 (mod 9663676416), clock 30, endpoint 96171671 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨2398871314, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398871314 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 32598 (mod 131072): B = 2403442450 (mod 9663676416), clock 30, endpoint 96354929 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨2403442450, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403442450 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 32629 (mod 131072): B = 2405728018 (mod 9663676416), clock 30, endpoint 868019024 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨2405728018, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2405728018 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 32667 (mod 131072): B = 2408529682 (mod 9663676416), clock 30, endpoint 2607089699 + 10460353203 z. -/
def route257 : Chain :=
  ⟨⟨2408529682, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2408529682 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 32808 (mod 131072): B = 2418925330 (mod 9663676416), clock 30, endpoint 10775072 + 43046721 z. -/
def route258 : Chain :=
  ⟨⟨2418925330, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418925330 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 33251 (mod 131072): B = 2451586834 (mod 9663676416), clock 30, endpoint 2653696505 + 10460353203 z. -/
def route259 : Chain :=
  ⟨⟨2451586834, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2451586834 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 33321 (mod 131072): B = 2456747794 (mod 9663676416), clock 30, endpoint 98491961 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨2456747794, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2456747794 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 33405 (mod 131072): B = 2462940946 (mod 9663676416), clock 30, endpoint 32913416 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨2462940946, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2462940946 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 33428 (mod 131072): B = 2464636690 (mod 9663676416), clock 30, endpoint 32936078 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨2464636690, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2464636690 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 33649 (mod 131072): B = 2480930578 (mod 9663676416), clock 30, endpoint 99461459 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨2480930578, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2480930578 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 33857 (mod 131072): B = 2496266002 (mod 9663676416), clock 30, endpoint 33358754 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨2496266002, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2496266002 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 33875 (mod 131072): B = 2497593106 (mod 9663676416), clock 30, endpoint 100129466 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨2497593106, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2497593106 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 34052 (mod 131072): B = 2510642962 (mod 9663676416), clock 30, endpoint 11183627 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨2510642962, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2510642962 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 34187 (mod 131072): B = 2520596242 (mod 9663676416), clock 30, endpoint 909465023 + 3486784401 z. -/
def route267 : Chain :=
  ⟨⟨2520596242, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520596242 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 34328 (mod 131072): B = 2530991890 (mod 9663676416), clock 30, endpoint 33822812 + 129140163 z. -/
def route268 : Chain :=
  ⟨⟨2530991890, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530991890 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 34329 (mod 131072): B = 2531065618 (mod 9663676416), clock 30, endpoint 101471393 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨2531065618, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531065618 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 34335 (mod 131072): B = 2531507986 (mod 9663676416), clock 30, endpoint 11276570 + 43046721 z. -/
def route270 : Chain :=
  ⟨⟨2531507986, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531507986 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 34439 (mod 131072): B = 2539175698 (mod 9663676416), clock 30, endpoint 916168745 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨2539175698, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539175698 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 34496 (mod 131072): B = 2543378194 (mod 9663676416), clock 30, endpoint 101965007 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨2543378194, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2543378194 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 34609 (mod 131072): B = 2551709458 (mod 9663676416), clock 30, endpoint 306897032 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨2551709458, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551709458 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 34810 (mod 131072): B = 2566528786 (mod 9663676416), clock 30, endpoint 102893123 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨2566528786, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2566528786 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 35211 (mod 131072): B = 2596093714 (mod 9663676416), clock 30, endpoint 2810116577 + 10460353203 z. -/
def route275 : Chain :=
  ⟨⟨2596093714, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596093714 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 35348 (mod 131072): B = 2606194450 (mod 9663676416), clock 30, endpoint 34827779 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨2606194450, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2606194450 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 35353 (mod 131072): B = 2606563090 (mod 9663676416), clock 30, endpoint 11610902 + 43046721 z. -/
def route277 : Chain :=
  ⟨⟨2606563090, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2606563090 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 35517 (mod 131072): B = 2618654482 (mod 9663676416), clock 30, endpoint 34994288 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨2618654482, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2618654482 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 35800 (mod 131072): B = 2639519506 (mod 9663676416), clock 30, endpoint 35273117 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨2639519506, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2639519506 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 35893 (mod 131072): B = 2646376210 (mod 9663676416), clock 30, endpoint 954848126 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨2646376210, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2646376210 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 35947 (mod 131072): B = 2650357522 (mod 9663676416), clock 30, endpoint 106253849 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨2650357522, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650357522 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 35976 (mod 131072): B = 2652495634 (mod 9663676416), clock 30, endpoint 11815508 + 43046721 z. -/
def route282 : Chain :=
  ⟨⟨2652495634, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652495634 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 36002 (mod 131072): B = 2654412562 (mod 9663676416), clock 30, endpoint 319249250 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨2654412562, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2654412562 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 36042 (mod 131072): B = 2657361682 (mod 9663676416), clock 30, endpoint 106534649 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨2657361682, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2657361682 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 36173 (mod 131072): B = 2667020050 (mod 9663676416), clock 30, endpoint 106921856 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨2667020050, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2667020050 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 36411 (mod 131072): B = 2684567314 (mod 9663676416), clock 30, endpoint 968627990 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨2684567314, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2684567314 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 36506 (mod 131072): B = 2691571474 (mod 9663676416), clock 30, endpoint 107906132 + 387420489 z. -/
def route287 : Chain :=
  ⟨⟨2691571474, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2691571474 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 36720 (mod 131072): B = 2707349266 (mod 9663676416), clock 30, endpoint 108538670 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨2707349266, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707349266 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 36789 (mod 131072): B = 2712436498 (mod 9663676416), clock 30, endpoint 108742619 + 387420489 z. -/
def route289 : Chain :=
  ⟨⟨2712436498, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2712436498 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 36946 (mod 131072): B = 2724011794 (mod 9663676416), clock 30, endpoint 109206677 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨2724011794, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2724011794 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 36983 (mod 131072): B = 2726739730 (mod 9663676416), clock 30, endpoint 2951533100 + 10460353203 z. -/
def route291 : Chain :=
  ⟨⟨2726739730, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2726739730 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 37021 (mod 131072): B = 2729541394 (mod 9663676416), clock 30, endpoint 328285082 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨2729541394, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2729541394 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 37363 (mod 131072): B = 2754756370 (mod 9663676416), clock 30, endpoint 36813080 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨2754756370, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2754756370 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 37589 (mod 131072): B = 2771418898 (mod 9663676416), clock 30, endpoint 37035749 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨2771418898, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2771418898 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 37750 (mod 131072): B = 2783289106 (mod 9663676416), clock 30, endpoint 111583127 + 387420489 z. -/
def route295 : Chain :=
  ⟨⟨2783289106, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2783289106 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 37834 (mod 131072): B = 2789482258 (mod 9663676416), clock 30, endpoint 37277138 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨2789482258, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2789482258 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 37972 (mod 131072): B = 2799656722 (mod 9663676416), clock 30, endpoint 4157012 + 14348907 z. -/
def route297 : Chain :=
  ⟨⟨2799656722, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2799656722 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 38005 (mod 131072): B = 2802089746 (mod 9663676416), clock 30, endpoint 337010555 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨2802089746, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2802089746 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 38343 (mod 131072): B = 2827009810 (mod 9663676416), clock 30, endpoint 37778636 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨2827009810, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2827009810 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 38397 (mod 131072): B = 2830991122 (mod 9663676416), clock 30, endpoint 1021459673 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨2830991122, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2830991122 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 38628 (mod 131072): B = 2848022290 (mod 9663676416), clock 30, endpoint 38059436 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨2848022290, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2848022290 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 38664 (mod 131072): B = 2850676498 (mod 9663676416), clock 30, endpoint 38094905 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨2850676498, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2850676498 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 38687 (mod 131072): B = 2852372242 (mod 9663676416), clock 30, endpoint 38117567 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨2852372242, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2852372242 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 38890 (mod 131072): B = 2867339026 (mod 9663676416), clock 30, endpoint 38317574 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨2867339026, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2867339026 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 38908 (mod 131072): B = 2868666130 (mod 9663676416), clock 30, endpoint 115005926 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨2868666130, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2868666130 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 39019 (mod 131072): B = 2876849938 (mod 9663676416), clock 30, endpoint 346002050 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨2876849938, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2876849938 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 39080 (mod 131072): B = 2881347346 (mod 9663676416), clock 30, endpoint 38504774 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨2881347346, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2881347346 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 39258 (mod 131072): B = 2894470930 (mod 9663676416), clock 30, endpoint 116040449 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨2894470930, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2894470930 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 39342 (mod 131072): B = 2900664082 (mod 9663676416), clock 30, endpoint 38762912 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨2900664082, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2900664082 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 39368 (mod 131072): B = 2902581010 (mod 9663676416), clock 30, endpoint 12929510 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨2902581010, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2902581010 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 39734 (mod 131072): B = 2929565458 (mod 9663676416), clock 30, endpoint 352342205 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨2929565458, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2929565458 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 39786 (mod 131072): B = 2933399314 (mod 9663676416), clock 30, endpoint 117601103 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨2933399314, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2933399314 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 40093 (mod 131072): B = 2956033810 (mod 9663676416), clock 30, endpoint 1066576754 + 3486784401 z. -/
def route313 : Chain :=
  ⟨⟨2956033810, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2956033810 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 40360 (mod 131072): B = 2975719186 (mod 9663676416), clock 30, endpoint 39765908 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨2975719186, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2975719186 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 40376 (mod 131072): B = 2976898834 (mod 9663676416), clock 30, endpoint 1074105137 + 3486784401 z. -/
def route315 : Chain :=
  ⟨⟨2976898834, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2976898834 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 40724 (mod 131072): B = 3002556178 (mod 9663676416), clock 30, endpoint 13374848 + 43046721 z. -/
def route316 : Chain :=
  ⟨⟨3002556178, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3002556178 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 40776 (mod 131072): B = 3006390034 (mod 9663676416), clock 30, endpoint 40175777 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨3006390034, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006390034 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 40869 (mod 131072): B = 3013246738 (mod 9663676416), clock 30, endpoint 40267406 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨3013246738, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013246738 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 40891 (mod 131072): B = 3014868754 (mod 9663676416), clock 30, endpoint 362601731 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨3014868754, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3014868754 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 40892 (mod 131072): B = 3014942482 (mod 9663676416), clock 30, endpoint 40290068 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨3014942482, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3014942482 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 40941 (mod 131072): B = 3018555154 (mod 9663676416), clock 30, endpoint 3267405884 + 10460353203 z. -/
def route321 : Chain :=
  ⟨⟨3018555154, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3018555154 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 41080 (mod 131072): B = 3028803346 (mod 9663676416), clock 30, endpoint 121425887 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨3028803346, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3028803346 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 41095 (mod 131072): B = 3029909266 (mod 9663676416), clock 30, endpoint 40490075 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨3029909266, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3029909266 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 41112 (mod 131072): B = 3031162642 (mod 9663676416), clock 30, endpoint 364561418 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨3031162642, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3031162642 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 41293 (mod 131072): B = 3044507410 (mod 9663676416), clock 30, endpoint 366166406 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨3044507410, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3044507410 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 41470 (mod 131072): B = 3057557266 (mod 9663676416), clock 30, endpoint 122578643 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨3057557266, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3057557266 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 41488 (mod 131072): B = 3058884370 (mod 9663676416), clock 30, endpoint 367895540 + 1162261467 z. -/
def route327 : Chain :=
  ⟨⟨3058884370, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3058884370 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 41565 (mod 131072): B = 3064561426 (mod 9663676416), clock 30, endpoint 122859443 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨3064561426, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3064561426 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 41567 (mod 131072): B = 3064708882 (mod 9663676416), clock 30, endpoint 122865356 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨3064708882, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3064708882 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 41746 (mod 131072): B = 3077906194 (mod 9663676416), clock 30, endpoint 123394439 + 387420489 z. -/
def route330 : Chain :=
  ⟨⟨3077906194, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3077906194 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 41765 (mod 131072): B = 3079307026 (mod 9663676416), clock 30, endpoint 123450599 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨3079307026, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3079307026 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 41860 (mod 131072): B = 3086311186 (mod 9663676416), clock 30, endpoint 13747934 + 43046721 z. -/
def route332 : Chain :=
  ⟨⟨3086311186, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3086311186 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 41979 (mod 131072): B = 3095084818 (mod 9663676416), clock 30, endpoint 124083137 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨3095084818, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3095084818 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 42167 (mod 131072): B = 3108945682 (mod 9663676416), clock 30, endpoint 124638824 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨3108945682, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3108945682 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 42301 (mod 131072): B = 3118825234 (mod 9663676416), clock 30, endpoint 41678300 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨3118825234, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3118825234 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 42469 (mod 131072): B = 3131211538 (mod 9663676416), clock 30, endpoint 125531471 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨3131211538, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3131211538 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 42591 (mod 131072): B = 3140206354 (mod 9663676416), clock 30, endpoint 13988009 + 43046721 z. -/
def route337 : Chain :=
  ⟨⟨3140206354, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3140206354 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 42607 (mod 131072): B = 3141386002 (mod 9663676416), clock 30, endpoint 125939369 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨3141386002, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3141386002 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 42865 (mod 131072): B = 3160407826 (mod 9663676416), clock 30, endpoint 380105885 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨3160407826, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3160407826 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 42997 (mod 131072): B = 3170139922 (mod 9663676416), clock 30, endpoint 127092125 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨3170139922, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3170139922 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 43300 (mod 131072): B = 3192479506 (mod 9663676416), clock 30, endpoint 42662576 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨3192479506, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3192479506 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 43326 (mod 131072): B = 3194396434 (mod 9663676416), clock 30, endpoint 14229398 + 43046721 z. -/
def route342 : Chain :=
  ⟨⟨3194396434, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3194396434 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 43543 (mod 131072): B = 3210395410 (mod 9663676416), clock 30, endpoint 386117948 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨3210395410, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3210395410 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 43601 (mod 131072): B = 3214671634 (mod 9663676416), clock 30, endpoint 128877419 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨3214671634, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3214671634 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 44004 (mod 131072): B = 3244384018 (mod 9663676416), clock 30, endpoint 14452067 + 43046721 z. -/
def route345 : Chain :=
  ⟨⟨3244384018, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244384018 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 44114 (mod 131072): B = 3252494098 (mod 9663676416), clock 30, endpoint 391181204 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨3252494098, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252494098 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 44259 (mod 131072): B = 3263184658 (mod 9663676416), clock 30, endpoint 392466971 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨3263184658, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263184658 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 44280 (mod 131072): B = 3264732946 (mod 9663676416), clock 30, endpoint 43628132 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨3264732946, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3264732946 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 44410 (mod 131072): B = 3274317586 (mod 9663676416), clock 30, endpoint 131268647 + 387420489 z. -/
def route349 : Chain :=
  ⟨⟨3274317586, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274317586 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 44485 (mod 131072): B = 3279847186 (mod 9663676416), clock 30, endpoint 394470992 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨3279847186, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3279847186 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 44524 (mod 131072): B = 3282722578 (mod 9663676416), clock 30, endpoint 131605607 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨3282722578, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3282722578 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 44734 (mod 131072): B = 3298205458 (mod 9663676416), clock 30, endpoint 44075441 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨3298205458, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3298205458 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 44805 (mod 131072): B = 3303440146 (mod 9663676416), clock 30, endpoint 1191925631 + 3486784401 z. -/
def route353 : Chain :=
  ⟨⟨3303440146, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3303440146 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 45017 (mod 131072): B = 3319070482 (mod 9663676416), clock 30, endpoint 44354270 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨3319070482, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319070482 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 45053 (mod 131072): B = 3321724690 (mod 9663676416), clock 30, endpoint 44389739 + 129140163 z. -/
def route355 : Chain :=
  ⟨⟨3321724690, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3321724690 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 45071 (mod 131072): B = 3323051794 (mod 9663676416), clock 30, endpoint 133222421 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨3323051794, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323051794 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 45202 (mod 131072): B = 3332710162 (mod 9663676416), clock 30, endpoint 133609628 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨3332710162, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3332710162 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 45214 (mod 131072): B = 3333594898 (mod 9663676416), clock 30, endpoint 133645097 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨3333594898, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333594898 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 45239 (mod 131072): B = 3335438098 (mod 9663676416), clock 30, endpoint 401156975 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨3335438098, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3335438098 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 45409 (mod 131072): B = 3347971858 (mod 9663676416), clock 30, endpoint 1207993277 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨3347971858, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3347971858 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 45807 (mod 131072): B = 3377315602 (mod 9663676416), clock 30, endpoint 45132626 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨3377315602, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3377315602 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 45968 (mod 131072): B = 3389185810 (mod 9663676416), clock 30, endpoint 135873758 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨3389185810, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3389185810 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 46125 (mod 131072): B = 3400761106 (mod 9663676416), clock 30, endpoint 136337816 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨3400761106, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3400761106 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 46599 (mod 131072): B = 3435708178 (mod 9663676416), clock 30, endpoint 45912953 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨3435708178, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3435708178 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 46955 (mod 131072): B = 3461955346 (mod 9663676416), clock 30, endpoint 138791117 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨3461955346, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3461955346 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 46996 (mod 131072): B = 3464978194 (mod 9663676416), clock 30, endpoint 46304102 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨3464978194, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464978194 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 47032 (mod 131072): B = 3467632402 (mod 9663676416), clock 30, endpoint 46339571 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨3467632402, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3467632402 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 47050 (mod 131072): B = 3468959506 (mod 9663676416), clock 30, endpoint 139071917 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨3468959506, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468959506 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 47115 (mod 131072): B = 3473751826 (mod 9663676416), clock 30, endpoint 417792125 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨3473751826, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3473751826 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 47163 (mod 131072): B = 3477290770 (mod 9663676416), clock 30, endpoint 1254653273 + 3486784401 z. -/
def route370 : Chain :=
  ⟨⟨3477290770, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477290770 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 47172 (mod 131072): B = 3477954322 (mod 9663676416), clock 30, endpoint 15492503 + 43046721 z. -/
def route371 : Chain :=
  ⟨⟨3477954322, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477954322 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 47331 (mod 131072): B = 3489677074 (mod 9663676416), clock 30, endpoint 1259122421 + 3486784401 z. -/
def route372 : Chain :=
  ⟨⟨3489677074, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3489677074 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 47501 (mod 131072): B = 3502210834 (mod 9663676416), clock 30, endpoint 421214924 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨3502210834, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3502210834 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 47557 (mod 131072): B = 3506339602 (mod 9663676416), clock 30, endpoint 1265134484 + 3486784401 z. -/
def route374 : Chain :=
  ⟨⟨3506339602, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3506339602 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 47559 (mod 131072): B = 3506487058 (mod 9663676416), clock 30, endpoint 140576411 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨3506487058, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3506487058 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 47702 (mod 131072): B = 3517030162 (mod 9663676416), clock 30, endpoint 140999087 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨3517030162, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3517030162 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 47952 (mod 131072): B = 3535462162 (mod 9663676416), clock 30, endpoint 425214098 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨3535462162, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3535462162 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 47954 (mod 131072): B = 3535609618 (mod 9663676416), clock 30, endpoint 141743945 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨3535609618, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3535609618 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 47991 (mod 131072): B = 3538337554 (mod 9663676416), clock 30, endpoint 425559926 + 1162261467 z. -/
def route379 : Chain :=
  ⟨⟨3538337554, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538337554 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 48050 (mod 131072): B = 3542687506 (mod 9663676416), clock 30, endpoint 47342567 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨3542687506, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3542687506 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 48124 (mod 131072): B = 3548143378 (mod 9663676416), clock 30, endpoint 426739286 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨3548143378, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548143378 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 48302 (mod 131072): B = 3561266962 (mod 9663676416), clock 30, endpoint 15863618 + 43046721 z. -/
def route382 : Chain :=
  ⟨⟨3561266962, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561266962 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 48502 (mod 131072): B = 3576012562 (mod 9663676416), clock 30, endpoint 47787905 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨3576012562, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576012562 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 48544 (mod 131072): B = 3579109138 (mod 9663676416), clock 30, endpoint 143487857 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨3579109138, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3579109138 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 48559 (mod 131072): B = 3580215058 (mod 9663676416), clock 30, endpoint 47844065 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨3580215058, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3580215058 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 48694 (mod 131072): B = 3590168338 (mod 9663676416), clock 30, endpoint 1295381018 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨3590168338, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3590168338 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 48946 (mod 131072): B = 3608747794 (mod 9663676416), clock 30, endpoint 144676082 + 387420489 z. -/
def route387 : Chain :=
  ⟨⟨3608747794, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3608747794 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 48987 (mod 131072): B = 3611770642 (mod 9663676416), clock 30, endpoint 3909526256 + 10460353203 z. -/
def route388 : Chain :=
  ⟨⟨3611770642, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3611770642 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 49090 (mod 131072): B = 3619364626 (mod 9663676416), clock 30, endpoint 435305144 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨3619364626, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3619364626 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 49197 (mod 131072): B = 3627253522 (mod 9663676416), clock 30, endpoint 436253951 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨3627253522, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3627253522 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 49210 (mod 131072): B = 3628211986 (mod 9663676416), clock 30, endpoint 145456409 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨3628211986, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628211986 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 49351 (mod 131072): B = 3638607634 (mod 9663676416), clock 30, endpoint 48624392 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨3638607634, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3638607634 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 49424 (mod 131072): B = 3643989778 (mod 9663676416), clock 30, endpoint 146088947 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨3643989778, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643989778 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 49763 (mod 131072): B = 3668983570 (mod 9663676416), clock 30, endpoint 441272873 + 1162261467 z. -/
def route394 : Chain :=
  ⟨⟨3668983570, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3668983570 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 49935 (mod 131072): B = 3681664786 (mod 9663676416), clock 30, endpoint 147599354 + 387420489 z. -/
def route395 : Chain :=
  ⟨⟨3681664786, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3681664786 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 50181 (mod 131072): B = 3699801874 (mod 9663676416), clock 30, endpoint 444979424 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨3699801874, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3699801874 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 50276 (mod 131072): B = 3706806034 (mod 9663676416), clock 30, endpoint 49535759 + 129140163 z. -/
def route397 : Chain :=
  ⟨⟨3706806034, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706806034 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 50357 (mod 131072): B = 3712778002 (mod 9663676416), clock 30, endpoint 446540078 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨3712778002, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3712778002 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 50486 (mod 131072): B = 3722288914 (mod 9663676416), clock 30, endpoint 447683966 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨3722288914, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722288914 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 50557 (mod 131072): B = 3727523602 (mod 9663676416), clock 30, endpoint 49812617 + 129140163 z. -/
def route400 : Chain :=
  ⟨⟨3727523602, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3727523602 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 50930 (mod 131072): B = 3755024146 (mod 9663676416), clock 30, endpoint 451621070 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨3755024146, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3755024146 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 50954 (mod 131072): B = 3756793618 (mod 9663676416), clock 30, endpoint 50203766 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨3756793618, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3756793618 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 50959 (mod 131072): B = 3757162258 (mod 9663676416), clock 30, endpoint 16736231 + 43046721 z. -/
def route403 : Chain :=
  ⟨⟨3757162258, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3757162258 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 50990 (mod 131072): B = 3759447826 (mod 9663676416), clock 30, endpoint 50239235 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨3759447826, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3759447826 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 51063 (mod 131072): B = 3764829970 (mod 9663676416), clock 30, endpoint 1358401286 + 3486784401 z. -/
def route405 : Chain :=
  ⟨⟨3764829970, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3764829970 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 51088 (mod 131072): B = 3766673170 (mod 9663676416), clock 30, endpoint 453022112 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨3766673170, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3766673170 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 51101 (mod 131072): B = 3767631634 (mod 9663676416), clock 30, endpoint 151045796 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨3767631634, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767631634 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 51440 (mod 131072): B = 3792625426 (mod 9663676416), clock 30, endpoint 456143420 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨3792625426, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3792625426 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 51517 (mod 131072): B = 3798302482 (mod 9663676416), clock 30, endpoint 152275403 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨3798302482, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3798302482 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 51556 (mod 131072): B = 3801177874 (mod 9663676416), clock 30, endpoint 50796893 + 129140163 z. -/
def route410 : Chain :=
  ⟨⟨3801177874, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3801177874 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 51578 (mod 131072): B = 3802799890 (mod 9663676416), clock 30, endpoint 457367114 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨3802799890, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3802799890 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 51698 (mod 131072): B = 3811647250 (mod 9663676416), clock 30, endpoint 152810399 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨3811647250, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3811647250 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 51742 (mod 131072): B = 3814891282 (mod 9663676416), clock 30, endpoint 458821361 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨3814891282, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3814891282 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 51744 (mod 131072): B = 3815038738 (mod 9663676416), clock 30, endpoint 50982122 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨3815038738, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3815038738 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 51949 (mod 131072): B = 3830152978 (mod 9663676416), clock 30, endpoint 460656902 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨3830152978, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3830152978 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 52083 (mod 131072): B = 3840032530 (mod 9663676416), clock 30, endpoint 153948377 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨3840032530, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3840032530 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 52091 (mod 131072): B = 3840622354 (mod 9663676416), clock 30, endpoint 461916065 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨3840622354, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3840622354 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 52255 (mod 131072): B = 3852713746 (mod 9663676416), clock 30, endpoint 51485591 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨3852713746, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3852713746 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 52309 (mod 131072): B = 3856695058 (mod 9663676416), clock 30, endpoint 154616384 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨3856695058, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3856695058 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 52666 (mod 131072): B = 3883015954 (mod 9663676416), clock 30, endpoint 155671598 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨3883015954, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3883015954 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 52949 (mod 131072): B = 3903880978 (mod 9663676416), clock 30, endpoint 156508085 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨3903880978, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903880978 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 53175 (mod 131072): B = 3920543506 (mod 9663676416), clock 30, endpoint 157176092 + 387420489 z. -/
def route422 : Chain :=
  ⟨⟨3920543506, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3920543506 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 53309 (mod 131072): B = 3930423058 (mod 9663676416), clock 30, endpoint 52524056 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨3930423058, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3930423058 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 53432 (mod 131072): B = 3939491602 (mod 9663676416), clock 30, endpoint 157935728 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨3939491602, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3939491602 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 53451 (mod 131072): B = 3940892434 (mod 9663676416), clock 30, endpoint 157991888 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨3940892434, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3940892434 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 53495 (mod 131072): B = 3944136466 (mod 9663676416), clock 30, endpoint 474365828 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨3944136466, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944136466 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 53496 (mod 131072): B = 3944210194 (mod 9663676416), clock 30, endpoint 158124899 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨3944210194, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3944210194 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 53508 (mod 131072): B = 3945094930 (mod 9663676416), clock 30, endpoint 17573375 + 43046721 z. -/
def route428 : Chain :=
  ⟨⟨3945094930, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3945094930 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 53557 (mod 131072): B = 3948707602 (mod 9663676416), clock 30, endpoint 474915602 + 1162261467 z. -/
def route429 : Chain :=
  ⟨⟨3948707602, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3948707602 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 53762 (mod 131072): B = 3963821842 (mod 9663676416), clock 30, endpoint 1430200226 + 3486784401 z. -/
def route430 : Chain :=
  ⟨⟨3963821842, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3963821842 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 54006 (mod 131072): B = 3981811474 (mod 9663676416), clock 30, endpoint 53210783 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨3981811474, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3981811474 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 54270 (mod 131072): B = 4001275666 (mod 9663676416), clock 30, endpoint 53470892 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨4001275666, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4001275666 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 54289 (mod 131072): B = 4002676498 (mod 9663676416), clock 30, endpoint 53489612 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨4002676498, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4002676498 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 54419 (mod 131072): B = 4012261138 (mod 9663676416), clock 30, endpoint 160853087 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨4012261138, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4012261138 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 54667 (mod 131072): B = 4030545682 (mod 9663676416), clock 30, endpoint 484758362 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨4030545682, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4030545682 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 54739 (mod 131072): B = 4035854098 (mod 9663676416), clock 30, endpoint 485396813 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨4035854098, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4035854098 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 54741 (mod 131072): B = 4036001554 (mod 9663676416), clock 30, endpoint 53934950 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨4036001554, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4036001554 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 55021 (mod 131072): B = 4056645394 (mod 9663676416), clock 30, endpoint 1463692214 + 3486784401 z. -/
def route438 : Chain :=
  ⟨⟨4056645394, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4056645394 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 55023 (mod 131072): B = 4056792850 (mod 9663676416), clock 30, endpoint 162638381 + 387420489 z. -/
def route439 : Chain :=
  ⟨⟨4056792850, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4056792850 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 55418 (mod 131072): B = 4085915410 (mod 9663676416), clock 30, endpoint 163805915 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨4085915410, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4085915410 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 55420 (mod 131072): B = 4086062866 (mod 9663676416), clock 30, endpoint 163811828 + 387420489 z. -/
def route441 : Chain :=
  ⟨⟨4086062866, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4086062866 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 55474 (mod 131072): B = 4090044178 (mod 9663676416), clock 30, endpoint 491914316 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨4090044178, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4090044178 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 55514 (mod 131072): B = 4092993298 (mod 9663676416), clock 30, endpoint 54696557 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨4092993298, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4092993298 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 55675 (mod 131072): B = 4104863506 (mod 9663676416), clock 30, endpoint 164565551 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨4104863506, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4104863506 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 55702 (mod 131072): B = 4106854162 (mod 9663676416), clock 30, endpoint 54881786 + 129140163 z. -/
def route445 : Chain :=
  ⟨⟨4106854162, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4106854162 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 55816 (mod 131072): B = 4115259154 (mod 9663676416), clock 30, endpoint 54994106 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨4115259154, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4115259154 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 55920 (mod 131072): B = 4122926866 (mod 9663676416), clock 30, endpoint 165289718 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨4122926866, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4122926866 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 55939 (mod 131072): B = 4124327698 (mod 9663676416), clock 30, endpoint 165345878 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨4124327698, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4124327698 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 56221 (mod 131072): B = 4145118994 (mod 9663676416), clock 30, endpoint 498538226 + 1162261467 z. -/
def route449 : Chain :=
  ⟨⟨4145118994, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4145118994 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 56290 (mod 131072): B = 4150206226 (mod 9663676416), clock 30, endpoint 499150073 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨4150206226, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4150206226 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 56341 (mod 131072): B = 4153966354 (mod 9663676416), clock 30, endpoint 166534103 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨4153966354, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4153966354 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 56410 (mod 131072): B = 4159053586 (mod 9663676416), clock 30, endpoint 166738052 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨4159053586, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4159053586 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 56444 (mod 131072): B = 4161560338 (mod 9663676416), clock 30, endpoint 18537617 + 43046721 z. -/
def route453 : Chain :=
  ⟨⟨4161560338, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161560338 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 56455 (mod 131072): B = 4162371346 (mod 9663676416), clock 30, endpoint 166871063 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨4162371346, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4162371346 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 56724 (mod 131072): B = 4182204178 (mod 9663676416), clock 30, endpoint 55888724 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨4182204178, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4182204178 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 56815 (mod 131072): B = 4188913426 (mod 9663676416), clock 30, endpoint 55978382 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨4188913426, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4188913426 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 56888 (mod 131072): B = 4194295570 (mod 9663676416), clock 30, endpoint 168150917 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨4194295570, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4194295570 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 57324 (mod 131072): B = 4226440978 (mod 9663676416), clock 30, endpoint 56479880 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨4226440978, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4226440978 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 57514 (mod 131072): B = 4240449298 (mod 9663676416), clock 30, endpoint 56667080 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨4240449298, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240449298 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 57761 (mod 131072): B = 4258660114 (mod 9663676416), clock 30, endpoint 170731316 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨4258660114, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4258660114 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 57776 (mod 131072): B = 4259766034 (mod 9663676416), clock 30, endpoint 56925218 + 129140163 z. -/
def route461 : Chain :=
  ⟨⟨4259766034, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4259766034 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 58020 (mod 131072): B = 4277755666 (mod 9663676416), clock 30, endpoint 171496865 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨4277755666, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4277755666 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 58220 (mod 131072): B = 4292501266 (mod 9663676416), clock 30, endpoint 172088021 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨4292501266, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4292501266 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 58247 (mod 131072): B = 4294491922 (mod 9663676416), clock 30, endpoint 57389276 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨4294491922, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4294491922 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 58394 (mod 131072): B = 4305329938 (mod 9663676416), clock 30, endpoint 517806980 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨4305329938, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4305329938 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 58565 (mod 131072): B = 4317937426 (mod 9663676416), clock 30, endpoint 173107766 + 387420489 z. -/
def route466 : Chain :=
  ⟨⟨4317937426, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317937426 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 58568 (mod 131072): B = 4318158610 (mod 9663676416), clock 30, endpoint 57705545 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨4318158610, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4318158610 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 58584 (mod 131072): B = 4319338258 (mod 9663676416), clock 30, endpoint 1558475336 + 3486784401 z. -/
def route468 : Chain :=
  ⟨⟨4319338258, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4319338258 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 58700 (mod 131072): B = 4327890706 (mod 9663676416), clock 30, endpoint 173506799 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨4327890706, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4327890706 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 58794 (mod 131072): B = 4334821138 (mod 9663676416), clock 30, endpoint 57928214 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨4334821138, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4334821138 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 58820 (mod 131072): B = 4336738066 (mod 9663676416), clock 30, endpoint 19317944 + 43046721 z. -/
def route471 : Chain :=
  ⟨⟨4336738066, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4336738066 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 59103 (mod 131072): B = 4357603090 (mod 9663676416), clock 30, endpoint 19410887 + 43046721 z. -/
def route472 : Chain :=
  ⟨⟨4357603090, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4357603090 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 59162 (mod 131072): B = 4361953042 (mod 9663676416), clock 30, endpoint 174872369 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨4361953042, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4361953042 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 59210 (mod 131072): B = 4365491986 (mod 9663676416), clock 30, endpoint 58338083 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨4365491986, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4365491986 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 59376 (mod 131072): B = 4377730834 (mod 9663676416), clock 30, endpoint 175504907 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨4377730834, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4377730834 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 59671 (mod 131072): B = 4399480594 (mod 9663676416), clock 30, endpoint 176376863 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨4399480594, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4399480594 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 59698 (mod 131072): B = 4401471250 (mod 9663676416), clock 30, endpoint 58818890 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨4401471250, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4401471250 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 59724 (mod 131072): B = 4403388178 (mod 9663676416), clock 30, endpoint 19614836 + 43046721 z. -/
def route478 : Chain :=
  ⟨⟨4403388178, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4403388178 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 59931 (mod 131072): B = 4418649874 (mod 9663676416), clock 30, endpoint 1594308296 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨4418649874, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4418649874 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 60225 (mod 131072): B = 4440325906 (mod 9663676416), clock 30, endpoint 178014368 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨4440325906, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4440325906 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 60406 (mod 131072): B = 4453670674 (mod 9663676416), clock 30, endpoint 178549364 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨4453670674, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4453670674 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 60413 (mod 131072): B = 4454186770 (mod 9663676416), clock 30, endpoint 178570055 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨4454186770, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4454186770 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 60425 (mod 131072): B = 4455071506 (mod 9663676416), clock 30, endpoint 178605524 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨4455071506, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4455071506 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 60456 (mod 131072): B = 4457357074 (mod 9663676416), clock 30, endpoint 59565719 + 129140163 z. -/
def route484 : Chain :=
  ⟨⟨4457357074, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4457357074 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 60651 (mod 131072): B = 4471734034 (mod 9663676416), clock 30, endpoint 179273531 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨4471734034, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4471734034 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 60795 (mod 131072): B = 4482350866 (mod 9663676416), clock 30, endpoint 539097491 + 1162261467 z. -/
def route486 : Chain :=
  ⟨⟨4482350866, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4482350866 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 60960 (mod 131072): B = 4494515986 (mod 9663676416), clock 30, endpoint 180186869 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨4494515986, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4494515986 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 60961 (mod 131072): B = 4494589714 (mod 9663676416), clock 30, endpoint 60063275 + 129140163 z. -/
def route488 : Chain :=
  ⟨⟨4494589714, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4494589714 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 61040 (mod 131072): B = 4500414226 (mod 9663676416), clock 30, endpoint 541269992 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨4500414226, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4500414226 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 61076 (mod 131072): B = 4503068434 (mod 9663676416), clock 30, endpoint 180529742 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨4503068434, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4503068434 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 61225 (mod 131072): B = 4514053906 (mod 9663676416), clock 30, endpoint 60323384 + 129140163 z. -/
def route491 : Chain :=
  ⟨⟨4514053906, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4514053906 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 61299 (mod 131072): B = 4519509778 (mod 9663676416), clock 30, endpoint 543566639 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨4519509778, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4519509778 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 61317 (mod 131072): B = 4520836882 (mod 9663676416), clock 30, endpoint 181242083 + 387420489 z. -/
def route493 : Chain :=
  ⟨⟨4520836882, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4520836882 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 61525 (mod 131072): B = 4536172306 (mod 9663676416), clock 30, endpoint 545570660 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨4536172306, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4536172306 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 61637 (mod 131072): B = 4544429842 (mod 9663676416), clock 30, endpoint 546563801 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨4544429842, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4544429842 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 61657 (mod 131072): B = 4545904402 (mod 9663676416), clock 30, endpoint 182247050 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨4545904402, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4545904402 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 61983 (mod 131072): B = 4569939730 (mod 9663676416), clock 30, endpoint 61070213 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨4569939730, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4569939730 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 62100 (mod 131072): B = 4578565906 (mod 9663676416), clock 30, endpoint 20395163 + 43046721 z. -/
def route498 : Chain :=
  ⟨⟨4578565906, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4578565906 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 62148 (mod 131072): B = 4582104850 (mod 9663676416), clock 30, endpoint 551095022 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨4582104850, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4582104850 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 62205 (mod 131072): B = 4586307346 (mod 9663676416), clock 30, endpoint 61288940 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨4586307346, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4586307346 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 62392 (mod 131072): B = 4600094482 (mod 9663676416), clock 30, endpoint 184419551 + 387420489 z. -/
def route501 : Chain :=
  ⟨⟨4600094482, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4600094482 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 62429 (mod 131072): B = 4602822418 (mod 9663676416), clock 30, endpoint 553586744 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨4602822418, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4602822418 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 62526 (mod 131072): B = 4609974034 (mod 9663676416), clock 30, endpoint 61605209 + 129140163 z. -/
def route503 : Chain :=
  ⟨⟨4609974034, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4609974034 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 62690 (mod 131072): B = 4622065426 (mod 9663676416), clock 30, endpoint 555901121 + 1162261467 z. -/
def route504 : Chain :=
  ⟨⟨4622065426, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622065426 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 62752 (mod 131072): B = 4626636562 (mod 9663676416), clock 30, endpoint 61827878 + 129140163 z. -/
def route505 : Chain :=
  ⟨⟨4626636562, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4626636562 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 62768 (mod 131072): B = 4627816210 (mod 9663676416), clock 30, endpoint 1669778327 + 3486784401 z. -/
def route506 : Chain :=
  ⟨⟨4627816210, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4627816210 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 62938 (mod 131072): B = 4640349970 (mod 9663676416), clock 30, endpoint 558100226 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨4640349970, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4640349970 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 62951 (mod 131072): B = 4641308434 (mod 9663676416), clock 30, endpoint 20674649 + 43046721 z. -/
def route508 : Chain :=
  ⟨⟨4641308434, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4641308434 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 63279 (mod 131072): B = 4665491218 (mod 9663676416), clock 30, endpoint 187041332 + 387420489 z. -/
def route509 : Chain :=
  ⟨⟨4665491218, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4665491218 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 63333 (mod 131072): B = 4669472530 (mod 9663676416), clock 30, endpoint 5054425454 + 10460353203 z. -/
def route510 : Chain :=
  ⟨⟨4669472530, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4669472530 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 63505 (mod 131072): B = 4682153746 (mod 9663676416), clock 30, endpoint 187709339 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨4682153746, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4682153746 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 63629 (mod 131072): B = 4691296018 (mod 9663676416), clock 30, endpoint 188075855 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨4691296018, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691296018 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 63713 (mod 131072): B = 4697489170 (mod 9663676416), clock 30, endpoint 62774714 + 129140163 z. -/
def route513 : Chain :=
  ⟨⟨4697489170, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4697489170 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 63714 (mod 131072): B = 4697562898 (mod 9663676416), clock 30, endpoint 1694943866 + 3486784401 z. -/
def route514 : Chain :=
  ⟨⟨4697562898, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4697562898 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 63862 (mod 131072): B = 4708474642 (mod 9663676416), clock 30, endpoint 188764553 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨4708474642, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4708474642 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 64018 (mod 131072): B = 4719976210 (mod 9663676416), clock 30, endpoint 567676964 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨4719976210, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4719976210 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 64466 (mod 131072): B = 4753006354 (mod 9663676416), clock 30, endpoint 190549847 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨4753006354, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4753006354 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 65089 (mod 131072): B = 4798938898 (mod 9663676416), clock 30, endpoint 192391301 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨4798938898, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4798938898 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 65243 (mod 131072): B = 4810293010 (mod 9663676416), clock 30, endpoint 578539469 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨4810293010, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4810293010 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 66113 (mod 131072): B = 4874436370 (mod 9663676416), clock 30, endpoint 21713114 + 43046721 z. -/
def route520 : Chain :=
  ⟨⟨4874436370, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4874436370 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 66242 (mod 131072): B = 4883947282 (mod 9663676416), clock 30, endpoint 587397953 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨4883947282, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4883947282 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 66267 (mod 131072): B = 4885790482 (mod 9663676416), clock 30, endpoint 1762858910 + 3486784401 z. -/
def route522 : Chain :=
  ⟨⟨4885790482, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4885790482 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 66293 (mod 131072): B = 4887707410 (mod 9663676416), clock 30, endpoint 195950063 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨4887707410, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4887707410 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 66335 (mod 131072): B = 4890803986 (mod 9663676416), clock 30, endpoint 196074209 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨4890803986, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4890803986 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 66339 (mod 131072): B = 4891098898 (mod 9663676416), clock 30, endpoint 21787337 + 43046721 z. -/
def route525 : Chain :=
  ⟨⟨4891098898, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4891098898 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 66628 (mod 131072): B = 4912406290 (mod 9663676416), clock 30, endpoint 21882251 + 43046721 z. -/
def route526 : Chain :=
  ⟨⟨4912406290, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4912406290 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 66770 (mod 131072): B = 4922875666 (mod 9663676416), clock 30, endpoint 592079915 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨4922875666, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4922875666 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 66993 (mod 131072): B = 4939317010 (mod 9663676416), clock 30, endpoint 66006371 + 129140163 z. -/
def route528 : Chain :=
  ⟨⟨4939317010, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4939317010 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 67162 (mod 131072): B = 4951777042 (mod 9663676416), clock 30, endpoint 66172880 + 129140163 z. -/
def route529 : Chain :=
  ⟨⟨4951777042, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4951777042 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 67178 (mod 131072): B = 4952956690 (mod 9663676416), clock 30, endpoint 16083840431 + 31381059609 z. -/
def route530 : Chain :=
  ⟨⟨4952956690, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4952956690 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 67219 (mod 131072): B = 4955979538 (mod 9663676416), clock 30, endpoint 66229040 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨4955979538, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4955979538 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 67236 (mod 131072): B = 4957232914 (mod 9663676416), clock 30, endpoint 596212103 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨4957232914, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4957232914 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 67359 (mod 131072): B = 4966301458 (mod 9663676416), clock 30, endpoint 22122326 + 43046721 z. -/
def route533 : Chain :=
  ⟨⟨4966301458, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4966301458 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 67463 (mod 131072): B = 4973969170 (mod 9663676416), clock 30, endpoint 199408331 + 387420489 z. -/
def route534 : Chain :=
  ⟨⟨4973969170, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4973969170 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 67532 (mod 131072): B = 4979056402 (mod 9663676416), clock 30, endpoint 22179143 + 43046721 z. -/
def route535 : Chain :=
  ⟨⟨4979056402, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4979056402 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 67594 (mod 131072): B = 4983627538 (mod 9663676416), clock 30, endpoint 199795538 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨4983627538, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4983627538 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 67870 (mod 131072): B = 5003976466 (mod 9663676416), clock 30, endpoint 200611334 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨5003976466, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5003976466 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 68369 (mod 131072): B = 5040766738 (mod 9663676416), clock 30, endpoint 202086272 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨5040766738, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5040766738 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 68485 (mod 131072): B = 5049319186 (mod 9663676416), clock 30, endpoint 607287422 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨5049319186, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5049319186 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 68595 (mod 131072): B = 5057429266 (mod 9663676416), clock 30, endpoint 202754279 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨5057429266, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5057429266 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 68879 (mod 131072): B = 5078368018 (mod 9663676416), clock 30, endpoint 67864574 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨5078368018, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5078368018 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 68936 (mod 131072): B = 5082570514 (mod 9663676416), clock 30, endpoint 67920734 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨5082570514, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5082570514 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 69105 (mod 131072): B = 5095030546 (mod 9663676416), clock 30, endpoint 68087243 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨5095030546, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5095030546 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 69157 (mod 131072): B = 5098864402 (mod 9663676416), clock 30, endpoint 16557649607 + 31381059609 z. -/
def route544 : Chain :=
  ⟨⟨5098864402, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5098864402 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 69347 (mod 131072): B = 5112872722 (mod 9663676416), clock 30, endpoint 204977027 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨5112872722, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5112872722 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 69365 (mod 131072): B = 5114199826 (mod 9663676416), clock 30, endpoint 615090692 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨5114199826, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5114199826 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 69393 (mod 131072): B = 5116264210 (mod 9663676416), clock 30, endpoint 22790333 + 43046721 z. -/
def route547 : Chain :=
  ⟨⟨5116264210, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5116264210 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 69421 (mod 131072): B = 5118328594 (mod 9663676416), clock 30, endpoint 1846761788 + 3486784401 z. -/
def route548 : Chain :=
  ⟨⟨5118328594, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5118328594 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 69424 (mod 131072): B = 5118549778 (mod 9663676416), clock 30, endpoint 68401541 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨5118549778, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5118549778 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 69564 (mod 131072): B = 5128871698 (mod 9663676416), clock 30, endpoint 22846493 + 43046721 z. -/
def route550 : Chain :=
  ⟨⟨5128871698, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5128871698 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 69573 (mod 131072): B = 5129535250 (mod 9663676416), clock 30, endpoint 205645034 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨5129535250, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5129535250 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 69619 (mod 131072): B = 5132926738 (mod 9663676416), clock 30, endpoint 22864556 + 43046721 z. -/
def route552 : Chain :=
  ⟨⟨5132926738, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5132926738 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 69691 (mod 131072): B = 5138235154 (mod 9663676416), clock 30, endpoint 5561833025 + 10460353203 z. -/
def route553 : Chain :=
  ⟨⟨5138235154, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5138235154 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 70177 (mod 131072): B = 5174066962 (mod 9663676416), clock 30, endpoint 207430328 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨5174066962, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5174066962 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 70377 (mod 131072): B = 5188812562 (mod 9663676416), clock 30, endpoint 208021484 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨5188812562, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5188812562 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 70603 (mod 131072): B = 5205475090 (mod 9663676416), clock 30, endpoint 208689491 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨5205475090, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5205475090 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 70848 (mod 131072): B = 5223538450 (mod 9663676416), clock 30, endpoint 209413658 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨5223538450, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5223538450 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 70867 (mod 131072): B = 5224939282 (mod 9663676416), clock 30, endpoint 209469818 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨5224939282, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5224939282 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 70936 (mod 131072): B = 5230026514 (mod 9663676416), clock 30, endpoint 209673767 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨5230026514, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5230026514 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 70951 (mod 131072): B = 5231132434 (mod 9663676416), clock 30, endpoint 69906035 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨5231132434, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5231132434 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 71170 (mod 131072): B = 5247278866 (mod 9663676416), clock 30, endpoint 1893288779 + 3486784401 z. -/
def route561 : Chain :=
  ⟨⟨5247278866, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5247278866 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 71177 (mod 131072): B = 5247794962 (mod 9663676416), clock 30, endpoint 70128704 + 129140163 z. -/
def route562 : Chain :=
  ⟨⟨5247794962, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5247794962 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 71367 (mod 131072): B = 5261803282 (mod 9663676416), clock 30, endpoint 70315904 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨5261803282, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5261803282 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 71421 (mod 131072): B = 5265784594 (mod 9663676416), clock 30, endpoint 211107323 + 387420489 z. -/
def route564 : Chain :=
  ⟨⟨5265784594, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5265784594 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 71482 (mod 131072): B = 5270282002 (mod 9663676416), clock 30, endpoint 633862874 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨5270282002, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5270282002 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 71616 (mod 131072): B = 5280161554 (mod 9663676416), clock 30, endpoint 635051099 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨5280161554, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5280161554 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 71652 (mod 131072): B = 5282815762 (mod 9663676416), clock 30, endpoint 70596704 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨5282815762, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5282815762 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 71733 (mod 131072): B = 5288787730 (mod 9663676416), clock 30, endpoint 1908265736 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨5288787730, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5288787730 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 71930 (mod 131072): B = 5303312146 (mod 9663676416), clock 30, endpoint 212611817 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨5303312146, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5303312146 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 71969 (mod 131072): B = 5306187538 (mod 9663676416), clock 30, endpoint 70909031 + 129140163 z. -/
def route570 : Chain :=
  ⟨⟨5306187538, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5306187538 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 71985 (mod 131072): B = 5307367186 (mod 9663676416), clock 30, endpoint 1914969458 + 3486784401 z. -/
def route571 : Chain :=
  ⟨⟨5307367186, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5307367186 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 71991 (mod 131072): B = 5307809554 (mod 9663676416), clock 30, endpoint 638376356 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨5307809554, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5307809554 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 72252 (mod 131072): B = 5327052562 (mod 9663676416), clock 30, endpoint 71187860 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨5327052562, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5327052562 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 72325 (mod 131072): B = 5332434706 (mod 9663676416), clock 30, endpoint 213779351 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨5332434706, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5332434706 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 72495 (mod 131072): B = 5344968466 (mod 9663676416), clock 30, endpoint 642845504 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨5344968466, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5344968466 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 72642 (mod 131072): B = 5355806482 (mod 9663676416), clock 30, endpoint 644149001 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨5355806482, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5355806482 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 72894 (mod 131072): B = 5374385938 (mod 9663676416), clock 30, endpoint 71820398 + 129140163 z. -/
def route577 : Chain :=
  ⟨⟨5374385938, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5374385938 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 72956 (mod 131072): B = 5378957074 (mod 9663676416), clock 30, endpoint 23960495 + 43046721 z. -/
def route578 : Chain :=
  ⟨⟨5378957074, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5378957074 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 73079 (mod 131072): B = 5388025618 (mod 9663676416), clock 30, endpoint 216008012 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨5388025618, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5388025618 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 73087 (mod 131072): B = 5388615442 (mod 9663676416), clock 30, endpoint 8001173 + 14348907 z. -/
def route580 : Chain :=
  ⟨⟨5388615442, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5388615442 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 73091 (mod 131072): B = 5388910354 (mod 9663676416), clock 30, endpoint 216043481 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨5388910354, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5388910354 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 73581 (mod 131072): B = 5425037074 (mod 9663676416), clock 30, endpoint 217491815 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨5425037074, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5425037074 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 73731 (mod 131072): B = 5436096274 (mod 9663676416), clock 30, endpoint 1961416640 + 3486784401 z. -/
def route583 : Chain :=
  ⟨⟨5436096274, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5436096274 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 73860 (mod 131072): B = 5445607186 (mod 9663676416), clock 30, endpoint 24257387 + 43046721 z. -/
def route584 : Chain :=
  ⟨⟨5445607186, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5445607186 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 74136 (mod 131072): B = 5465956114 (mod 9663676416), clock 30, endpoint 73044092 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨5465956114, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5465956114 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 74234 (mod 131072): B = 5473181458 (mod 9663676416), clock 30, endpoint 658265825 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨5473181458, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5473181458 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 74312 (mod 131072): B = 5478932242 (mod 9663676416), clock 30, endpoint 24405833 + 43046721 z. -/
def route587 : Chain :=
  ⟨⟨5478932242, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5478932242 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 74341 (mod 131072): B = 5481070354 (mod 9663676416), clock 30, endpoint 659214632 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨5481070354, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5481070354 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 74364 (mod 131072): B = 5482766098 (mod 9663676416), clock 30, endpoint 73268732 + 129140163 z. -/
def route589 : Chain :=
  ⟨⟨5482766098, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482766098 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 74457 (mod 131072): B = 5489622802 (mod 9663676416), clock 30, endpoint 73360361 + 129140163 z. -/
def route590 : Chain :=
  ⟨⟨5489622802, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5489622802 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 74806 (mod 131072): B = 5515353874 (mod 9663676416), clock 30, endpoint 221112650 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨5515353874, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5515353874 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 74863 (mod 131072): B = 5519556370 (mod 9663676416), clock 30, endpoint 221281130 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨5519556370, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5519556370 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 74928 (mod 131072): B = 5524348690 (mod 9663676416), clock 30, endpoint 73824419 + 129140163 z. -/
def route593 : Chain :=
  ⟨⟨5524348690, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5524348690 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 75058 (mod 131072): B = 5533933330 (mod 9663676416), clock 30, endpoint 221857508 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨5533933330, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5533933330 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 75154 (mod 131072): B = 5541011218 (mod 9663676416), clock 30, endpoint 74047088 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨5541011218, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5541011218 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 75325 (mod 131072): B = 5553618706 (mod 9663676416), clock 30, endpoint 74215568 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨5553618706, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5553618706 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 75510 (mod 131072): B = 5567258386 (mod 9663676416), clock 30, endpoint 223193522 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨5567258386, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5567258386 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 75723 (mod 131072): B = 5582962450 (mod 9663676416), clock 30, endpoint 671469311 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨5582962450, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5582962450 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 75805 (mod 131072): B = 5589008146 (mod 9663676416), clock 30, endpoint 224065478 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨5589008146, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5589008146 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 75887 (mod 131072): B = 5595053842 (mod 9663676416), clock 30, endpoint 672923558 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨5595053842, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5595053842 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 75889 (mod 131072): B = 5595201298 (mod 9663676416), clock 30, endpoint 74771255 + 129140163 z. -/
def route601 : Chain :=
  ⟨⟨5595201298, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5595201298 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 75948 (mod 131072): B = 5599551250 (mod 9663676416), clock 30, endpoint 74829386 + 129140163 z. -/
def route602 : Chain :=
  ⟨⟨5599551250, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5599551250 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 76213 (mod 131072): B = 5619089170 (mod 9663676416), clock 30, endpoint 675814313 + 1162261467 z. -/
def route603 : Chain :=
  ⟨⟨5619089170, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5619089170 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 76219 (mod 131072): B = 5619531538 (mod 9663676416), clock 30, endpoint 2027602550 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨5619531538, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5619531538 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 76585 (mod 131072): B = 5646515986 (mod 9663676416), clock 30, endpoint 226370990 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨5646515986, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5646515986 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 76823 (mod 131072): B = 5664063250 (mod 9663676416), clock 30, endpoint 227074466 + 387420489 z. -/
def route606 : Chain :=
  ⟨⟨5664063250, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5664063250 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 76888 (mod 131072): B = 5668855570 (mod 9663676416), clock 30, endpoint 75755531 + 129140163 z. -/
def route607 : Chain :=
  ⟨⟨5668855570, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5668855570 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 77037 (mod 131072): B = 5679841042 (mod 9663676416), clock 30, endpoint 227707004 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨5679841042, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5679841042 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 77058 (mod 131072): B = 5681389330 (mod 9663676416), clock 30, endpoint 683307224 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨5681389330, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5681389330 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 77228 (mod 131072): B = 5693923090 (mod 9663676416), clock 30, endpoint 76090520 + 129140163 z. -/
def route610 : Chain :=
  ⟨⟨5693923090, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5693923090 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 77243 (mod 131072): B = 5695029010 (mod 9663676416), clock 30, endpoint 6164529158 + 10460353203 z. -/
def route611 : Chain :=
  ⟨⟨5695029010, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5695029010 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 77413 (mod 131072): B = 5707562770 (mod 9663676416), clock 30, endpoint 2059365404 + 3486784401 z. -/
def route612 : Chain :=
  ⟨⟨5707562770, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5707562770 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 77644 (mod 131072): B = 5724593938 (mod 9663676416), clock 30, endpoint 76500389 + 129140163 z. -/
def route613 : Chain :=
  ⟨⟨5724593938, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5724593938 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 78211 (mod 131072): B = 5766397714 (mod 9663676416), clock 30, endpoint 693531281 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨5766397714, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5766397714 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 78212 (mod 131072): B = 5766471442 (mod 9663676416), clock 30, endpoint 77060018 + 129140163 z. -/
def route615 : Chain :=
  ⟨⟨5766471442, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5766471442 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 78270 (mod 131072): B = 5770747666 (mod 9663676416), clock 30, endpoint 25705721 + 43046721 z. -/
def route616 : Chain :=
  ⟨⟨5770747666, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5770747666 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 78331 (mod 131072): B = 5775245074 (mod 9663676416), clock 30, endpoint 231531788 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨5775245074, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5775245074 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 78433 (mod 131072): B = 5782765330 (mod 9663676416), clock 30, endpoint 231833279 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨5782765330, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5782765330 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 78557 (mod 131072): B = 5791907602 (mod 9663676416), clock 30, endpoint 232199795 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨5791907602, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5791907602 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 78619 (mod 131072): B = 5796478738 (mod 9663676416), clock 30, endpoint 2091447479 + 3486784401 z. -/
def route620 : Chain :=
  ⟨⟨5796478738, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5796478738 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 78641 (mod 131072): B = 5798100754 (mod 9663676416), clock 30, endpoint 77482694 + 129140163 z. -/
def route621 : Chain :=
  ⟨⟨5798100754, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5798100754 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 78831 (mod 131072): B = 5812109074 (mod 9663676416), clock 30, endpoint 77669894 + 129140163 z. -/
def route622 : Chain :=
  ⟨⟨5812109074, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5812109074 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 78875 (mod 131072): B = 5815353106 (mod 9663676416), clock 30, endpoint 6294772811 + 10460353203 z. -/
def route623 : Chain :=
  ⟨⟨5815353106, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5815353106 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 79623 (mod 131072): B = 5870501650 (mod 9663676416), clock 30, endpoint 78450221 + 129140163 z. -/
def route624 : Chain :=
  ⟨⟨5870501650, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870501650 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 79637 (mod 131072): B = 5871533842 (mod 9663676416), clock 30, endpoint 2118528371 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨5871533842, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5871533842 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 79659 (mod 131072): B = 5873155858 (mod 9663676416), clock 30, endpoint 78485690 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨5873155858, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5873155858 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 79791 (mod 131072): B = 5882887954 (mod 9663676416), clock 30, endpoint 235847234 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨5882887954, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5882887954 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 79845 (mod 131072): B = 5886869266 (mod 9663676416), clock 30, endpoint 708020534 + 1162261467 z. -/
def route628 : Chain :=
  ⟨⟨5886869266, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886869266 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 79926 (mod 131072): B = 5892841234 (mod 9663676416), clock 30, endpoint 708738788 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨5892841234, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5892841234 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 80394 (mod 131072): B = 5927345938 (mod 9663676416), clock 30, endpoint 79209857 + 129140163 z. -/
def route630 : Chain :=
  ⟨⟨5927345938, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5927345938 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 80542 (mod 131072): B = 5938257682 (mod 9663676416), clock 30, endpoint 714201077 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨5938257682, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5938257682 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 80584 (mod 131072): B = 5941354258 (mod 9663676416), clock 30, endpoint 79397057 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨5941354258, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5941354258 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 80592 (mod 131072): B = 5941944082 (mod 9663676416), clock 30, endpoint 714644444 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨5941944082, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5941944082 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 80638 (mod 131072): B = 5945335570 (mod 9663676416), clock 30, endpoint 238350782 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨5945335570, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945335570 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 80781 (mod 131072): B = 5955878674 (mod 9663676416), clock 30, endpoint 238773458 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨5955878674, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5955878674 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 80800 (mod 131072): B = 5957279506 (mod 9663676416), clock 30, endpoint 238829618 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨5957279506, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5957279506 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 80815 (mod 131072): B = 5958385426 (mod 9663676416), clock 30, endpoint 26541551 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨5958385426, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5958385426 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 81092 (mod 131072): B = 5978808082 (mod 9663676416), clock 30, endpoint 239692709 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨5978808082, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5978808082 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 81170 (mod 131072): B = 5984558866 (mod 9663676416), clock 30, endpoint 719769773 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨5984558866, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5984558866 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 81278 (mod 131072): B = 5992521490 (mod 9663676416), clock 30, endpoint 240242483 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨5992521490, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5992521490 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 81296 (mod 131072): B = 5993848594 (mod 9663676416), clock 30, endpoint 720887060 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨5993848594, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5993848594 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 81371 (mod 131072): B = 5999378194 (mod 9663676416), clock 30, endpoint 2164656332 + 3486784401 z. -/
def route642 : Chain :=
  ⟨⟨5999378194, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5999378194 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 81433 (mod 131072): B = 6003949330 (mod 9663676416), clock 30, endpoint 80233544 + 129140163 z. -/
def route643 : Chain :=
  ⟨⟨6003949330, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6003949330 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 81554 (mod 131072): B = 6012870418 (mod 9663676416), clock 30, endpoint 241058279 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨6012870418, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6012870418 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 81824 (mod 131072): B = 6032776978 (mod 9663676416), clock 30, endpoint 725569022 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨6032776978, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6032776978 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 82116 (mod 131072): B = 6054305554 (mod 9663676416), clock 30, endpoint 26968826 + 43046721 z. -/
def route646 : Chain :=
  ⟨⟨6054305554, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6054305554 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 82522 (mod 131072): B = 6084239122 (mod 9663676416), clock 30, endpoint 243919478 + 387420489 z. -/
def route647 : Chain :=
  ⟨⟨6084239122, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6084239122 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 82571 (mod 131072): B = 6087851794 (mod 9663676416), clock 30, endpoint 732192932 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨6087851794, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087851794 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 82618 (mod 131072): B = 6091317010 (mod 9663676416), clock 30, endpoint 81401078 + 129140163 z. -/
def route649 : Chain :=
  ⟨⟨6091317010, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6091317010 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 82765 (mod 131072): B = 6102155026 (mod 9663676416), clock 30, endpoint 733913198 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨6102155026, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6102155026 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 83043 (mod 131072): B = 6122651410 (mod 9663676416), clock 30, endpoint 245459441 + 387420489 z. -/
def route651 : Chain :=
  ⟨⟨6122651410, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6122651410 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 83070 (mod 131072): B = 6124642066 (mod 9663676416), clock 30, endpoint 81846416 + 129140163 z. -/
def route652 : Chain :=
  ⟨⟨6124642066, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6124642066 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 83108 (mod 131072): B = 6127443730 (mod 9663676416), clock 30, endpoint 81883856 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨6127443730, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6127443730 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 83307 (mod 131072): B = 6142115602 (mod 9663676416), clock 30, endpoint 246239768 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨6142115602, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142115602 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 83352 (mod 131072): B = 6145433362 (mod 9663676416), clock 30, endpoint 246372779 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨6145433362, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6145433362 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 83581 (mod 131072): B = 6162317074 (mod 9663676416), clock 30, endpoint 82349885 + 129140163 z. -/
def route656 : Chain :=
  ⟨⟨6162317074, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6162317074 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 83595 (mod 131072): B = 6163349266 (mod 9663676416), clock 30, endpoint 2223819299 + 3486784401 z. -/
def route657 : Chain :=
  ⟨⟨6163349266, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6163349266 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 83792 (mod 131072): B = 6177873682 (mod 9663676416), clock 30, endpoint 743019968 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨6177873682, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177873682 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 84033 (mod 131072): B = 6195642130 (mod 9663676416), clock 30, endpoint 82795223 + 129140163 z. -/
def route659 : Chain :=
  ⟨⟨6195642130, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6195642130 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 84049 (mod 131072): B = 6196821778 (mod 9663676416), clock 30, endpoint 248432960 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨6196821778, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6196821778 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 84145 (mod 131072): B = 6203899666 (mod 9663676416), clock 30, endpoint 82905572 + 129140163 z. -/
def route661 : Chain :=
  ⟨⟨6203899666, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6203899666 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 84368 (mod 131072): B = 6220341010 (mod 9663676416), clock 30, endpoint 2244382688 + 3486784401 z. -/
def route662 : Chain :=
  ⟨⟨6220341010, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6220341010 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 84542 (mod 131072): B = 6233169682 (mod 9663676416), clock 30, endpoint 83296721 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨6233169682, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6233169682 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 84635 (mod 131072): B = 6240026386 (mod 9663676416), clock 30, endpoint 2251485434 + 3486784401 z. -/
def route664 : Chain :=
  ⟨⟨6240026386, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6240026386 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 84768 (mod 131072): B = 6249832210 (mod 9663676416), clock 30, endpoint 83519390 + 129140163 z. -/
def route665 : Chain :=
  ⟨⟨6249832210, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6249832210 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 84784 (mod 131072): B = 6251011858 (mod 9663676416), clock 30, endpoint 250605461 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨6251011858, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6251011858 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 84791 (mod 131072): B = 6251527954 (mod 9663676416), clock 30, endpoint 751878452 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨6251527954, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6251527954 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 85105 (mod 131072): B = 6274678546 (mod 9663676416), clock 30, endpoint 251554268 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨6274678546, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6274678546 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 85144 (mod 131072): B = 6277553938 (mod 9663676416), clock 30, endpoint 83889848 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨6277553938, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6277553938 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 85396 (mod 131072): B = 6296133394 (mod 9663676416), clock 30, endpoint 28046045 + 43046721 z. -/
def route670 : Chain :=
  ⟨⟨6296133394, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6296133394 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 85612 (mod 131072): B = 6312058642 (mod 9663676416), clock 30, endpoint 20497280789 + 31381059609 z. -/
def route671 : Chain :=
  ⟨⟨6312058642, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6312058642 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 85897 (mod 131072): B = 6333071122 (mod 9663676416), clock 30, endpoint 253895249 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨6333071122, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6333071122 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 86002 (mod 131072): B = 6340812562 (mod 9663676416), clock 30, endpoint 254205605 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨6340812562, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6340812562 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 86105 (mod 131072): B = 6348406546 (mod 9663676416), clock 30, endpoint 84836684 + 129140163 z. -/
def route674 : Chain :=
  ⟨⟨6348406546, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348406546 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 86131 (mod 131072): B = 6350323474 (mod 9663676416), clock 30, endpoint 28287434 + 43046721 z. -/
def route675 : Chain :=
  ⟨⟨6350323474, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350323474 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 86146 (mod 131072): B = 6351429394 (mod 9663676416), clock 30, endpoint 763893713 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨6351429394, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6351429394 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 86537 (mod 131072): B = 6380257042 (mod 9663676416), clock 30, endpoint 255786950 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨6380257042, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380257042 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 86576 (mod 131072): B = 6383132434 (mod 9663676416), clock 30, endpoint 85300742 + 129140163 z. -/
def route678 : Chain :=
  ⟨⟨6383132434, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6383132434 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 86747 (mod 131072): B = 6395739922 (mod 9663676416), clock 30, endpoint 769222991 + 1162261467 z. -/
def route679 : Chain :=
  ⟨⟨6395739922, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6395739922 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 86775 (mod 131072): B = 6397804306 (mod 9663676416), clock 30, endpoint 256490426 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨6397804306, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6397804306 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 86800 (mod 131072): B = 6399647506 (mod 9663676416), clock 30, endpoint 769692962 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨6399647506, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399647506 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 86809 (mod 131072): B = 6400311058 (mod 9663676416), clock 30, endpoint 28510103 + 43046721 z. -/
def route682 : Chain :=
  ⟨⟨6400311058, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6400311058 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 86897 (mod 131072): B = 6406799122 (mod 9663676416), clock 30, endpoint 85617011 + 129140163 z. -/
def route683 : Chain :=
  ⟨⟨6406799122, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6406799122 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 87083 (mod 131072): B = 6420512530 (mod 9663676416), clock 30, endpoint 772202423 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨6420512530, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6420512530 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 87123 (mod 131072): B = 6423461650 (mod 9663676416), clock 30, endpoint 85839680 + 129140163 z. -/
def route685 : Chain :=
  ⟨⟨6423461650, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6423461650 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 87145 (mod 131072): B = 6425083666 (mod 9663676416), clock 30, endpoint 772752197 + 1162261467 z. -/
def route686 : Chain :=
  ⟨⟨6425083666, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6425083666 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 87253 (mod 131072): B = 6433046290 (mod 9663676416), clock 30, endpoint 257903291 + 387420489 z. -/
def route687 : Chain :=
  ⟨⟨6433046290, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6433046290 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 87539 (mod 131072): B = 6454132498 (mod 9663676416), clock 30, endpoint 86249549 + 129140163 z. -/
def route688 : Chain :=
  ⟨⟨6454132498, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6454132498 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 87570 (mod 131072): B = 6456418066 (mod 9663676416), clock 30, endpoint 776520821 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨6456418066, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6456418066 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 87575 (mod 131072): B = 6456786706 (mod 9663676416), clock 30, endpoint 86285018 + 129140163 z. -/
def route690 : Chain :=
  ⟨⟨6456786706, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6456786706 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 87649 (mod 131072): B = 6462242578 (mod 9663676416), clock 30, endpoint 777221345 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨6462242578, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6462242578 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 87810 (mod 131072): B = 6474112786 (mod 9663676416), clock 30, endpoint 778648985 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨6474112786, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6474112786 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 88007 (mod 131072): B = 6488637202 (mod 9663676416), clock 30, endpoint 260131952 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨6488637202, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6488637202 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 88019 (mod 131072): B = 6489521938 (mod 9663676416), clock 30, endpoint 260167421 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨6489521938, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6489521938 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 88329 (mod 131072): B = 6512377618 (mod 9663676416), clock 30, endpoint 87027905 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨6512377618, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6512377618 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 88389 (mod 131072): B = 6516801298 (mod 9663676416), clock 30, endpoint 783783182 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨6516801298, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6516801298 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 88634 (mod 131072): B = 6534864658 (mod 9663676416), clock 30, endpoint 785955683 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨6534864658, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6534864658 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 88671 (mod 131072): B = 6537592594 (mod 9663676416), clock 30, endpoint 87364865 + 129140163 z. -/
def route698 : Chain :=
  ⟨⟨6537592594, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6537592594 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 88726 (mod 131072): B = 6541647634 (mod 9663676416), clock 30, endpoint 87419054 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨6541647634, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6541647634 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 88749 (mod 131072): B = 6543343378 (mod 9663676416), clock 30, endpoint 786975428 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨6543343378, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6543343378 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 88760 (mod 131072): B = 6544154386 (mod 9663676416), clock 30, endpoint 787072970 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨6544154386, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6544154386 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 88835 (mod 131072): B = 6549683986 (mod 9663676416), clock 30, endpoint 2363214062 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨6549683986, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6549683986 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 88840 (mod 131072): B = 6550052626 (mod 9663676416), clock 30, endpoint 87531374 + 129140163 z. -/
def route703 : Chain :=
  ⟨⟨6550052626, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6550052626 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 89018 (mod 131072): B = 6563176210 (mod 9663676416), clock 30, endpoint 263120249 + 387420489 z. -/
def route704 : Chain :=
  ⟨⟨6563176210, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6563176210 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 89118 (mod 131072): B = 6570549010 (mod 9663676416), clock 30, endpoint 2370742445 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨6570549010, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6570549010 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 89128 (mod 131072): B = 6571286290 (mod 9663676416), clock 30, endpoint 29271710 + 43046721 z. -/
def route706 : Chain :=
  ⟨⟨6571286290, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6571286290 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 89147 (mod 131072): B = 6572687122 (mod 9663676416), clock 30, endpoint 790504634 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨6572687122, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6572687122 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 89194 (mod 131072): B = 6576152338 (mod 9663676416), clock 30, endpoint 263640467 + 387420489 z. -/
def route708 : Chain :=
  ⟨⟨6576152338, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6576152338 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 89404 (mod 131072): B = 6591635218 (mod 9663676416), clock 30, endpoint 88087061 + 129140163 z. -/
def route709 : Chain :=
  ⟨⟨6591635218, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6591635218 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 89458 (mod 131072): B = 6595616530 (mod 9663676416), clock 30, endpoint 264420794 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨6595616530, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6595616530 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 89527 (mod 131072): B = 6600703762 (mod 9663676416), clock 30, endpoint 264624743 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨6600703762, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6600703762 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 89822 (mod 131072): B = 6622453522 (mod 9663676416), clock 30, endpoint 265496699 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨6622453522, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6622453522 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 89854 (mod 131072): B = 6624812818 (mod 9663676416), clock 30, endpoint 796773854 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨6624812818, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6624812818 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 90017 (mod 131072): B = 6636830482 (mod 9663676416), clock 30, endpoint 266073077 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨6636830482, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6636830482 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 90230 (mod 131072): B = 6652534546 (mod 9663676416), clock 30, endpoint 800107976 + 1162261467 z. -/
def route715 : Chain :=
  ⟨⟨6652534546, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6652534546 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 90655 (mod 131072): B = 6683868946 (mod 9663676416), clock 30, endpoint 29773208 + 43046721 z. -/
def route716 : Chain :=
  ⟨⟨6683868946, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6683868946 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 90997 (mod 131072): B = 6709083922 (mod 9663676416), clock 30, endpoint 268969745 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨6709083922, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6709083922 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 91041 (mod 131072): B = 6712327954 (mod 9663676416), clock 30, endpoint 807299399 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨6712327954, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6712327954 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 91122 (mod 131072): B = 6718299922 (mod 9663676416), clock 30, endpoint 808017653 + 1162261467 z. -/
def route719 : Chain :=
  ⟨⟨6718299922, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6718299922 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 91173 (mod 131072): B = 6722060050 (mod 9663676416), clock 30, endpoint 269489963 + 387420489 z. -/
def route720 : Chain :=
  ⟨⟨6722060050, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6722060050 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 91210 (mod 131072): B = 6724787986 (mod 9663676416), clock 30, endpoint 7279181822 + 10460353203 z. -/
def route721 : Chain :=
  ⟨⟨6724787986, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6724787986 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 91248 (mod 131072): B = 6727589650 (mod 9663676416), clock 30, endpoint 809134940 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨6727589650, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6727589650 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 91474 (mod 131072): B = 6744252178 (mod 9663676416), clock 30, endpoint 811138961 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨6744252178, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6744252178 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 91533 (mod 131072): B = 6748602130 (mod 9663676416), clock 30, endpoint 90184682 + 129140163 z. -/
def route724 : Chain :=
  ⟨⟨6748602130, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6748602130 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 91608 (mod 131072): B = 6754131730 (mod 9663676416), clock 30, endpoint 270775730 + 387420489 z. -/
def route725 : Chain :=
  ⟨⟨6754131730, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6754131730 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 91780 (mod 131072): B = 6766812946 (mod 9663676416), clock 30, endpoint 90428042 + 129140163 z. -/
def route726 : Chain :=
  ⟨⟨6766812946, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766812946 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 91816 (mod 131072): B = 6769467154 (mod 9663676416), clock 30, endpoint 90463511 + 129140163 z. -/
def route727 : Chain :=
  ⟨⟨6769467154, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6769467154 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 91965 (mod 131072): B = 6780452626 (mod 9663676416), clock 30, endpoint 271830944 + 387420489 z. -/
def route728 : Chain :=
  ⟨⟨6780452626, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6780452626 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 92042 (mod 131072): B = 6786129682 (mod 9663676416), clock 30, endpoint 90686180 + 129140163 z. -/
def route729 : Chain :=
  ⟨⟨6786129682, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6786129682 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 92156 (mod 131072): B = 6794534674 (mod 9663676416), clock 30, endpoint 90798500 + 129140163 z. -/
def route730 : Chain :=
  ⟨⟨6794534674, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6794534674 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 92456 (mod 131072): B = 6816653074 (mod 9663676416), clock 30, endpoint 819846704 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨6816653074, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6816653074 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 92850 (mod 131072): B = 6845701906 (mod 9663676416), clock 30, endpoint 2470021310 + 3486784401 z. -/
def route732 : Chain :=
  ⟨⟨6845701906, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6845701906 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 92995 (mod 131072): B = 6856392466 (mod 9663676416), clock 30, endpoint 274875401 + 387420489 z. -/
def route733 : Chain :=
  ⟨⟨6856392466, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6856392466 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 93022 (mod 131072): B = 6858383122 (mod 9663676416), clock 30, endpoint 91651736 + 129140163 z. -/
def route734 : Chain :=
  ⟨⟨6858383122, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6858383122 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 93240 (mod 131072): B = 6874455826 (mod 9663676416), clock 30, endpoint 275599568 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨6874455826, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6874455826 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 93378 (mod 131072): B = 6884630290 (mod 9663676416), clock 30, endpoint 276007466 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨6884630290, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6884630290 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 93466 (mod 131072): B = 6891118354 (mod 9663676416), clock 30, endpoint 276267575 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨6891118354, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6891118354 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 93476 (mod 131072): B = 6891855634 (mod 9663676416), clock 30, endpoint 92099045 + 129140163 z. -/
def route738 : Chain :=
  ⟨⟨6891855634, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6891855634 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 93795 (mod 131072): B = 6915374866 (mod 9663676416), clock 30, endpoint 92413343 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨6915374866, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6915374866 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 93944 (mod 131072): B = 6926360338 (mod 9663676416), clock 30, endpoint 277680440 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨6926360338, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6926360338 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 93985 (mod 131072): B = 6929383186 (mod 9663676416), clock 30, endpoint 92600543 + 129140163 z. -/
def route741 : Chain :=
  ⟨⟨6929383186, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929383186 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 94001 (mod 131072): B = 6930562834 (mod 9663676416), clock 30, endpoint 277848920 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨6930562834, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6930562834 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 94008 (mod 131072): B = 6931078930 (mod 9663676416), clock 30, endpoint 833608829 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨6931078930, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6931078930 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 94047 (mod 131072): B = 6933954322 (mod 9663676416), clock 30, endpoint 30887210 + 43046721 z. -/
def route744 : Chain :=
  ⟨⟨6933954322, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6933954322 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 94211 (mod 131072): B = 6946045714 (mod 9663676416), clock 30, endpoint 835408901 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨6946045714, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6946045714 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 94320 (mod 131072): B = 6954082066 (mod 9663676416), clock 30, endpoint 2509126328 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨6954082066, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6954082066 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 94547 (mod 131072): B = 6970818322 (mod 9663676416), clock 30, endpoint 838388333 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨6970818322, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6970818322 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 94710 (mod 131072): B = 6982835986 (mod 9663676416), clock 30, endpoint 279944570 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨6982835986, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6982835986 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 94813 (mod 131072): B = 6990429970 (mod 9663676416), clock 30, endpoint 93416339 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨6990429970, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6990429970 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 94945 (mod 131072): B = 7000162066 (mod 9663676416), clock 30, endpoint 280639181 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨7000162066, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7000162066 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 94951 (mod 131072): B = 7000604434 (mod 9663676416), clock 30, endpoint 31184102 + 43046721 z. -/
def route751 : Chain :=
  ⟨⟨7000604434, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7000604434 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 95034 (mod 131072): B = 7006723858 (mod 9663676416), clock 30, endpoint 842706731 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨7006723858, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006723858 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 95113 (mod 131072): B = 7012548370 (mod 9663676416), clock 30, endpoint 843407255 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨7012548370, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7012548370 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 95246 (mod 131072): B = 7022354194 (mod 9663676416), clock 30, endpoint 93842957 + 129140163 z. -/
def route754 : Chain :=
  ⟨⟨7022354194, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7022354194 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 95471 (mod 131072): B = 7038942994 (mod 9663676416), clock 30, endpoint 282193922 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨7038942994, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7038942994 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 95543 (mod 131072): B = 7044251410 (mod 9663676416), clock 30, endpoint 847220213 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨7044251410, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7044251410 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 95709 (mod 131072): B = 7056490258 (mod 9663676416), clock 30, endpoint 282897398 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨7056490258, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7056490258 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 95774 (mod 131072): B = 7061282578 (mod 9663676416), clock 30, endpoint 94363175 + 129140163 z. -/
def route758 : Chain :=
  ⟨⟨7061282578, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7061282578 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 95792 (mod 131072): B = 7062609682 (mod 9663676416), clock 30, endpoint 283142729 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨7062609682, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7062609682 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 95793 (mod 131072): B = 7062683410 (mod 9663676416), clock 30, endpoint 94381895 + 129140163 z. -/
def route760 : Chain :=
  ⟨⟨7062683410, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7062683410 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 95853 (mod 131072): B = 7067107090 (mod 9663676416), clock 30, endpoint 849969092 + 1162261467 z. -/
def route761 : Chain :=
  ⟨⟨7067107090, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7067107090 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 95969 (mod 131072): B = 7075659538 (mod 9663676416), clock 30, endpoint 31518434 + 43046721 z. -/
def route762 : Chain :=
  ⟨⟨7075659538, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7075659538 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 96117 (mod 131072): B = 7086571282 (mod 9663676416), clock 30, endpoint 852310073 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨7086571282, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7086571282 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 96450 (mod 131072): B = 7111122706 (mod 9663676416), clock 30, endpoint 855262901 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨7111122706, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7111122706 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 96694 (mod 131072): B = 7129112338 (mod 9663676416), clock 30, endpoint 857426534 + 1162261467 z. -/
def route765 : Chain :=
  ⟨⟨7129112338, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7129112338 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 96699 (mod 131072): B = 7129480978 (mod 9663676416), clock 30, endpoint 857470871 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨7129480978, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7129480978 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 96752 (mod 131072): B = 7133388562 (mod 9663676416), clock 30, endpoint 857940842 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨7133388562, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7133388562 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 96795 (mod 131072): B = 7136558866 (mod 9663676416), clock 30, endpoint 7724899226 + 10460353203 z. -/
def route768 : Chain :=
  ⟨⟨7136558866, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7136558866 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 96849 (mod 131072): B = 7140540178 (mod 9663676416), clock 30, endpoint 95422331 + 129140163 z. -/
def route769 : Chain :=
  ⟨⟨7140540178, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7140540178 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 96922 (mod 131072): B = 7145922322 (mod 9663676416), clock 30, endpoint 286482764 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨7145922322, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7145922322 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 96978 (mod 131072): B = 7150051090 (mod 9663676416), clock 30, endpoint 859944863 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨7150051090, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150051090 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 97039 (mod 131072): B = 7154548498 (mod 9663676416), clock 30, endpoint 95609531 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨7154548498, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7154548498 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 97327 (mod 131072): B = 7175782162 (mod 9663676416), clock 30, endpoint 31964429 + 43046721 z. -/
def route773 : Chain :=
  ⟨⟨7175782162, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7175782162 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 97527 (mod 131072): B = 7190527762 (mod 9663676416), clock 30, endpoint 96090338 + 129140163 z. -/
def route774 : Chain :=
  ⟨⟨7190527762, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7190527762 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 97693 (mod 131072): B = 7202766610 (mod 9663676416), clock 30, endpoint 866285018 + 1162261467 z. -/
def route775 : Chain :=
  ⟨⟨7202766610, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7202766610 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 97745 (mod 131072): B = 7206600466 (mod 9663676416), clock 30, endpoint 288915374 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨7206600466, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7206600466 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 97762 (mod 131072): B = 7207853842 (mod 9663676416), clock 30, endpoint 866896865 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨7207853842, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7207853842 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 98166 (mod 131072): B = 7237639954 (mod 9663676416), clock 30, endpoint 290159759 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨7237639954, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7237639954 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 98319 (mod 131072): B = 7248920338 (mod 9663676416), clock 30, endpoint 96870665 + 129140163 z. -/
def route779 : Chain :=
  ⟨⟨7248920338, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7248920338 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 98400 (mod 131072): B = 7254892306 (mod 9663676416), clock 30, endpoint 32316824 + 43046721 z. -/
def route780 : Chain :=
  ⟨⟨7254892306, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7254892306 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 98461 (mod 131072): B = 7259389714 (mod 9663676416), clock 30, endpoint 291031715 + 387420489 z. -/
def route781 : Chain :=
  ⟨⟨7259389714, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7259389714 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 98468 (mod 131072): B = 7259905810 (mod 9663676416), clock 30, endpoint 291052406 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨7259905810, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7259905810 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 98586 (mod 131072): B = 7268605714 (mod 9663676416), clock 30, endpoint 874203563 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨7268605714, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7268605714 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 98628 (mod 131072): B = 7271702290 (mod 9663676416), clock 30, endpoint 32391704 + 43046721 z. -/
def route784 : Chain :=
  ⟨⟨7271702290, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7271702290 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 98735 (mod 131072): B = 7279591186 (mod 9663676416), clock 30, endpoint 97280534 + 129140163 z. -/
def route785 : Chain :=
  ⟨⟨7279591186, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7279591186 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 98771 (mod 131072): B = 7282245394 (mod 9663676416), clock 30, endpoint 97316003 + 129140163 z. -/
def route786 : Chain :=
  ⟨⟨7282245394, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7282245394 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 98938 (mod 131072): B = 7294557970 (mod 9663676416), clock 30, endpoint 877324871 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨7294557970, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7294557970 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 99099 (mod 131072): B = 7306428178 (mod 9663676416), clock 30, endpoint 878752514 + 1162261467 z. -/
def route788 : Chain :=
  ⟨⟨7306428178, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7306428178 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 99221 (mod 131072): B = 7315422994 (mod 9663676416), clock 30, endpoint 879834332 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨7315422994, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7315422994 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 99299 (mod 131072): B = 7321173778 (mod 9663676416), clock 30, endpoint 97836221 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨7321173778, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7321173778 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 99429 (mod 131072): B = 7330758418 (mod 9663676416), clock 30, endpoint 293892914 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨7330758418, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7330758418 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 99501 (mod 131072): B = 7336066834 (mod 9663676416), clock 30, endpoint 882317189 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨7336066834, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7336066834 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 99506 (mod 131072): B = 7336435474 (mod 9663676416), clock 30, endpoint 98040170 + 129140163 z. -/
def route793 : Chain :=
  ⟨⟨7336435474, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7336435474 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 99637 (mod 131072): B = 7346093842 (mod 9663676416), clock 30, endpoint 2650569446 + 3486784401 z. -/
def route794 : Chain :=
  ⟨⟨7346093842, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7346093842 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 99830 (mod 131072): B = 7360323346 (mod 9663676416), clock 30, endpoint 885234548 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨7360323346, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7360323346 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 99881 (mod 131072): B = 7364083474 (mod 9663676416), clock 30, endpoint 295228928 + 387420489 z. -/
def route796 : Chain :=
  ⟨⟨7364083474, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7364083474 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 100202 (mod 131072): B = 7387750162 (mod 9663676416), clock 30, endpoint 296177735 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨7387750162, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7387750162 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 100260 (mod 131072): B = 7392026386 (mod 9663676416), clock 30, endpoint 98783057 + 129140163 z. -/
def route798 : Chain :=
  ⟨⟨7392026386, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7392026386 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 100298 (mod 131072): B = 7394828050 (mod 9663676416), clock 30, endpoint 98820497 + 129140163 z. -/
def route799 : Chain :=
  ⟨⟨7394828050, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7394828050 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 100314 (mod 131072): B = 7396007698 (mod 9663676416), clock 30, endpoint 2668579040 + 3486784401 z. -/
def route800 : Chain :=
  ⟨⟨7396007698, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7396007698 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 100324 (mod 131072): B = 7396744978 (mod 9663676416), clock 30, endpoint 32948705 + 43046721 z. -/
def route801 : Chain :=
  ⟨⟨7396744978, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7396744978 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 100459 (mod 131072): B = 7406698258 (mod 9663676416), clock 30, endpoint 296937371 + 387420489 z. -/
def route802 : Chain :=
  ⟨⟨7406698258, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7406698258 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 100525 (mod 131072): B = 7411564306 (mod 9663676416), clock 30, endpoint 2674192070 + 3486784401 z. -/
def route803 : Chain :=
  ⟨⟨7411564306, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7411564306 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 100807 (mod 131072): B = 7432355602 (mod 9663676416), clock 30, endpoint 99321995 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨7432355602, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7432355602 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 100824 (mod 131072): B = 7433608978 (mod 9663676416), clock 30, endpoint 894048698 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨7433608978, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7433608978 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 100825 (mod 131072): B = 7433682706 (mod 9663676416), clock 30, endpoint 298019189 + 387420489 z. -/
def route806 : Chain :=
  ⟨⟨7433682706, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7433682706 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 100917 (mod 131072): B = 7440465682 (mod 9663676416), clock 30, endpoint 894873359 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨7440465682, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7440465682 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 101166 (mod 131072): B = 7458823954 (mod 9663676416), clock 30, endpoint 99675704 + 129140163 z. -/
def route808 : Chain :=
  ⟨⟨7458823954, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7458823954 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 101189 (mod 131072): B = 7460519698 (mod 9663676416), clock 30, endpoint 897285278 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨7460519698, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7460519698 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 101408 (mod 131072): B = 7476666130 (mod 9663676416), clock 30, endpoint 299742410 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨7476666130, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7476666130 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 101426 (mod 131072): B = 7477993234 (mod 9663676416), clock 30, endpoint 899386841 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨7477993234, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7477993234 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 101508 (mod 131072): B = 7484038930 (mod 9663676416), clock 30, endpoint 100012664 + 129140163 z. -/
def route812 : Chain :=
  ⟨⟨7484038930, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7484038930 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 102174 (mod 131072): B = 7533141778 (mod 9663676416), clock 30, endpoint 302006540 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨7533141778, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7533141778 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 102181 (mod 131072): B = 7533657874 (mod 9663676416), clock 30, endpoint 302027231 + 387420489 z. -/
def route814 : Chain :=
  ⟨⟨7533657874, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7533657874 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 102237 (mod 131072): B = 7537786642 (mod 9663676416), clock 30, endpoint 906578264 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨7537786642, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7537786642 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 102238 (mod 131072): B = 7537860370 (mod 9663676416), clock 30, endpoint 302195711 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨7537860370, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7537860370 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 102293 (mod 131072): B = 7541915410 (mod 9663676416), clock 30, endpoint 2721224504 + 3486784401 z. -/
def route817 : Chain :=
  ⟨⟨7541915410, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7541915410 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 102524 (mod 131072): B = 7558946578 (mod 9663676416), clock 30, endpoint 101013689 + 129140163 z. -/
def route818 : Chain :=
  ⟨⟨7558946578, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7558946578 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 102928 (mod 131072): B = 7588732690 (mod 9663676416), clock 30, endpoint 304235201 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨7588732690, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7588732690 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 102935 (mod 131072): B = 7589248786 (mod 9663676416), clock 30, endpoint 304255892 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨7589248786, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7589248786 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 102953 (mod 131072): B = 7590575890 (mod 9663676416), clock 30, endpoint 912927287 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨7590575890, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7590575890 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 103012 (mod 131072): B = 7594925842 (mod 9663676416), clock 30, endpoint 101494496 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨7594925842, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7594925842 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 103031 (mod 131072): B = 7596326674 (mod 9663676416), clock 30, endpoint 101513216 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨7596326674, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7596326674 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 103173 (mod 131072): B = 7606796050 (mod 9663676416), clock 30, endpoint 304959368 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨7606796050, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7606796050 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 103192 (mod 131072): B = 7608196882 (mod 9663676416), clock 30, endpoint 305015528 + 387420489 z. -/
def route825 : Chain :=
  ⟨⟨7608196882, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7608196882 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 103368 (mod 131072): B = 7621173010 (mod 9663676416), clock 30, endpoint 2749821716 + 3486784401 z. -/
def route826 : Chain :=
  ⟨⟨7621173010, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7621173010 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 103652 (mod 131072): B = 7642111762 (mod 9663676416), clock 30, endpoint 919125569 + 1162261467 z. -/
def route827 : Chain :=
  ⟨⟨7642111762, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7642111762 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 103884 (mod 131072): B = 7659216658 (mod 9663676416), clock 30, endpoint 102353645 + 129140163 z. -/
def route828 : Chain :=
  ⟨⟨7659216658, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7659216658 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 104075 (mod 131072): B = 7673298706 (mod 9663676416), clock 30, endpoint 922876454 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨7673298706, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7673298706 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 104168 (mod 131072): B = 7680155410 (mod 9663676416), clock 30, endpoint 34211153 + 43046721 z. -/
def route830 : Chain :=
  ⟨⟨7680155410, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7680155410 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 104216 (mod 131072): B = 7683694354 (mod 9663676416), clock 30, endpoint 924126752 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨7683694354, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7683694354 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 104442 (mod 131072): B = 7700356882 (mod 9663676416), clock 30, endpoint 926130773 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨7700356882, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7700356882 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 104765 (mod 131072): B = 7724171026 (mod 9663676416), clock 30, endpoint 103221659 + 129140163 z. -/
def route833 : Chain :=
  ⟨⟨7724171026, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7724171026 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 104914 (mod 131072): B = 7735156498 (mod 9663676416), clock 30, endpoint 310105388 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨7735156498, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7735156498 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 105009 (mod 131072): B = 7742160658 (mod 9663676416), clock 30, endpoint 310386188 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨7742160658, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7742160658 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 105083 (mod 131072): B = 7747616530 (mod 9663676416), clock 30, endpoint 310604915 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨7747616530, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7747616530 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 105152 (mod 131072): B = 7752703762 (mod 9663676416), clock 30, endpoint 310808864 + 387420489 z. -/
def route837 : Chain :=
  ⟨⟨7752703762, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7752703762 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 105331 (mod 131072): B = 7765901074 (mod 9663676416), clock 30, endpoint 103779317 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨7765901074, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7765901074 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 105557 (mod 131072): B = 7782563602 (mod 9663676416), clock 30, endpoint 104001986 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨7782563602, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7782563602 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 105630 (mod 131072): B = 7787945746 (mod 9663676416), clock 30, endpoint 312221729 + 387420489 z. -/
def route840 : Chain :=
  ⟨⟨7787945746, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7787945746 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 105699 (mod 131072): B = 7793032978 (mod 9663676416), clock 30, endpoint 312425678 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨7793032978, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793032978 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 105804 (mod 131072): B = 7800774418 (mod 9663676416), clock 30, endpoint 104245346 + 129140163 z. -/
def route842 : Chain :=
  ⟨⟨7800774418, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7800774418 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 105860 (mod 131072): B = 7804903186 (mod 9663676416), clock 30, endpoint 312901562 + 387420489 z. -/
def route843 : Chain :=
  ⟨⟨7804903186, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7804903186 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 105925 (mod 131072): B = 7809695506 (mod 9663676416), clock 30, endpoint 313093685 + 387420489 z. -/
def route844 : Chain :=
  ⟨⟨7809695506, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7809695506 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 106421 (mod 131072): B = 7846264594 (mod 9663676416), clock 30, endpoint 943679261 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨7846264594, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846264594 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 106461 (mod 131072): B = 7849213714 (mod 9663676416), clock 30, endpoint 104892662 + 129140163 z. -/
def route846 : Chain :=
  ⟨⟨7849213714, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7849213714 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 106679 (mod 131072): B = 7865286418 (mod 9663676416), clock 30, endpoint 315322346 + 387420489 z. -/
def route847 : Chain :=
  ⟨⟨7865286418, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7865286418 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 106744 (mod 131072): B = 7870078738 (mod 9663676416), clock 30, endpoint 105171491 + 129140163 z. -/
def route848 : Chain :=
  ⟨⟨7870078738, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7870078738 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 106762 (mod 131072): B = 7871405842 (mod 9663676416), clock 30, endpoint 315567677 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨7871405842, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7871405842 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 106884 (mod 131072): B = 7880400658 (mod 9663676416), clock 30, endpoint 35103143 + 43046721 z. -/
def route850 : Chain :=
  ⟨⟨7880400658, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7880400658 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 106893 (mod 131072): B = 7881064210 (mod 9663676416), clock 30, endpoint 315954884 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨7881064210, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7881064210 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 106970 (mod 131072): B = 7886741266 (mod 9663676416), clock 30, endpoint 105394160 + 129140163 z. -/
def route852 : Chain :=
  ⟨⟨7886741266, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7886741266 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 106989 (mod 131072): B = 7888142098 (mod 9663676416), clock 30, endpoint 105412880 + 129140163 z. -/
def route853 : Chain :=
  ⟨⟨7888142098, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7888142098 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 107160 (mod 131072): B = 7900749586 (mod 9663676416), clock 30, endpoint 105581360 + 129140163 z. -/
def route854 : Chain :=
  ⟨⟨7900749586, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7900749586 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 107189 (mod 131072): B = 7902887698 (mod 9663676416), clock 30, endpoint 2851468157 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨7902887698, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7902887698 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 107326 (mod 131072): B = 7912988434 (mod 9663676416), clock 30, endpoint 2855112644 + 3486784401 z. -/
def route856 : Chain :=
  ⟨⟨7912988434, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7912988434 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 107628 (mod 131072): B = 7935254290 (mod 9663676416), clock 30, endpoint 318127385 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨7935254290, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7935254290 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 107722 (mod 131072): B = 7942184722 (mod 9663676416), clock 30, endpoint 955215686 + 1162261467 z. -/
def route858 : Chain :=
  ⟨⟨7942184722, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7942184722 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 107900 (mod 131072): B = 7955308306 (mod 9663676416), clock 30, endpoint 35436818 + 43046721 z. -/
def route859 : Chain :=
  ⟨⟨7955308306, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7955308306 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 107952 (mod 131072): B = 7959142162 (mod 9663676416), clock 30, endpoint 106361687 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨7959142162, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7959142162 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 108120 (mod 131072): B = 7971528466 (mod 9663676416), clock 30, endpoint 319581632 + 387420489 z. -/
def route861 : Chain :=
  ⟨⟨7971528466, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7971528466 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 108130 (mod 131072): B = 7972265746 (mod 9663676416), clock 30, endpoint 319611188 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨7972265746, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7972265746 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 108159 (mod 131072): B = 7974403858 (mod 9663676416), clock 30, endpoint 11840627 + 14348907 z. -/
def route863 : Chain :=
  ⟨⟨7974403858, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7974403858 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 108271 (mod 131072): B = 7982661394 (mod 9663676416), clock 30, endpoint 106675985 + 129140163 z. -/
def route864 : Chain :=
  ⟨⟨7982661394, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7982661394 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 108293 (mod 131072): B = 7984283410 (mod 9663676416), clock 30, endpoint 960278942 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨7984283410, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7984283410 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 108306 (mod 131072): B = 7985241874 (mod 9663676416), clock 30, endpoint 320131406 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨7985241874, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7985241874 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 108496 (mod 131072): B = 7999250194 (mod 9663676416), clock 30, endpoint 962079014 + 1162261467 z. -/
def route867 : Chain :=
  ⟨⟨7999250194, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7999250194 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 108890 (mod 131072): B = 8028299026 (mod 9663676416), clock 30, endpoint 965572751 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨8028299026, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8028299026 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 108913 (mod 131072): B = 8029994770 (mod 9663676416), clock 30, endpoint 107308523 + 129140163 z. -/
def route869 : Chain :=
  ⟨⟨8029994770, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8029994770 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 108964 (mod 131072): B = 8033754898 (mod 9663676416), clock 30, endpoint 322076312 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨8033754898, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8033754898 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 109122 (mod 131072): B = 8045403922 (mod 9663676416), clock 30, endpoint 2902889927 + 3486784401 z. -/
def route871 : Chain :=
  ⟨⟨8045403922, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8045403922 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 109144 (mod 131072): B = 8047025938 (mod 9663676416), clock 30, endpoint 35845373 + 43046721 z. -/
def route872 : Chain :=
  ⟨⟨8047025938, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8047025938 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 109155 (mod 131072): B = 8047836946 (mod 9663676416), clock 30, endpoint 322640867 + 387420489 z. -/
def route873 : Chain :=
  ⟨⟨8047836946, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8047836946 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 109362 (mod 131072): B = 8063098642 (mod 9663676416), clock 30, endpoint 323252714 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨8063098642, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8063098642 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 109431 (mod 131072): B = 8068185874 (mod 9663676416), clock 30, endpoint 323456663 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨8068185874, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8068185874 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 109698 (mod 131072): B = 8087871250 (mod 9663676416), clock 30, endpoint 972737570 + 1162261467 z. -/
def route876 : Chain :=
  ⟨⟨8087871250, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8087871250 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 109801 (mod 131072): B = 8095465234 (mod 9663676416), clock 30, endpoint 973650908 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨8095465234, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8095465234 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 110041 (mod 131072): B = 8113159954 (mod 9663676416), clock 30, endpoint 975779075 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨8113159954, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8113159954 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 110625 (mod 131072): B = 8156217106 (mod 9663676416), clock 30, endpoint 326985869 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨8156217106, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8156217106 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 110637 (mod 131072): B = 8157101842 (mod 9663676416), clock 30, endpoint 327021338 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨8157101842, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8157101842 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 110747 (mod 131072): B = 8165211922 (mod 9663676416), clock 30, endpoint 8838354791 + 10460353203 z. -/
def route881 : Chain :=
  ⟨⟨8165211922, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8165211922 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 110869 (mod 131072): B = 8174206738 (mod 9663676416), clock 30, endpoint 983121239 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨8174206738, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8174206738 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 110947 (mod 131072): B = 8179957522 (mod 9663676416), clock 30, endpoint 109312544 + 129140163 z. -/
def route883 : Chain :=
  ⟨⟨8179957522, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8179957522 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 111134 (mod 131072): B = 8193744658 (mod 9663676416), clock 30, endpoint 328490363 + 387420489 z. -/
def route884 : Chain :=
  ⟨⟨8193744658, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8193744658 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 111180 (mod 131072): B = 8197136146 (mod 9663676416), clock 30, endpoint 36514037 + 43046721 z. -/
def route885 : Chain :=
  ⟨⟨8197136146, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8197136146 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 111268 (mod 131072): B = 8203624210 (mod 9663676416), clock 30, endpoint 109628813 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨8203624210, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8203624210 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 111378 (mod 131072): B = 8211734290 (mod 9663676416), clock 30, endpoint 987634721 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨8211734290, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8211734290 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 111400 (mod 131072): B = 8213356306 (mod 9663676416), clock 30, endpoint 329276603 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨8213356306, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8213356306 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 111623 (mod 131072): B = 8229797650 (mod 9663676416), clock 30, endpoint 8908265000 + 10460353203 z. -/
def route889 : Chain :=
  ⟨⟨8229797650, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8229797650 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 111941 (mod 131072): B = 8253243154 (mod 9663676416), clock 30, endpoint 992627039 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨8253243154, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8253243154 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 112075 (mod 131072): B = 8263122706 (mod 9663676416), clock 30, endpoint 8944337378 + 10460353203 z. -/
def route891 : Chain :=
  ⟨⟨8263122706, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8263122706 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 112193 (mod 131072): B = 8271822610 (mod 9663676416), clock 30, endpoint 110540180 + 129140163 z. -/
def route892 : Chain :=
  ⟨⟨8271822610, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8271822610 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 112378 (mod 131072): B = 8285462290 (mod 9663676416), clock 30, endpoint 332167358 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨8285462290, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8285462290 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 112424 (mod 131072): B = 8288853778 (mod 9663676416), clock 30, endpoint 36922592 + 43046721 z. -/
def route894 : Chain :=
  ⟨⟨8288853778, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8288853778 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 112455 (mod 131072): B = 8291139346 (mod 9663676416), clock 30, endpoint 110798318 + 129140163 z. -/
def route895 : Chain :=
  ⟨⟨8291139346, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8291139346 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 112481 (mod 131072): B = 8293056274 (mod 9663676416), clock 30, endpoint 36941312 + 43046721 z. -/
def route896 : Chain :=
  ⟨⟨8293056274, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8293056274 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 112880 (mod 131072): B = 8322473746 (mod 9663676416), clock 30, endpoint 333651161 + 387420489 z. -/
def route897 : Chain :=
  ⟨⟨8322473746, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8322473746 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 112887 (mod 131072): B = 8322989842 (mod 9663676416), clock 30, endpoint 333671852 + 387420489 z. -/
def route898 : Chain :=
  ⟨⟨8322989842, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8322989842 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 113005 (mod 131072): B = 8331689746 (mod 9663676416), clock 30, endpoint 1002061901 + 1162261467 z. -/
def route899 : Chain :=
  ⟨⟨8331689746, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8331689746 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 113125 (mod 131072): B = 8340537106 (mod 9663676416), clock 30, endpoint 334375328 + 387420489 z. -/
def route900 : Chain :=
  ⟨⟨8340537106, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8340537106 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 113250 (mod 131072): B = 8349753106 (mod 9663676416), clock 30, endpoint 1004234402 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨8349753106, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8349753106 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 113389 (mod 131072): B = 8360001298 (mod 9663676416), clock 30, endpoint 335155655 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨8360001298, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360001298 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 113473 (mod 131072): B = 8366194450 (mod 9663676416), clock 30, endpoint 111801314 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨8366194450, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8366194450 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 113848 (mod 131072): B = 8393842450 (mod 9663676416), clock 30, endpoint 336512360 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨8393842450, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8393842450 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 113889 (mod 131072): B = 8396865298 (mod 9663676416), clock 30, endpoint 112211183 + 129140163 z. -/
def route905 : Chain :=
  ⟨⟨8396865298, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8396865298 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 114131 (mod 131072): B = 8414707474 (mod 9663676416), clock 30, endpoint 337348847 + 387420489 z. -/
def route906 : Chain :=
  ⟨⟨8414707474, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8414707474 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 114172 (mod 131072): B = 8417730322 (mod 9663676416), clock 30, endpoint 112490012 + 129140163 z. -/
def route907 : Chain :=
  ⟨⟨8417730322, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417730322 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 114208 (mod 131072): B = 8420384530 (mod 9663676416), clock 30, endpoint 112525481 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨8420384530, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8420384530 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 114457 (mod 131072): B = 8438742802 (mod 9663676416), clock 30, endpoint 112770812 + 129140163 z. -/
def route909 : Chain :=
  ⟨⟨8438742802, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8438742802 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 114563 (mod 131072): B = 8446557970 (mod 9663676416), clock 30, endpoint 9142895108 + 10460353203 z. -/
def route910 : Chain :=
  ⟨⟨8446557970, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8446557970 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 114677 (mod 131072): B = 8454962962 (mod 9663676416), clock 30, endpoint 1016888114 + 1162261467 z. -/
def route911 : Chain :=
  ⟨⟨8454962962, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8454962962 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 114679 (mod 131072): B = 8455110418 (mod 9663676416), clock 30, endpoint 112989539 + 129140163 z. -/
def route912 : Chain :=
  ⟨⟨8455110418, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8455110418 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 114866 (mod 131072): B = 8468897554 (mod 9663676416), clock 30, endpoint 339521348 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨8468897554, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8468897554 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 115026 (mod 131072): B = 8480694034 (mod 9663676416), clock 30, endpoint 1019982818 + 1162261467 z. -/
def route914 : Chain :=
  ⟨⟨8480694034, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8480694034 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 115473 (mod 131072): B = 8513650450 (mod 9663676416), clock 30, endpoint 113771837 + 129140163 z. -/
def route915 : Chain :=
  ⟨⟨8513650450, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8513650450 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 115581 (mod 131072): B = 8521613074 (mod 9663676416), clock 30, endpoint 9224137784 + 10460353203 z. -/
def route916 : Chain :=
  ⟨⟨8521613074, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8521613074 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 115620 (mod 131072): B = 8524488466 (mod 9663676416), clock 30, endpoint 341750009 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨8524488466, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8524488466 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 115699 (mod 131072): B = 8530312978 (mod 9663676416), clock 30, endpoint 113994506 + 129140163 z. -/
def route918 : Chain :=
  ⟨⟨8530312978, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8530312978 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 115770 (mod 131072): B = 8535547666 (mod 9663676416), clock 30, endpoint 342193376 + 387420489 z. -/
def route919 : Chain :=
  ⟨⟨8535547666, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8535547666 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 115845 (mod 131072): B = 8541077266 (mod 9663676416), clock 30, endpoint 1027245179 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨8541077266, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8541077266 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 115978 (mod 131072): B = 8550883090 (mod 9663676416), clock 30, endpoint 1028424539 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨8550883090, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8550883090 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 116034 (mod 131072): B = 8555011858 (mod 9663676416), clock 30, endpoint 342973703 + 387420489 z. -/
def route922 : Chain :=
  ⟨⟨8555011858, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8555011858 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 116244 (mod 131072): B = 8570494738 (mod 9663676416), clock 30, endpoint 114531473 + 129140163 z. -/
def route923 : Chain :=
  ⟨⟨8570494738, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8570494738 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 116279 (mod 131072): B = 8573075218 (mod 9663676416), clock 30, endpoint 343697870 + 387420489 z. -/
def route924 : Chain :=
  ⟨⟨8573075218, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8573075218 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 116413 (mod 131072): B = 8582954770 (mod 9663676416), clock 30, endpoint 114697982 + 129140163 z. -/
def route925 : Chain :=
  ⟨⟨8582954770, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8582954770 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 116527 (mod 131072): B = 8591359762 (mod 9663676416), clock 30, endpoint 114810302 + 129140163 z. -/
def route926 : Chain :=
  ⟨⟨8591359762, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591359762 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 116658 (mod 131072): B = 8601018130 (mod 9663676416), clock 30, endpoint 114939371 + 129140163 z. -/
def route927 : Chain :=
  ⟨⟨8601018130, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8601018130 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 116674 (mod 131072): B = 8602197778 (mod 9663676416), clock 30, endpoint 3103788638 + 3486784401 z. -/
def route928 : Chain :=
  ⟨⟨8602197778, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8602197778 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 116714 (mod 131072): B = 8605146898 (mod 9663676416), clock 30, endpoint 344983637 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨8605146898, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8605146898 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 116753 (mod 131072): B = 8608022290 (mod 9663676416), clock 30, endpoint 115032971 + 129140163 z. -/
def route930 : Chain :=
  ⟨⟨8608022290, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8608022290 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 116826 (mod 131072): B = 8613404434 (mod 9663676416), clock 30, endpoint 345314684 + 387420489 z. -/
def route931 : Chain :=
  ⟨⟨8613404434, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8613404434 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 117169 (mod 131072): B = 8638693138 (mod 9663676416), clock 30, endpoint 115442840 + 129140163 z. -/
def route932 : Chain :=
  ⟨⟨8638693138, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8638693138 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 117714 (mod 131072): B = 8678874898 (mod 9663676416), clock 30, endpoint 115979807 + 129140163 z. -/
def route933 : Chain :=
  ⟨⟨8678874898, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8678874898 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 118184 (mod 131072): B = 8713527058 (mod 9663676416), clock 30, endpoint 349328639 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨8713527058, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8713527058 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 118323 (mod 131072): B = 8723775250 (mod 9663676416), clock 30, endpoint 12953315 + 14348907 z. -/
def route935 : Chain :=
  ⟨⟨8723775250, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8723775250 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 118610 (mod 131072): B = 8744935186 (mod 9663676416), clock 30, endpoint 350587802 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨8744935186, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8744935186 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 118636 (mod 131072): B = 8746852114 (mod 9663676416), clock 30, endpoint 350664653 + 387420489 z. -/
def route937 : Chain :=
  ⟨⟨8746852114, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8746852114 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 118693 (mod 131072): B = 8751054610 (mod 9663676416), clock 30, endpoint 350833133 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨8751054610, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8751054610 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 118842 (mod 131072): B = 8762040082 (mod 9663676416), clock 30, endpoint 1053820631 + 1162261467 z. -/
def route939 : Chain :=
  ⟨⟨8762040082, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8762040082 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 118875 (mod 131072): B = 8764473106 (mod 9663676416), clock 30, endpoint 3162339758 + 3486784401 z. -/
def route940 : Chain :=
  ⟨⟨8764473106, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8764473106 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 119316 (mod 131072): B = 8796987154 (mod 9663676416), clock 30, endpoint 352674587 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨8796987154, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8796987154 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 119405 (mod 131072): B = 8803548946 (mod 9663676416), clock 30, endpoint 1058812949 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨8803548946, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8803548946 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 119678 (mod 131072): B = 8823676690 (mod 9663676416), clock 30, endpoint 353744579 + 387420489 z. -/
def route943 : Chain :=
  ⟨⟨8823676690, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8823676690 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 120011 (mod 131072): B = 8848228114 (mod 9663676416), clock 30, endpoint 354728855 + 387420489 z. -/
def route944 : Chain :=
  ⟨⟨8848228114, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848228114 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 120067 (mod 131072): B = 8852356882 (mod 9663676416), clock 30, endpoint 1064683136 + 1162261467 z. -/
def route945 : Chain :=
  ⟨⟨8852356882, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8852356882 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 120080 (mod 131072): B = 8853315346 (mod 9663676416), clock 30, endpoint 354932804 + 387420489 z. -/
def route946 : Chain :=
  ⟨⟨8853315346, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8853315346 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 120475 (mod 131072): B = 8882437906 (mod 9663676416), clock 30, endpoint 3204903044 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨8882437906, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8882437906 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 120482 (mod 131072): B = 8882954002 (mod 9663676416), clock 30, endpoint 356121029 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨8882954002, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8882954002 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 120711 (mod 131072): B = 8899837714 (mod 9663676416), clock 30, endpoint 118932635 + 129140163 z. -/
def route949 : Chain :=
  ⟨⟨8899837714, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8899837714 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 120840 (mod 131072): B = 8909348626 (mod 9663676416), clock 30, endpoint 9643838393 + 10460353203 z. -/
def route950 : Chain :=
  ⟨⟨8909348626, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8909348626 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 120841 (mod 131072): B = 8909422354 (mod 9663676416), clock 30, endpoint 357182156 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨8909422354, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8909422354 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 121067 (mod 131072): B = 8926084882 (mod 9663676416), clock 30, endpoint 357850163 + 387420489 z. -/
def route952 : Chain :=
  ⟨⟨8926084882, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8926084882 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 121075 (mod 131072): B = 8926674706 (mod 9663676416), clock 30, endpoint 39763757 + 43046721 z. -/
def route953 : Chain :=
  ⟨⟨8926674706, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8926674706 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 121330 (mod 131072): B = 8945475346 (mod 9663676416), clock 30, endpoint 1075882601 + 1162261467 z. -/
def route954 : Chain :=
  ⟨⟨8945475346, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8945475346 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 121672 (mod 131072): B = 8970690322 (mod 9663676416), clock 30, endpoint 119879471 + 129140163 z. -/
def route955 : Chain :=
  ⟨⟨8970690322, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8970690322 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 121695 (mod 131072): B = 8972386066 (mod 9663676416), clock 30, endpoint 119902133 + 129140163 z. -/
def route956 : Chain :=
  ⟨⟨8972386066, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8972386066 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 121821 (mod 131072): B = 8981675794 (mod 9663676416), clock 30, endpoint 360078824 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨8981675794, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8981675794 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 122064 (mod 131072): B = 8999591698 (mod 9663676416), clock 30, endpoint 1082391236 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨8999591698, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8999591698 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 122088 (mod 131072): B = 9001361170 (mod 9663676416), clock 30, endpoint 120289340 + 129140163 z. -/
def route959 : Chain :=
  ⟨⟨9001361170, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9001361170 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 122330 (mod 131072): B = 9019203346 (mod 9663676416), clock 30, endpoint 361583318 + 387420489 z. -/
def route960 : Chain :=
  ⟨⟨9019203346, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9019203346 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 122428 (mod 131072): B = 9026428690 (mod 9663676416), clock 30, endpoint 120624329 + 129140163 z. -/
def route961 : Chain :=
  ⟨⟨9026428690, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9026428690 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 122490 (mod 131072): B = 9030999826 (mod 9663676416), clock 30, endpoint 1086168728 + 1162261467 z. -/
def route962 : Chain :=
  ⟨⟨9030999826, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9030999826 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 122499 (mod 131072): B = 9031663378 (mod 9663676416), clock 30, endpoint 362082845 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨9031663378, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9031663378 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 122596 (mod 131072): B = 9038814994 (mod 9663676416), clock 30, endpoint 362369558 + 387420489 z. -/
def route964 : Chain :=
  ⟨⟨9038814994, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9038814994 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 122878 (mod 131072): B = 9059606290 (mod 9663676416), clock 30, endpoint 121067696 + 129140163 z. -/
def route965 : Chain :=
  ⟨⟨9059606290, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9059606290 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 123048 (mod 131072): B = 9072140050 (mod 9663676416), clock 30, endpoint 363705572 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨9072140050, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9072140050 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 123054 (mod 131072): B = 9072582418 (mod 9663676416), clock 30, endpoint 40413701 + 43046721 z. -/
def route967 : Chain :=
  ⟨⟨9072582418, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9072582418 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 123077 (mod 131072): B = 9074278162 (mod 9663676416), clock 30, endpoint 363791288 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨9074278162, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9074278162 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 123083 (mod 131072): B = 9074720530 (mod 9663676416), clock 30, endpoint 1091427068 + 1162261467 z. -/
def route969 : Chain :=
  ⟨⟨9074720530, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9074720530 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 123103 (mod 131072): B = 9076195090 (mod 9663676416), clock 30, endpoint 3274813253 + 3486784401 z. -/
def route970 : Chain :=
  ⟨⟨9076195090, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9076195090 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 123202 (mod 131072): B = 9083494162 (mod 9663676416), clock 30, endpoint 1092482282 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨9083494162, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9083494162 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 123425 (mod 131072): B = 9099935506 (mod 9663676416), clock 30, endpoint 121606634 + 129140163 z. -/
def route972 : Chain :=
  ⟨⟨9099935506, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9099935506 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 123497 (mod 131072): B = 9105243922 (mod 9663676416), clock 30, endpoint 88702950170 + 94143178827 z. -/
def route973 : Chain :=
  ⟨⟨9105243922, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9105243922 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 123620 (mod 131072): B = 9114312466 (mod 9663676416), clock 30, endpoint 40599587 + 43046721 z. -/
def route974 : Chain :=
  ⟨⟨9114312466, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9114312466 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 123800 (mod 131072): B = 9127583506 (mod 9663676416), clock 30, endpoint 365928320 + 387420489 z. -/
def route975 : Chain :=
  ⟨⟨9127583506, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9127583506 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 123877 (mod 131072): B = 9133260562 (mod 9663676416), clock 30, endpoint 122051972 + 129140163 z. -/
def route976 : Chain :=
  ⟨⟨9133260562, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9133260562 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 124072 (mod 131072): B = 9147637522 (mod 9663676416), clock 30, endpoint 40748033 + 43046721 z. -/
def route977 : Chain :=
  ⟨⟨9147637522, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9147637522 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 124122 (mod 131072): B = 9151323922 (mod 9663676416), clock 30, endpoint 122293361 + 129140163 z. -/
def route978 : Chain :=
  ⟨⟨9151323922, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9151323922 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 124309 (mod 131072): B = 9165111058 (mod 9663676416), clock 30, endpoint 367432814 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨9165111058, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9165111058 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 124402 (mod 131072): B = 9171967762 (mod 9663676416), clock 30, endpoint 3309369311 + 3486784401 z. -/
def route980 : Chain :=
  ⟨⟨9171967762, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9171967762 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 124459 (mod 131072): B = 9176170258 (mod 9663676416), clock 30, endpoint 3310885631 + 3486784401 z. -/
def route981 : Chain :=
  ⟨⟨9176170258, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9176170258 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 124469 (mod 131072): B = 9176907538 (mod 9663676416), clock 30, endpoint 1103717216 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨9176907538, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9176907538 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 124629 (mod 131072): B = 9188704018 (mod 9663676416), clock 30, endpoint 1105135994 + 1162261467 z. -/
def route983 : Chain :=
  ⟨⟨9188704018, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9188704018 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 124669 (mod 131072): B = 9191653138 (mod 9663676416), clock 30, endpoint 122832299 + 129140163 z. -/
def route984 : Chain :=
  ⟨⟨9191653138, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9191653138 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 125137 (mod 131072): B = 9226157842 (mod 9663676416), clock 30, endpoint 29960296382 + 31381059609 z. -/
def route985 : Chain :=
  ⟨⟨9226157842, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9226157842 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 125178 (mod 131072): B = 9229180690 (mod 9663676416), clock 30, endpoint 123333797 + 129140163 z. -/
def route986 : Chain :=
  ⟨⟨9229180690, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9229180690 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 125445 (mod 131072): B = 9248866066 (mod 9663676416), clock 30, endpoint 1112371751 + 1162261467 z. -/
def route987 : Chain :=
  ⟨⟨9248866066, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9248866066 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 125553 (mod 131072): B = 9256828690 (mod 9663676416), clock 30, endpoint 371109809 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨9256828690, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9256828690 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 125571 (mod 131072): B = 9258155794 (mod 9663676416), clock 30, endpoint 1113489038 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨9258155794, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9258155794 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 125599 (mod 131072): B = 9260220178 (mod 9663676416), clock 30, endpoint 41249531 + 43046721 z. -/
def route990 : Chain :=
  ⟨⟨9260220178, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9260220178 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 125602 (mod 131072): B = 9260441362 (mod 9663676416), clock 30, endpoint 1113763925 + 1162261467 z. -/
def route991 : Chain :=
  ⟨⟨9260441362, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9260441362 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 125630 (mod 131072): B = 9262505746 (mod 9663676416), clock 30, endpoint 123779135 + 129140163 z. -/
def route992 : Chain :=
  ⟨⟨9262505746, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9262505746 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 125656 (mod 131072): B = 9264422674 (mod 9663676416), clock 30, endpoint 41268251 + 43046721 z. -/
def route993 : Chain :=
  ⟨⟨9264422674, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9264422674 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 125874 (mod 131072): B = 9280495378 (mod 9663676416), clock 30, endpoint 372058616 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨9280495378, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9280495378 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 126074 (mod 131072): B = 9295240978 (mod 9663676416), clock 30, endpoint 372649772 + 387420489 z. -/
def route995 : Chain :=
  ⟨⟨9295240978, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9295240978 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 126895 (mod 131072): B = 9355771666 (mod 9663676416), clock 30, endpoint 125025491 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨9355771666, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9355771666 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 127064 (mod 131072): B = 9368231698 (mod 9663676416), clock 30, endpoint 125192000 + 129140163 z. -/
def route997 : Chain :=
  ⟨⟨9368231698, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9368231698 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 127175 (mod 131072): B = 9376415506 (mod 9663676416), clock 30, endpoint 375904091 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨9376415506, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9376415506 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 127347 (mod 131072): B = 9389096722 (mod 9663676416), clock 30, endpoint 125470829 + 129140163 z. -/
def route999 : Chain :=
  ⟨⟨9389096722, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9389096722 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 127402 (mod 131072): B = 9393151762 (mod 9663676416), clock 30, endpoint 125525018 + 129140163 z. -/
def route1000 : Chain :=
  ⟨⟨9393151762, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9393151762 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 127544 (mod 131072): B = 9403621138 (mod 9663676416), clock 30, endpoint 376994774 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨9403621138, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9403621138 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 127573 (mod 131072): B = 9405759250 (mod 9663676416), clock 30, endpoint 125693498 + 129140163 z. -/
def route1002 : Chain :=
  ⟨⟨9405759250, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9405759250 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 128135 (mod 131072): B = 9447194386 (mod 9663676416), clock 30, endpoint 1136224928 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨9447194386, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9447194386 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 128148 (mod 131072): B = 9448152850 (mod 9663676416), clock 30, endpoint 42086675 + 43046721 z. -/
def route1004 : Chain :=
  ⟨⟨9448152850, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9448152850 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 128196 (mod 131072): B = 9451691794 (mod 9663676416), clock 30, endpoint 126307316 + 129140163 z. -/
def route1005 : Chain :=
  ⟨⟨9451691794, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9451691794 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 128379 (mod 131072): B = 9465184018 (mod 9663676416), clock 30, endpoint 3415165679 + 3486784401 z. -/
def route1006 : Chain :=
  ⟨⟨9465184018, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9465184018 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 128648 (mod 131072): B = 9485016850 (mod 9663676416), clock 30, endpoint 126752654 + 129140163 z. -/
def route1007 : Chain :=
  ⟨⟨9485016850, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485016850 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 128794 (mod 131072): B = 9495781138 (mod 9663676416), clock 30, endpoint 1142068511 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨9495781138, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9495781138 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 129303 (mod 131072): B = 9533308690 (mod 9663676416), clock 30, endpoint 1146581993 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨9533308690, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9533308690 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 129334 (mod 131072): B = 9535594258 (mod 9663676416), clock 30, endpoint 1146856880 + 1162261467 z. -/
def route1010 : Chain :=
  ⟨⟨9535594258, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9535594258 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 129380 (mod 131072): B = 9538985746 (mod 9663676416), clock 30, endpoint 382421594 + 387420489 z. -/
def route1011 : Chain :=
  ⟨⟨9538985746, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9538985746 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 129381 (mod 131072): B = 9539059474 (mod 9663676416), clock 30, endpoint 127474850 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨9539059474, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9539059474 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 129602 (mod 131072): B = 9555353362 (mod 9663676416), clock 30, endpoint 1149233330 + 1162261467 z. -/
def route1013 : Chain :=
  ⟨⟨9555353362, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9555353362 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 129931 (mod 131072): B = 9579609874 (mod 9663676416), clock 30, endpoint 1152150689 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨9579609874, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9579609874 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 130032 (mod 131072): B = 9587056402 (mod 9663676416), clock 30, endpoint 384348764 + 387420489 z. -/
def route1015 : Chain :=
  ⟨⟨9587056402, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9587056402 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 130038 (mod 131072): B = 9587498770 (mod 9663676416), clock 30, endpoint 1153099496 + 1162261467 z. -/
def route1016 : Chain :=
  ⟨⟨9587498770, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9587498770 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 130180 (mod 131072): B = 9597968146 (mod 9663676416), clock 30, endpoint 42754025 + 43046721 z. -/
def route1017 : Chain :=
  ⟨⟨9597968146, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9597968146 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 130805 (mod 131072): B = 9644048146 (mod 9663676416), clock 30, endpoint 386633585 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨9644048146, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9644048146 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 130832 (mod 131072): B = 9646038802 (mod 9663676416), clock 30, endpoint 128904464 + 129140163 z. -/
def route1019 : Chain :=
  ⟨⟨9646038802, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9646038802 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 131024 (mod 131072): B = 9660194578 (mod 9663676416), clock 30, endpoint 3485528111 + 3486784401 z. -/
def route1020 : Chain :=
  ⟨⟨9660194578, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9660194578 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Depth17
