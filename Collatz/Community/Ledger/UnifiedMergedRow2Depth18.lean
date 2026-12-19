import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,2) depth 18: 1202 merged classes

Row (2,2) is `B = 658 + 2304 n` (mali's V J map n-70e7a5cbda).
Depth <= 17 merged classes were formalized separately
(UnifiedMergedRow2, UnifiedMergedRow2Depth12, UnifiedMergedRow2Depth13,
UnifiedMergedRow2Depth14, UnifiedMergedRow2Depth15,
UnifiedMergedRow2Depth16, UnifiedMergedRow2Depth17); these are the
minimal equal-clock merged classes at depth 18, excluding largest
subclasses:
n = 176, 286, 592, 913, 1653, 1722, 2222, 2280, 2448, 2550, 2751, 3102, 3135, 3229, 3283, 3286, 3432, 3560, 3706, 3987, 4419, 4622, 4678, 4776, 5214, 5270, 5490, 5627, 5721, 6307, 6651, 6736, 6846, 7473, 7496, 7594, 7774, 7864, 8067, 8450, 8526, 8606, 8838, 8874, 9624, 9662, 9936, 9992, 10120, 10559, 10584, 11182, 11272, 12355, 12517, 12563, 12850, 13126, 13178, 13493, 13695, 13822, 14432, 14542, 14622, 14642, 15306, 15398, 15434, 15963, 16403, 16586, 16642, 17584, 18002, 18390, 18417, 18576, 19441, 19464, 19518, 19746, 19811, 19966, 20272, 20654, 21958, 22030, 22165, 22469, 22560, 22630, 23075, 23301, 23439, 23478, 23586, 23704, 23714, 24144, 24355, 24358, 24392, 24456, 24778, 24950, 25284, 25307, 25360, 25566, 25586, 25603, 25893, 26208, 26416, 26591, 27747, 28102, 28351, 28497, 28505, 28518, 28520, 28590, 29340, 29506, 29631, 29770, 29853, 30038, 30264, 30670, 30674, 30936, 31192, 31282, 31570, 31730, 31905, 32024, 32345, 32438, 32547, 32584, 33059, 33220, 33416, 33813, 34192, 34222, 34302, 34510, 34518, 34662, 34690, 34783, 34930, 35281, 35352, 35578, 35680, 35878, 35935, 36232, 36250, 36434, 36789, 37496, 37622, 38480, 38730, 38742, 39258, 39650, 39832, 39952, 39976, 40097, 40626, 40709, 40847, 41546, 41617, 41727, 41838, 41910, 42203, 42438, 42810, 42882, 42936, 43158, 43193, 43266, 43349, 43414, 43779, 43824, 44035, 44038, 44056, 44606, 45027, 45155, 45266, 45558, 46088, 46096, 46499, 46591, 46819, 46833, 46878, 46952, 47134, 47427, 47601, 47782, 47966, 48198, 48250, 48470, 48472, 48728, 48881, 48998, 49138, 49846, 50118, 50134, 50579, 50594, 50598, 50632, 50787, 50872, 51291, 51337, 51402, 51410, 51547, 51854, 51923, 52227, 52245, 52378, 52831, 52952, 53055, 53530, 53597, 53624, 53694, 53711, 53784, 54053, 54220, 54342, 54776, 55448, 55478, 55600, 55811, 55912, 56186, 56678, 56914, 57343, 57488, 57576, 58047, 58160, 58266, 58824, 58938, 58971, 59027, 59171, 59208, 59326, 59512, 59656, 60014, 60090, 60270, 60307, 60902, 61086, 61160, 61208, 61553, 61590, 61846, 62250, 62334, 62890, 62966, 63459, 63474, 63662, 63699, 64048, 64229, 64652, 64826, 64926, 64970, 66064, 66182, 66354, 66474, 66558, 66704, 66867, 66904, 66949, 67160, 67352, 67432, 67564, 67731, 67819, 67859, 67967, 68115, 68134, 68226, 68280, 68390, 68443, 68462, 68574, 68678, 68773, 68894, 69506, 69582, 69728, 69745, 70038, 70467, 70608, 70736, 71176, 71378, 71505, 71542, 71558, 71798, 71888, 72046, 72153, 72177, 72966, 72999, 73171, 73414, 73430, 73501, 73594, 73998, 74022, 74290, 75042, 75059, 75298, 75352, 75672, 75678, 75775, 75922, 76050, 76490, 76555, 76635, 76819, 76856, 76965, 77112, 77147, 77150, 77864, 77950, 78117, 78170, 78688, 78744, 79010, 79066, 79322, 79336, 79514, 79619, 79642, 79974, 80080, 80142, 80760, 80888, 81218, 81645, 81688, 81855, 82170, 82426, 83139, 83294, 83404, 83650, 83728, 83801, 84002, 84057, 84168, 84650, 84918, 85072, 85448, 85670, 85786, 86074, 86202, 86523, 86547, 86876, 87032, 87170, 87875, 87890, 88355, 89042, 89052, 89113, 89170, 89368, 90269, 90288, 90386, 90590, 91070, 91290, 91331, 91478, 91614, 91864, 92186, 92346, 92536, 92560, 92646, 92761, 93083, 93091, 93106, 93347, 93405, 93432, 93730, 93798, 94032, 94594, 94630, 94739, 94978, 95253, 95301, 95449, 95602, 95730, 95854, 96217, 96255, 96296, 96710, 96792, 96848, 96882, 97123, 97178, 97257, 97544, 97575, 97630, 97850, 98127, 98424, 98531, 98746, 98751, 98979, 99313, 99374, 99688, 99944, 100110, 100657, 100934, 101246, 101390, 101922, 102489, 102858, 103059, 103112, 103267, 103589, 103682, 103717, 103738, 103939, 104102, 104598, 104654, 104782, 104835, 105074, 105310, 105603, 105747, 105766, 105862, 106394, 106467, 106704, 106822, 106863, 106943, 107219, 107327, 107455, 107566, 107640, 107779, 107806, 108502, 108816, 109355, 109636, 109912, 110002, 110066, 110536, 110624, 110627, 110681, 110783, 110920, 110975, 111080, 111503, 112661, 112930, 112954, 113154, 113410, 113413, 113712, 113777, 113816, 114130, 114518, 114934, 115107, 115673, 115804, 115976, 116179, 116382, 116394, 116528, 117955, 118194, 118293, 118430, 118468, 118965, 119026, 119091, 119331, 119360, 119624, 119832, 119942, 120174, 120248, 120272, 120630, 120675, 120723, 121078, 121290, 121488, 121602, 121689, 121842, 122006, 122499, 123452, 123454, 123582, 123614, 124014, 124334, 125562, 125586, 125614, 126392, 126530, 127174, 127248, 127320, 127333, 128262, 128822, 129059, 129096, 129299, 129301, 129352, 129681, 130691, 130723, 131168, 131590, 131644, 131698, 131706, 131792, 131843, 131857, 132121, 132443, 132451, 132562, 132765, 132834, 133115, 133301, 133806, 134190, 134320, 134722, 135011, 135359, 135622, 136070, 136208, 136242, 136482, 136497, 137430, 137544, 139174, 139304, 139663, 139952, 140294, 140355, 140380, 140899, 140932, 141046, 141146, 141522, 141686, 141886, 141950, 142326, 142334, 142426, 142744, 142847, 143186, 144434, 144488, 144818, 144990, 145241, 145266, 145590, 146261, 146360, 146579, 146770, 146870, 147000, 147110, 147112, 147163, 147640, 147728, 148078, 148174, 148371, 148506, 148821, 149057, 149438, 149668, 149752, 149786, 149862, 150022, 150024, 150152, 150335, 150654, 150874, 151014, 151032, 151600, 151674, 151686, 151761, 152314, 152770, 152954, 153042, 153048, 153414, 153475, 154018, 154019, 154308, 154318, 154623, 155062, 155066, 155288, 155338, 155355, 155446, 155466, 156252, 156346, 156517, 156712, 156786, 156851, 156912, 157061, 157315, 157443, 157445, 157446, 157763, 157791, 158160, 158268, 158609, 158682, 158801, 158984, 159013, 159039, 159192, 159578, 159921, 160430, 160579, 160962, 161178, 161474, 162302, 162344, 162424, 162751, 163077, 163157, 163235, 163422, 163474, 163590, 163728, 163994, 164005, 164095, 164134, 164298, 164518, 164946, 165011, 165240, 165574, 165983, 166792, 166880, 166938, 167438, 167738, 168184, 168419, 168456, 168654, 168659, 168674, 168990, 169283, 169448, 169778, 170032, 170254, 170398, 170554, 171058, 171230, 171910, 171920, 172067, 172106, 172194, 172450, 173150, 173158, 173442, 173498, 173678, 173685, 173770, 173998, 174170, 174744, 174762, 174914, 174982, 175134, 175198, 175234, 175464, 175550, 175898, 176392, 176592, 176611, 176710, 176998, 177144, 177215, 177471, 177790, 177926, 178371, 179984, 180240, 180558, 180642, 181686, 181694, 181706, 181827, 181906, 182012, 182024, 182458, 183154, 183185, 184226, 184323, 184894, 185030, 185298, 185518, 185554, 185606, 185663, 187071, 187338, 187369, 187418, 187586, 188664, 188721, 188722, 188774, 188878, 189091, 189327, 189384, 189670, 190246, 190563, 190686, 191176, 191874, 192933, 193030, 193120, 193178, 193379, 193398, 193978, 194424, 194536, 194606, 195107, 195254, 195979, 196146, 196234, 196390, 196530, 196678, 196690, 197188, 197246, 198381, 198712, 199057, 199322, 199387, 199717, 199738, 199850, 199920, 200083, 200558, 200568, 200910, 201218, 201312, 201366, 201548, 201586, 201841, 201916, 201955, 202120, 202134, 202790, 203235, 204026, 204371, 204510, 204611, 204630, 205104, 205234, 205274, 205326, 205617, 205882, 205950, 206321, 206532, 206680, 206774, 207103, 207155, 207208, 207299, 207434, 207448, 207451, 207816, 207998, 208019, 208034, 208104, 208218, 208264, 208374, 208405, 208771, 209027, 209944, 209973, 210015, 210054, 210060, 210640, 210768, 211190, 211464, 211886, 211929, 212070, 212112, 212302, 212739, 212968, 213040, 213418, 213578, 213658, 213688, 213809, 214193, 214286, 214321, 214706, 214904, 214962, 215231, 215862, 216070, 216363, 216486, 216504, 216770, 216778, 217160, 217225, 217379, 217467, 217731, 218019, 218062, 218282, 218684, 218737, 219002, 219417, 219600, 219674, 219930, 220218, 220252, 220898, 220899, 220920, 221176, 221338, 221506, 221762, 221800, 221818, 221820, 222107, 222584, 222630, 223154, 223428, 223558, 223689, 223758, 224051, 224206, 224784, 224914, 225562, 225627, 225672, 225883, 226067, 226234, 226490, 226808, 226835, 226873, 226946, 227408, 227459, 227898, 227936, 227944, 228323, 228451, 228974, 229072, 229653, 229695, 230098, 230110, 230318, 230448, 230467, 230611, 230986, 231059, 231514, 231620, 231902, 232088, 232122, 232132, 232354, 232446, 232722, 232862, 233142, 233250, 233448, 234018, 234075, 234882, 234910, 235065, 235634, 235651, 235762, 236080, 236194, 237008, 237464, 237550, 237659, 237794, 238542, 238710, 238762, 238784, 238803, 238872, 238982, 240008, 240326, 240344, 241899, 242009, 242322, 242374, 242598, 242640, 242725, 242777, 242888, 243731, 243878, 244024, 244219, 244594, 245322, 245338, 245694, 245986, 246077, 246222, 246262, 246488, 246498, 246659, 246846, 246883, 246902, 247270, 247912, 247946, 247954, 248030, 248131, 248467, 249304, 249338, 250526, 250824, 250914, 251526, 251574, 251576, 251802, 251923, 252102, 252197, 252216, 252402, 252456, 252584, 253048, 253260, 253406, 253698, 254066, 254449, 254590, 254814, 254918, 255038, 255058, 255125, 255222, 255760, 255935, 256286, 256452, 256890, 257009, 257093, 257181, 257201, 257306, 257530, 258069, 258362, 258552, 258704, 258830, 258960, 259106, 259110, 259673, 260258, 260259, 260390, 260536, 260570, 260824, 260956, 261074, 261180, 261467, 261478, 262002 (mod 262144).
Arms `B` and `9B-1` meet at equal clock 26, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 1202/262144 of row parameter,
pairwise disjoint, disjoint from depth <= 17 classes and from mali's
largest paid row-2 class `n = 20 (mod 32)`; the 43 further
depth-18 minimal classes n = 884, 18164, 19956, 28436, 36596, 40244, 71668, 75956, 78740, 79604, 95636, 97652, 98420, 102196, 102644, 110388, 115316, 120052, 123508, 137012, 137716, 146292, 150132, 184308, 185652, 192756, 194036, 197428, 200596, 201460, 201588, 201844, 206900, 208788, 210548, 220276, 228468, 236788, 239476, 240948, 249908, 252820, 254452 (mod 262144) are largest subclasses
and were excluded. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow2Depth18
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 176 (mod 262144): B = 406162 (mod 603979776), clock 26, endpoint 9650 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨406162, 603979776⟩, 26, [], 26⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406162 603979776 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 286 (mod 262144): B = 659602 (mod 603979776), clock 26, endpoint 15671 + 14348907 z. -/
def route1 : Chain :=
  ⟨⟨659602, 603979776⟩, 26, [], 26⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659602 603979776 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 592 (mod 262144): B = 1364626 (mod 603979776), clock 26, endpoint 291782 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨1364626, 603979776⟩, 26, [], 26⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1364626 603979776 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 913 (mod 262144): B = 2104210 (mod 603979776), clock 26, endpoint 5555 + 1594323 z. -/
def route3 : Chain :=
  ⟨⟨2104210, 603979776⟩, 26, [], 26⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2104210 603979776 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1653 (mod 262144): B = 3809170 (mod 603979776), clock 26, endpoint 271487 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨3809170, 603979776⟩, 26, [], 26⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3809170 603979776 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1722 (mod 262144): B = 3968146 (mod 603979776), clock 26, endpoint 282818 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨3968146, 603979776⟩, 26, [], 26⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3968146 603979776 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2222 (mod 262144): B = 5120146 (mod 603979776), clock 26, endpoint 364925 + 43046721 z. -/
def route6 : Chain :=
  ⟨⟨5120146, 603979776⟩, 26, [], 26⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5120146 603979776 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2280 (mod 262144): B = 5253778 (mod 603979776), clock 26, endpoint 374447 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨5253778, 603979776⟩, 26, [], 26⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5253778 603979776 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2448 (mod 262144): B = 5640850 (mod 603979776), clock 26, endpoint 134012 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨5640850, 603979776⟩, 26, [], 26⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5640850 603979776 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2550 (mod 262144): B = 5875858 (mod 603979776), clock 26, endpoint 46532 + 4782969 z. -/
def route9 : Chain :=
  ⟨⟨5875858, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875858 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2751 (mod 262144): B = 6338962 (mod 603979776), clock 26, endpoint 150599 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨6338962, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6338962 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3102 (mod 262144): B = 7147666 (mod 603979776), clock 26, endpoint 509429 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨7147666, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7147666 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3135 (mod 262144): B = 7223698 (mod 603979776), clock 26, endpoint 57206 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨7223698, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7223698 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3229 (mod 262144): B = 7440274 (mod 603979776), clock 26, endpoint 176762 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨7440274, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7440274 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3283 (mod 262144): B = 7564690 (mod 603979776), clock 26, endpoint 59906 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨7564690, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7564690 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3286 (mod 262144): B = 7571602 (mod 603979776), clock 26, endpoint 43711022 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨7571602, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7571602 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3432 (mod 262144): B = 7907986 (mod 603979776), clock 26, endpoint 563618 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨7907986, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7907986 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3560 (mod 262144): B = 8202898 (mod 603979776), clock 26, endpoint 194879 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨8202898, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8202898 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3706 (mod 262144): B = 8539282 (mod 603979776), clock 26, endpoint 202871 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨8539282, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8539282 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3987 (mod 262144): B = 9186706 (mod 603979776), clock 26, endpoint 218252 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨9186706, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9186706 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4419 (mod 262144): B = 10182034 (mod 603979776), clock 26, endpoint 80633 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨10182034, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10182034 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4622 (mod 262144): B = 10649746 (mod 603979776), clock 26, endpoint 253010 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨10649746, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10649746 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4678 (mod 262144): B = 10778770 (mod 603979776), clock 26, endpoint 768224 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨10778770, 603979776⟩, 26, [], 26⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10778770 603979776 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4776 (mod 262144): B = 11004562 (mod 603979776), clock 26, endpoint 784316 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨11004562, 603979776⟩, 26, [], 26⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11004562 603979776 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5214 (mod 262144): B = 12013714 (mod 603979776), clock 26, endpoint 2568719 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨12013714, 603979776⟩, 26, [], 26⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12013714 603979776 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5270 (mod 262144): B = 12142738 (mod 603979776), clock 26, endpoint 288479 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨12142738, 603979776⟩, 26, [], 26⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12142738 603979776 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5490 (mod 262144): B = 12649618 (mod 603979776), clock 26, endpoint 300521 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨12649618, 603979776⟩, 26, [], 26⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12649618 603979776 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5627 (mod 262144): B = 12965266 (mod 603979776), clock 26, endpoint 102674 + 4782969 z. -/
def route27 : Chain :=
  ⟨⟨12965266, 603979776⟩, 26, [], 26⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12965266 603979776 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5721 (mod 262144): B = 13181842 (mod 603979776), clock 26, endpoint 313166 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨13181842, 603979776⟩, 26, [], 26⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13181842 603979776 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6307 (mod 262144): B = 14531986 (mod 603979776), clock 26, endpoint 345242 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨14531986, 603979776⟩, 26, [], 26⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14531986 603979776 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6651 (mod 262144): B = 15324562 (mod 603979776), clock 26, endpoint 121358 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨15324562, 603979776⟩, 26, [], 26⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15324562 603979776 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6736 (mod 262144): B = 15520402 (mod 603979776), clock 26, endpoint 368723 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨15520402, 603979776⟩, 26, [], 26⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15520402 603979776 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6846 (mod 262144): B = 15773842 (mod 603979776), clock 26, endpoint 374744 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨15773842, 603979776⟩, 26, [], 26⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15773842 603979776 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7473 (mod 262144): B = 17218450 (mod 603979776), clock 26, endpoint 45452 + 1594323 z. -/
def route33 : Chain :=
  ⟨⟨17218450, 603979776⟩, 26, [], 26⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17218450 603979776 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7496 (mod 262144): B = 17271442 (mod 603979776), clock 26, endpoint 136775 + 4782969 z. -/
def route34 : Chain :=
  ⟨⟨17271442, 603979776⟩, 26, [], 26⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17271442 603979776 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7594 (mod 262144): B = 17497234 (mod 603979776), clock 26, endpoint 1247060 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨17497234, 603979776⟩, 26, [], 26⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17497234 603979776 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7774 (mod 262144): B = 17911954 (mod 603979776), clock 26, endpoint 3829853 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨17911954, 603979776⟩, 26, [], 26⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17911954 603979776 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7864 (mod 262144): B = 18119314 (mod 603979776), clock 26, endpoint 143489 + 4782969 z. -/
def route37 : Chain :=
  ⟨⟨18119314, 603979776⟩, 26, [], 26⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18119314 603979776 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8067 (mod 262144): B = 18587026 (mod 603979776), clock 26, endpoint 441578 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨18587026, 603979776⟩, 26, [], 26⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18587026 603979776 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8450 (mod 262144): B = 19469458 (mod 603979776), clock 26, endpoint 154181 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨19469458, 603979776⟩, 26, [], 26⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19469458 603979776 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8526 (mod 262144): B = 19644562 (mod 603979776), clock 26, endpoint 1400105 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨19644562, 603979776⟩, 26, [], 26⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19644562 603979776 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 8606 (mod 262144): B = 19828882 (mod 603979776), clock 26, endpoint 4239722 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨19828882, 603979776⟩, 26, [], 26⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19828882 603979776 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 8838 (mod 262144): B = 20363410 (mod 603979776), clock 26, endpoint 4354013 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨20363410, 603979776⟩, 26, [], 26⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20363410 603979776 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 8874 (mod 262144): B = 20446354 (mod 603979776), clock 26, endpoint 485750 + 14348907 z. -/
def route43 : Chain :=
  ⟨⟨20446354, 603979776⟩, 26, [], 26⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20446354 603979776 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9624 (mod 262144): B = 22174354 (mod 603979776), clock 26, endpoint 4741220 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨22174354, 603979776⟩, 26, [], 26⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22174354 603979776 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9662 (mod 262144): B = 22261906 (mod 603979776), clock 26, endpoint 1586648 + 43046721 z. -/
def route45 : Chain :=
  ⟨⟨22261906, 603979776⟩, 26, [], 26⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22261906 603979776 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9936 (mod 262144): B = 22893202 (mod 603979776), clock 26, endpoint 543881 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨22893202, 603979776⟩, 26, [], 26⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22893202 603979776 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 9992 (mod 262144): B = 23022226 (mod 603979776), clock 26, endpoint 1640837 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨23022226, 603979776⟩, 26, [], 26⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23022226 603979776 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10120 (mod 262144): B = 23317138 (mod 603979776), clock 26, endpoint 553952 + 14348907 z. -/
def route48 : Chain :=
  ⟨⟨23317138, 603979776⟩, 26, [], 26⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23317138 603979776 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10559 (mod 262144): B = 24328594 (mod 603979776), clock 26, endpoint 577982 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨24328594, 603979776⟩, 26, [], 26⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24328594 603979776 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 10584 (mod 262144): B = 24386194 (mod 603979776), clock 26, endpoint 579350 + 14348907 z. -/
def route50 : Chain :=
  ⟨⟨24386194, 603979776⟩, 26, [], 26⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24386194 603979776 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 11182 (mod 262144): B = 25763986 (mod 603979776), clock 26, endpoint 612083 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨25763986, 603979776⟩, 26, [], 26⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25763986 603979776 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11272 (mod 262144): B = 25971346 (mod 603979776), clock 26, endpoint 205670 + 4782969 z. -/
def route52 : Chain :=
  ⟨⟨25971346, 603979776⟩, 26, [], 26⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25971346 603979776 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 12355 (mod 262144): B = 28466578 (mod 603979776), clock 26, endpoint 676289 + 14348907 z. -/
def route53 : Chain :=
  ⟨⟨28466578, 603979776⟩, 26, [], 26⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28466578 603979776 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 12517 (mod 262144): B = 28839826 (mod 603979776), clock 26, endpoint 228386 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨28839826, 603979776⟩, 26, [], 26⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28839826 603979776 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 12563 (mod 262144): B = 28945810 (mod 603979776), clock 26, endpoint 687674 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨28945810, 603979776⟩, 26, [], 26⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28945810 603979776 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 12850 (mod 262144): B = 29607058 (mod 603979776), clock 26, endpoint 2110151 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨29607058, 603979776⟩, 26, [], 26⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29607058 603979776 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 13126 (mod 262144): B = 30242962 (mod 603979776), clock 26, endpoint 58197710 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨30242962, 603979776⟩, 26, [], 26⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30242962 603979776 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 13178 (mod 262144): B = 30362770 (mod 603979776), clock 26, endpoint 240446 + 4782969 z. -/
def route58 : Chain :=
  ⟨⟨30362770, 603979776⟩, 26, [], 26⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30362770 603979776 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 13493 (mod 262144): B = 31088530 (mod 603979776), clock 26, endpoint 2215736 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨31088530, 603979776⟩, 26, [], 26⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31088530 603979776 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 13695 (mod 262144): B = 31553938 (mod 603979776), clock 26, endpoint 749636 + 14348907 z. -/
def route60 : Chain :=
  ⟨⟨31553938, 603979776⟩, 26, [], 26⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31553938 603979776 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 13822 (mod 262144): B = 31846546 (mod 603979776), clock 26, endpoint 6809285 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨31846546, 603979776⟩, 26, [], 26⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31846546 603979776 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 14432 (mod 262144): B = 33251986 (mod 603979776), clock 26, endpoint 789977 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨33251986, 603979776⟩, 26, [], 26⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33251986 603979776 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 14542 (mod 262144): B = 33505426 (mod 603979776), clock 26, endpoint 795998 + 14348907 z. -/
def route63 : Chain :=
  ⟨⟨33505426, 603979776⟩, 26, [], 26⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33505426 603979776 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 14622 (mod 262144): B = 33689746 (mod 603979776), clock 26, endpoint 2401130 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨33689746, 603979776⟩, 26, [], 26⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33689746 603979776 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 14642 (mod 262144): B = 33735826 (mod 603979776), clock 26, endpoint 267158 + 4782969 z. -/
def route65 : Chain :=
  ⟨⟨33735826, 603979776⟩, 26, [], 26⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33735826 603979776 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 15306 (mod 262144): B = 35265682 (mod 603979776), clock 26, endpoint 2513450 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨35265682, 603979776⟩, 26, [], 26⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35265682 603979776 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 15398 (mod 262144): B = 35477650 (mod 603979776), clock 26, endpoint 7585670 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨35477650, 603979776⟩, 26, [], 26⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35477650 603979776 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 15434 (mod 262144): B = 35560594 (mod 603979776), clock 26, endpoint 844823 + 14348907 z. -/
def route68 : Chain :=
  ⟨⟨35560594, 603979776⟩, 26, [], 26⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35560594 603979776 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 15963 (mod 262144): B = 36779410 (mod 603979776), clock 26, endpoint 291260 + 4782969 z. -/
def route69 : Chain :=
  ⟨⟨36779410, 603979776⟩, 26, [], 26⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36779410 603979776 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 16403 (mod 262144): B = 37793170 (mod 603979776), clock 26, endpoint 299288 + 4782969 z. -/
def route70 : Chain :=
  ⟨⟨37793170, 603979776⟩, 26, [], 26⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37793170 603979776 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 16586 (mod 262144): B = 38214802 (mod 603979776), clock 26, endpoint 302627 + 4782969 z. -/
def route71 : Chain :=
  ⟨⟨38214802, 603979776⟩, 26, [], 26⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38214802 603979776 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 16642 (mod 262144): B = 38343826 (mod 603979776), clock 26, endpoint 910946 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨38343826, 603979776⟩, 26, [], 26⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38343826 603979776 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 17584 (mod 262144): B = 40514194 (mod 603979776), clock 26, endpoint 962507 + 14348907 z. -/
def route73 : Chain :=
  ⟨⟨40514194, 603979776⟩, 26, [], 26⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40514194 603979776 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 18002 (mod 262144): B = 41477266 (mod 603979776), clock 26, endpoint 2956160 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨41477266, 603979776⟩, 26, [], 26⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41477266 603979776 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 18390 (mod 262144): B = 42371218 (mod 603979776), clock 26, endpoint 1006625 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨42371218, 603979776⟩, 26, [], 26⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42371218 603979776 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 18417 (mod 262144): B = 42433426 (mod 603979776), clock 26, endpoint 336035 + 4782969 z. -/
def route76 : Chain :=
  ⟨⟨42433426, 603979776⟩, 26, [], 26⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42433426 603979776 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 18576 (mod 262144): B = 42799762 (mod 603979776), clock 26, endpoint 3050417 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨42799762, 603979776⟩, 26, [], 26⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42799762 603979776 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 19441 (mod 262144): B = 44792722 (mod 603979776), clock 26, endpoint 354719 + 4782969 z. -/
def route78 : Chain :=
  ⟨⟨44792722, 603979776⟩, 26, [], 26⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44792722 603979776 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 19464 (mod 262144): B = 44845714 (mod 603979776), clock 26, endpoint 1065413 + 14348907 z. -/
def route79 : Chain :=
  ⟨⟨44845714, 603979776⟩, 26, [], 26⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44845714 603979776 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 19518 (mod 262144): B = 44970130 (mod 603979776), clock 26, endpoint 356123 + 4782969 z. -/
def route80 : Chain :=
  ⟨⟨44970130, 603979776⟩, 26, [], 26⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44970130 603979776 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 19746 (mod 262144): B = 45495442 (mod 603979776), clock 26, endpoint 1080848 + 14348907 z. -/
def route81 : Chain :=
  ⟨⟨45495442, 603979776⟩, 26, [], 26⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45495442 603979776 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 19811 (mod 262144): B = 45645202 (mod 603979776), clock 26, endpoint 361469 + 4782969 z. -/
def route82 : Chain :=
  ⟨⟨45645202, 603979776⟩, 26, [], 26⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45645202 603979776 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 19966 (mod 262144): B = 46002322 (mod 603979776), clock 26, endpoint 1092890 + 14348907 z. -/
def route83 : Chain :=
  ⟨⟨46002322, 603979776⟩, 26, [], 26⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46002322 603979776 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 20272 (mod 262144): B = 46707346 (mod 603979776), clock 26, endpoint 9986753 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨46707346, 603979776⟩, 26, [], 26⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46707346 603979776 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 20654 (mod 262144): B = 47587474 (mod 603979776), clock 26, endpoint 376850 + 4782969 z. -/
def route85 : Chain :=
  ⟨⟨47587474, 603979776⟩, 26, [], 26⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47587474 603979776 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 21958 (mod 262144): B = 50591890 (mod 603979776), clock 26, endpoint 10817327 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨50591890, 603979776⟩, 26, [], 26⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50591890 603979776 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 22030 (mod 262144): B = 50757778 (mod 603979776), clock 26, endpoint 1205867 + 14348907 z. -/
def route87 : Chain :=
  ⟨⟨50757778, 603979776⟩, 26, [], 26⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50757778 603979776 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 22165 (mod 262144): B = 51068818 (mod 603979776), clock 26, endpoint 1213256 + 14348907 z. -/
def route88 : Chain :=
  ⟨⟨51068818, 603979776⟩, 26, [], 26⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51068818 603979776 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 22469 (mod 262144): B = 51769234 (mod 603979776), clock 26, endpoint 3689687 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨51769234, 603979776⟩, 26, [], 26⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51769234 603979776 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 22560 (mod 262144): B = 51978898 (mod 603979776), clock 26, endpoint 411626 + 4782969 z. -/
def route90 : Chain :=
  ⟨⟨51978898, 603979776⟩, 26, [], 26⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51978898 603979776 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 22630 (mod 262144): B = 52140178 (mod 603979776), clock 26, endpoint 11148374 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨52140178, 603979776⟩, 26, [], 26⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52140178 603979776 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 23075 (mod 262144): B = 53165458 (mod 603979776), clock 26, endpoint 3789200 + 43046721 z. -/
def route92 : Chain :=
  ⟨⟨53165458, 603979776⟩, 26, [], 26⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53165458 603979776 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 23301 (mod 262144): B = 53686162 (mod 603979776), clock 26, endpoint 1275437 + 14348907 z. -/
def route93 : Chain :=
  ⟨⟨53686162, 603979776⟩, 26, [], 26⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53686162 603979776 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 23439 (mod 262144): B = 54004114 (mod 603979776), clock 26, endpoint 427664 + 4782969 z. -/
def route94 : Chain :=
  ⟨⟨54004114, 603979776⟩, 26, [], 26⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54004114 603979776 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 23478 (mod 262144): B = 54093970 (mod 603979776), clock 26, endpoint 3855377 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨54093970, 603979776⟩, 26, [], 26⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54093970 603979776 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 23586 (mod 262144): B = 54342802 (mod 603979776), clock 26, endpoint 430346 + 4782969 z. -/
def route96 : Chain :=
  ⟨⟨54342802, 603979776⟩, 26, [], 26⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54342802 603979776 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 23704 (mod 262144): B = 54614674 (mod 603979776), clock 26, endpoint 1297496 + 14348907 z. -/
def route97 : Chain :=
  ⟨⟨54614674, 603979776⟩, 26, [], 26⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54614674 603979776 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 23714 (mod 262144): B = 54637714 (mod 603979776), clock 26, endpoint 1298045 + 14348907 z. -/
def route98 : Chain :=
  ⟨⟨54637714, 603979776⟩, 26, [], 26⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54637714 603979776 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 24144 (mod 262144): B = 55628434 (mod 603979776), clock 26, endpoint 1321580 + 14348907 z. -/
def route99 : Chain :=
  ⟨⟨55628434, 603979776⟩, 26, [], 26⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55628434 603979776 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 24355 (mod 262144): B = 56114578 (mod 603979776), clock 26, endpoint 444377 + 4782969 z. -/
def route100 : Chain :=
  ⟨⟨56114578, 603979776⟩, 26, [], 26⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56114578 603979776 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 24358 (mod 262144): B = 56121490 (mod 603979776), clock 26, endpoint 3999881 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨56121490, 603979776⟩, 26, [], 26⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56121490 603979776 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 24392 (mod 262144): B = 56199826 (mod 603979776), clock 26, endpoint 445052 + 4782969 z. -/
def route102 : Chain :=
  ⟨⟨56199826, 603979776⟩, 26, [], 26⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56199826 603979776 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 24456 (mod 262144): B = 56347282 (mod 603979776), clock 26, endpoint 4015973 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨56347282, 603979776⟩, 26, [], 26⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56347282 603979776 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 24778 (mod 262144): B = 57089170 (mod 603979776), clock 26, endpoint 1356284 + 14348907 z. -/
def route104 : Chain :=
  ⟨⟨57089170, 603979776⟩, 26, [], 26⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57089170 603979776 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 24950 (mod 262144): B = 57485458 (mod 603979776), clock 26, endpoint 1365698 + 14348907 z. -/
def route105 : Chain :=
  ⟨⟨57485458, 603979776⟩, 26, [], 26⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57485458 603979776 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 25284 (mod 262144): B = 58254994 (mod 603979776), clock 26, endpoint 153776 + 1594323 z. -/
def route106 : Chain :=
  ⟨⟨58254994, 603979776⟩, 26, [], 26⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58254994 603979776 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 25307 (mod 262144): B = 58307986 (mod 603979776), clock 26, endpoint 461747 + 4782969 z. -/
def route107 : Chain :=
  ⟨⟨58307986, 603979776⟩, 26, [], 26⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58307986 603979776 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 25360 (mod 262144): B = 58430098 (mod 603979776), clock 26, endpoint 4164419 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨58430098, 603979776⟩, 26, [], 26⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58430098 603979776 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 25566 (mod 262144): B = 58904722 (mod 603979776), clock 26, endpoint 12594737 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨58904722, 603979776⟩, 26, [], 26⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58904722 603979776 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 25586 (mod 262144): B = 58950802 (mod 603979776), clock 26, endpoint 12604592 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨58950802, 603979776⟩, 26, [], 26⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58950802 603979776 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 25603 (mod 262144): B = 58989970 (mod 603979776), clock 26, endpoint 4204325 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨58989970, 603979776⟩, 26, [], 26⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58989970 603979776 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 25893 (mod 262144): B = 59658130 (mod 603979776), clock 26, endpoint 472439 + 4782969 z. -/
def route112 : Chain :=
  ⟨⟨59658130, 603979776⟩, 26, [], 26⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59658130 603979776 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 26208 (mod 262144): B = 60383890 (mod 603979776), clock 26, endpoint 1434557 + 14348907 z. -/
def route113 : Chain :=
  ⟨⟨60383890, 603979776⟩, 26, [], 26⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60383890 603979776 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 26416 (mod 262144): B = 60863122 (mod 603979776), clock 26, endpoint 1445942 + 14348907 z. -/
def route114 : Chain :=
  ⟨⟨60863122, 603979776⟩, 26, [], 26⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60863122 603979776 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 26591 (mod 262144): B = 61266322 (mod 603979776), clock 26, endpoint 485174 + 4782969 z. -/
def route115 : Chain :=
  ⟨⟨61266322, 603979776⟩, 26, [], 26⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61266322 603979776 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 27747 (mod 262144): B = 63929746 (mod 603979776), clock 26, endpoint 1518797 + 14348907 z. -/
def route116 : Chain :=
  ⟨⟨63929746, 603979776⟩, 26, [], 26⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63929746 603979776 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 28102 (mod 262144): B = 64747666 (mod 603979776), clock 26, endpoint 1538228 + 14348907 z. -/
def route117 : Chain :=
  ⟨⟨64747666, 603979776⟩, 26, [], 26⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64747666 603979776 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 28351 (mod 262144): B = 65321362 (mod 603979776), clock 26, endpoint 4655576 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨65321362, 603979776⟩, 26, [], 26⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65321362 603979776 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 28497 (mod 262144): B = 65657746 (mod 603979776), clock 26, endpoint 519950 + 4782969 z. -/
def route119 : Chain :=
  ⟨⟨65657746, 603979776⟩, 26, [], 26⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65657746 603979776 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 28505 (mod 262144): B = 65676178 (mod 603979776), clock 26, endpoint 1560287 + 14348907 z. -/
def route120 : Chain :=
  ⟨⟨65676178, 603979776⟩, 26, [], 26⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65676178 603979776 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 28518 (mod 262144): B = 65706130 (mod 603979776), clock 26, endpoint 14048984 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨65706130, 603979776⟩, 26, [], 26⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65706130 603979776 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 28520 (mod 262144): B = 65710738 (mod 603979776), clock 26, endpoint 4683323 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨65710738, 603979776⟩, 26, [], 26⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65710738 603979776 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 28590 (mod 262144): B = 65872018 (mod 603979776), clock 26, endpoint 1564940 + 14348907 z. -/
def route123 : Chain :=
  ⟨⟨65872018, 603979776⟩, 26, [], 26⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65872018 603979776 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 29340 (mod 262144): B = 67600018 (mod 603979776), clock 26, endpoint 535331 + 4782969 z. -/
def route124 : Chain :=
  ⟨⟨67600018, 603979776⟩, 26, [], 26⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67600018 603979776 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 29506 (mod 262144): B = 67982482 (mod 603979776), clock 26, endpoint 1615079 + 14348907 z. -/
def route125 : Chain :=
  ⟨⟨67982482, 603979776⟩, 26, [], 26⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67982482 603979776 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 29631 (mod 262144): B = 68270482 (mod 603979776), clock 26, endpoint 540641 + 4782969 z. -/
def route126 : Chain :=
  ⟨⟨68270482, 603979776⟩, 26, [], 26⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68270482 603979776 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 29770 (mod 262144): B = 68590738 (mod 603979776), clock 26, endpoint 4888586 + 43046721 z. -/
def route127 : Chain :=
  ⟨⟨68590738, 603979776⟩, 26, [], 26⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68590738 603979776 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 29853 (mod 262144): B = 68781970 (mod 603979776), clock 26, endpoint 544691 + 4782969 z. -/
def route128 : Chain :=
  ⟨⟨68781970, 603979776⟩, 26, [], 26⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68781970 603979776 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 30038 (mod 262144): B = 69208210 (mod 603979776), clock 26, endpoint 4932596 + 43046721 z. -/
def route129 : Chain :=
  ⟨⟨69208210, 603979776⟩, 26, [], 26⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69208210 603979776 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 30264 (mod 262144): B = 69728914 (mod 603979776), clock 26, endpoint 1656569 + 14348907 z. -/
def route130 : Chain :=
  ⟨⟨69728914, 603979776⟩, 26, [], 26⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69728914 603979776 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 30670 (mod 262144): B = 70664338 (mod 603979776), clock 26, endpoint 5036375 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨70664338, 603979776⟩, 26, [], 26⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70664338 603979776 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 30674 (mod 262144): B = 70673554 (mod 603979776), clock 26, endpoint 5037032 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨70673554, 603979776⟩, 26, [], 26⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70673554 603979776 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 30936 (mod 262144): B = 71277202 (mod 603979776), clock 26, endpoint 1693352 + 14348907 z. -/
def route133 : Chain :=
  ⟨⟨71277202, 603979776⟩, 26, [], 26⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71277202 603979776 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 31192 (mod 262144): B = 71867026 (mod 603979776), clock 26, endpoint 1707365 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨71867026, 603979776⟩, 26, [], 26⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71867026 603979776 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 31282 (mod 262144): B = 72074386 (mod 603979776), clock 26, endpoint 570764 + 4782969 z. -/
def route135 : Chain :=
  ⟨⟨72074386, 603979776⟩, 26, [], 26⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72074386 603979776 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 31570 (mod 262144): B = 72737938 (mod 603979776), clock 26, endpoint 5184164 + 43046721 z. -/
def route136 : Chain :=
  ⟨⟨72737938, 603979776⟩, 26, [], 26⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72737938 603979776 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 31730 (mod 262144): B = 73106578 (mod 603979776), clock 26, endpoint 1736813 + 14348907 z. -/
def route137 : Chain :=
  ⟨⟨73106578, 603979776⟩, 26, [], 26⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73106578 603979776 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 31905 (mod 262144): B = 73509778 (mod 603979776), clock 26, endpoint 582131 + 4782969 z. -/
def route138 : Chain :=
  ⟨⟨73509778, 603979776⟩, 26, [], 26⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73509778 603979776 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 32024 (mod 262144): B = 73783954 (mod 603979776), clock 26, endpoint 15776147 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨73783954, 603979776⟩, 26, [], 26⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73783954 603979776 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 32345 (mod 262144): B = 74523538 (mod 603979776), clock 26, endpoint 590159 + 4782969 z. -/
def route140 : Chain :=
  ⟨⟨74523538, 603979776⟩, 26, [], 26⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74523538 603979776 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 32438 (mod 262144): B = 74737810 (mod 603979776), clock 26, endpoint 1775567 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨74737810, 603979776⟩, 26, [], 26⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74737810 603979776 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 32547 (mod 262144): B = 74988946 (mod 603979776), clock 26, endpoint 1781534 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨74988946, 603979776⟩, 26, [], 26⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74988946 603979776 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 32584 (mod 262144): B = 75074194 (mod 603979776), clock 26, endpoint 1783559 + 14348907 z. -/
def route143 : Chain :=
  ⟨⟨75074194, 603979776⟩, 26, [], 26⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75074194 603979776 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 33059 (mod 262144): B = 76168594 (mod 603979776), clock 26, endpoint 1809560 + 14348907 z. -/
def route144 : Chain :=
  ⟨⟨76168594, 603979776⟩, 26, [], 26⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76168594 603979776 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 33220 (mod 262144): B = 76539538 (mod 603979776), clock 26, endpoint 1818371 + 14348907 z. -/
def route145 : Chain :=
  ⟨⟨76539538, 603979776⟩, 26, [], 26⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76539538 603979776 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 33416 (mod 262144): B = 76991122 (mod 603979776), clock 26, endpoint 1829099 + 14348907 z. -/
def route146 : Chain :=
  ⟨⟨76991122, 603979776⟩, 26, [], 26⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76991122 603979776 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 33813 (mod 262144): B = 77905810 (mod 603979776), clock 26, endpoint 5552489 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨77905810, 603979776⟩, 26, [], 26⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77905810 603979776 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 34192 (mod 262144): B = 78779026 (mod 603979776), clock 26, endpoint 5614724 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨78779026, 603979776⟩, 26, [], 26⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78779026 603979776 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 34222 (mod 262144): B = 78848146 (mod 603979776), clock 26, endpoint 1873217 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨78848146, 603979776⟩, 26, [], 26⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78848146 603979776 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 34302 (mod 262144): B = 79032466 (mod 603979776), clock 26, endpoint 5632787 + 43046721 z. -/
def route150 : Chain :=
  ⟨⟨79032466, 603979776⟩, 26, [], 26⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79032466 603979776 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 34510 (mod 262144): B = 79511698 (mod 603979776), clock 26, endpoint 51002480 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨79511698, 603979776⟩, 26, [], 26⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79511698 603979776 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 34518 (mod 262144): B = 79530130 (mod 603979776), clock 26, endpoint 5668256 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨79530130, 603979776⟩, 26, [], 26⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79530130 603979776 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 34662 (mod 262144): B = 79861906 (mod 603979776), clock 26, endpoint 1897301 + 14348907 z. -/
def route153 : Chain :=
  ⟨⟨79861906, 603979776⟩, 26, [], 26⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79861906 603979776 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 34690 (mod 262144): B = 79926418 (mod 603979776), clock 26, endpoint 632945 + 4782969 z. -/
def route154 : Chain :=
  ⟨⟨79926418, 603979776⟩, 26, [], 26⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79926418 603979776 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 34783 (mod 262144): B = 80140690 (mod 603979776), clock 26, endpoint 1903925 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨80140690, 603979776⟩, 26, [], 26⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80140690 603979776 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 34930 (mod 262144): B = 80479378 (mod 603979776), clock 26, endpoint 1911971 + 14348907 z. -/
def route156 : Chain :=
  ⟨⟨80479378, 603979776⟩, 26, [], 26⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80479378 603979776 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 35281 (mod 262144): B = 81288082 (mod 603979776), clock 26, endpoint 1931183 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨81288082, 603979776⟩, 26, [], 26⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81288082 603979776 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 35352 (mod 262144): B = 81451666 (mod 603979776), clock 26, endpoint 5805209 + 43046721 z. -/
def route158 : Chain :=
  ⟨⟨81451666, 603979776⟩, 26, [], 26⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81451666 603979776 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 35578 (mod 262144): B = 81972370 (mod 603979776), clock 26, endpoint 1947440 + 14348907 z. -/
def route159 : Chain :=
  ⟨⟨81972370, 603979776⟩, 26, [], 26⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81972370 603979776 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 35680 (mod 262144): B = 82207378 (mod 603979776), clock 26, endpoint 651008 + 4782969 z. -/
def route160 : Chain :=
  ⟨⟨82207378, 603979776⟩, 26, [], 26⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82207378 603979776 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 35878 (mod 262144): B = 82663570 (mod 603979776), clock 26, endpoint 5891582 + 43046721 z. -/
def route161 : Chain :=
  ⟨⟨82663570, 603979776⟩, 26, [], 26⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82663570 603979776 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 35935 (mod 262144): B = 82794898 (mod 603979776), clock 26, endpoint 655661 + 4782969 z. -/
def route162 : Chain :=
  ⟨⟨82794898, 603979776⟩, 26, [], 26⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82794898 603979776 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 36232 (mod 262144): B = 83479186 (mod 603979776), clock 26, endpoint 5949713 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨83479186, 603979776⟩, 26, [], 26⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83479186 603979776 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 36250 (mod 262144): B = 83520658 (mod 603979776), clock 26, endpoint 1984223 + 14348907 z. -/
def route164 : Chain :=
  ⟨⟨83520658, 603979776⟩, 26, [], 26⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83520658 603979776 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 36434 (mod 262144): B = 83944594 (mod 603979776), clock 26, endpoint 17948648 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨83944594, 603979776⟩, 26, [], 26⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83944594 603979776 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 36789 (mod 262144): B = 84762514 (mod 603979776), clock 26, endpoint 6041177 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨84762514, 603979776⟩, 26, [], 26⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84762514 603979776 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 37496 (mod 262144): B = 86391442 (mod 603979776), clock 26, endpoint 2052425 + 14348907 z. -/
def route167 : Chain :=
  ⟨⟨86391442, 603979776⟩, 26, [], 26⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86391442 603979776 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 37622 (mod 262144): B = 86681746 (mod 603979776), clock 26, endpoint 686441 + 4782969 z. -/
def route168 : Chain :=
  ⟨⟨86681746, 603979776⟩, 26, [], 26⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86681746 603979776 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 38480 (mod 262144): B = 88658578 (mod 603979776), clock 26, endpoint 6318857 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨88658578, 603979776⟩, 26, [], 26⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88658578 603979776 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 38730 (mod 262144): B = 89234578 (mod 603979776), clock 26, endpoint 2119970 + 14348907 z. -/
def route170 : Chain :=
  ⟨⟨89234578, 603979776⟩, 26, [], 26⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89234578 603979776 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 38742 (mod 262144): B = 89262226 (mod 603979776), clock 26, endpoint 2120627 + 14348907 z. -/
def route171 : Chain :=
  ⟨⟨89262226, 603979776⟩, 26, [], 26⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89262226 603979776 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 39258 (mod 262144): B = 90451090 (mod 603979776), clock 26, endpoint 6446612 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨90451090, 603979776⟩, 26, [], 26⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90451090 603979776 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 39650 (mod 262144): B = 91354258 (mod 603979776), clock 26, endpoint 241148 + 1594323 z. -/
def route173 : Chain :=
  ⟨⟨91354258, 603979776⟩, 26, [], 26⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91354258 603979776 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 39832 (mod 262144): B = 91773586 (mod 603979776), clock 26, endpoint 6540869 + 43046721 z. -/
def route174 : Chain :=
  ⟨⟨91773586, 603979776⟩, 26, [], 26⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91773586 603979776 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 39952 (mod 262144): B = 92050066 (mod 603979776), clock 26, endpoint 19681724 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨92050066, 603979776⟩, 26, [], 26⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92050066 603979776 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 39976 (mod 262144): B = 92105362 (mod 603979776), clock 26, endpoint 2188172 + 14348907 z. -/
def route176 : Chain :=
  ⟨⟨92105362, 603979776⟩, 26, [], 26⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92105362 603979776 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 40097 (mod 262144): B = 92384146 (mod 603979776), clock 26, endpoint 2194796 + 14348907 z. -/
def route177 : Chain :=
  ⟨⟨92384146, 603979776⟩, 26, [], 26⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92384146 603979776 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 40626 (mod 262144): B = 93602962 (mod 603979776), clock 26, endpoint 741251 + 4782969 z. -/
def route178 : Chain :=
  ⟨⟨93602962, 603979776⟩, 26, [], 26⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93602962 603979776 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 40709 (mod 262144): B = 93794194 (mod 603979776), clock 26, endpoint 2228294 + 14348907 z. -/
def route179 : Chain :=
  ⟨⟨93794194, 603979776⟩, 26, [], 26⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93794194 603979776 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 40847 (mod 262144): B = 94112146 (mod 603979776), clock 26, endpoint 745283 + 4782969 z. -/
def route180 : Chain :=
  ⟨⟨94112146, 603979776⟩, 26, [], 26⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94112146 603979776 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 41546 (mod 262144): B = 95722642 (mod 603979776), clock 26, endpoint 6822326 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨95722642, 603979776⟩, 26, [], 26⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95722642 603979776 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 41617 (mod 262144): B = 95886226 (mod 603979776), clock 26, endpoint 759332 + 4782969 z. -/
def route182 : Chain :=
  ⟨⟨95886226, 603979776⟩, 26, [], 26⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95886226 603979776 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 41727 (mod 262144): B = 96139666 (mod 603979776), clock 26, endpoint 761339 + 4782969 z. -/
def route183 : Chain :=
  ⟨⟨96139666, 603979776⟩, 26, [], 26⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96139666 603979776 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 41838 (mod 262144): B = 96395410 (mod 603979776), clock 26, endpoint 6870278 + 43046721 z. -/
def route184 : Chain :=
  ⟨⟨96395410, 603979776⟩, 26, [], 26⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96395410 603979776 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 41910 (mod 262144): B = 96561298 (mod 603979776), clock 26, endpoint 764678 + 4782969 z. -/
def route185 : Chain :=
  ⟨⟨96561298, 603979776⟩, 26, [], 26⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96561298 603979776 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 42203 (mod 262144): B = 97236370 (mod 603979776), clock 26, endpoint 770024 + 4782969 z. -/
def route186 : Chain :=
  ⟨⟨97236370, 603979776⟩, 26, [], 26⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97236370 603979776 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 42438 (mod 262144): B = 97777810 (mod 603979776), clock 26, endpoint 6968801 + 43046721 z. -/
def route187 : Chain :=
  ⟨⟨97777810, 603979776⟩, 26, [], 26⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97777810 603979776 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 42810 (mod 262144): B = 98634898 (mod 603979776), clock 26, endpoint 2343296 + 14348907 z. -/
def route188 : Chain :=
  ⟨⟨98634898, 603979776⟩, 26, [], 26⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98634898 603979776 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 42882 (mod 262144): B = 98800786 (mod 603979776), clock 26, endpoint 2347238 + 14348907 z. -/
def route189 : Chain :=
  ⟨⟨98800786, 603979776⟩, 26, [], 26⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98800786 603979776 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 42936 (mod 262144): B = 98925202 (mod 603979776), clock 26, endpoint 783398 + 4782969 z. -/
def route190 : Chain :=
  ⟨⟨98925202, 603979776⟩, 26, [], 26⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98925202 603979776 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 43158 (mod 262144): B = 99436690 (mod 603979776), clock 26, endpoint 7087034 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨99436690, 603979776⟩, 26, [], 26⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99436690 603979776 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 43193 (mod 262144): B = 99517330 (mod 603979776), clock 26, endpoint 788087 + 4782969 z. -/
def route192 : Chain :=
  ⟨⟨99517330, 603979776⟩, 26, [], 26⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99517330 603979776 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 43266 (mod 262144): B = 99685522 (mod 603979776), clock 26, endpoint 789419 + 4782969 z. -/
def route193 : Chain :=
  ⟨⟨99685522, 603979776⟩, 26, [], 26⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99685522 603979776 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 43349 (mod 262144): B = 99876754 (mod 603979776), clock 26, endpoint 7118396 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨99876754, 603979776⟩, 26, [], 26⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99876754 603979776 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 43414 (mod 262144): B = 100026514 (mod 603979776), clock 26, endpoint 7129073 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨100026514, 603979776⟩, 26, [], 26⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100026514 603979776 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 43779 (mod 262144): B = 100867474 (mod 603979776), clock 26, endpoint 798779 + 4782969 z. -/
def route196 : Chain :=
  ⟨⟨100867474, 603979776⟩, 26, [], 26⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100867474 603979776 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 43824 (mod 262144): B = 100971154 (mod 603979776), clock 26, endpoint 2398799 + 14348907 z. -/
def route197 : Chain :=
  ⟨⟨100971154, 603979776⟩, 26, [], 26⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100971154 603979776 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 44035 (mod 262144): B = 101457298 (mod 603979776), clock 26, endpoint 803450 + 4782969 z. -/
def route198 : Chain :=
  ⟨⟨101457298, 603979776⟩, 26, [], 26⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101457298 603979776 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 44038 (mod 262144): B = 101464210 (mod 603979776), clock 26, endpoint 7231538 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨101464210, 603979776⟩, 26, [], 26⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101464210 603979776 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 44056 (mod 262144): B = 101505682 (mod 603979776), clock 26, endpoint 2411498 + 14348907 z. -/
def route200 : Chain :=
  ⟨⟨101505682, 603979776⟩, 26, [], 26⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101505682 603979776 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 44606 (mod 262144): B = 102772882 (mod 603979776), clock 26, endpoint 21974429 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨102772882, 603979776⟩, 26, [], 26⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102772882 603979776 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 45027 (mod 262144): B = 103742866 (mod 603979776), clock 26, endpoint 7393943 + 43046721 z. -/
def route202 : Chain :=
  ⟨⟨103742866, 603979776⟩, 26, [], 26⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103742866 603979776 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 45155 (mod 262144): B = 104037778 (mod 603979776), clock 26, endpoint 2471654 + 14348907 z. -/
def route203 : Chain :=
  ⟨⟨104037778, 603979776⟩, 26, [], 26⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104037778 603979776 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 45266 (mod 262144): B = 104293522 (mod 603979776), clock 26, endpoint 22299563 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨104293522, 603979776⟩, 26, [], 26⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104293522 603979776 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 45558 (mod 262144): B = 104966290 (mod 603979776), clock 26, endpoint 2493713 + 14348907 z. -/
def route205 : Chain :=
  ⟨⟨104966290, 603979776⟩, 26, [], 26⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104966290 603979776 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 46088 (mod 262144): B = 106187410 (mod 603979776), clock 26, endpoint 840908 + 4782969 z. -/
def route206 : Chain :=
  ⟨⟨106187410, 603979776⟩, 26, [], 26⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106187410 603979776 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 46096 (mod 262144): B = 106205842 (mod 603979776), clock 26, endpoint 2523161 + 14348907 z. -/
def route207 : Chain :=
  ⟨⟨106205842, 603979776⟩, 26, [], 26⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106205842 603979776 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 46499 (mod 262144): B = 107134354 (mod 603979776), clock 26, endpoint 2545220 + 14348907 z. -/
def route208 : Chain :=
  ⟨⟨107134354, 603979776⟩, 26, [], 26⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107134354 603979776 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 46591 (mod 262144): B = 107346322 (mod 603979776), clock 26, endpoint 7650767 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨107346322, 603979776⟩, 26, [], 26⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107346322 603979776 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 46819 (mod 262144): B = 107871634 (mod 603979776), clock 26, endpoint 854246 + 4782969 z. -/
def route210 : Chain :=
  ⟨⟨107871634, 603979776⟩, 26, [], 26⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107871634 603979776 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 46833 (mod 262144): B = 107903890 (mod 603979776), clock 26, endpoint 284834 + 1594323 z. -/
def route211 : Chain :=
  ⟨⟨107903890, 603979776⟩, 26, [], 26⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107903890 603979776 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 46878 (mod 262144): B = 108007570 (mod 603979776), clock 26, endpoint 2565965 + 14348907 z. -/
def route212 : Chain :=
  ⟨⟨108007570, 603979776⟩, 26, [], 26⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108007570 603979776 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 46952 (mod 262144): B = 108178066 (mod 603979776), clock 26, endpoint 23130137 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨108178066, 603979776⟩, 26, [], 26⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108178066 603979776 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 47134 (mod 262144): B = 108597394 (mod 603979776), clock 26, endpoint 2579978 + 14348907 z. -/
def route214 : Chain :=
  ⟨⟨108597394, 603979776⟩, 26, [], 26⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108597394 603979776 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 47427 (mod 262144): B = 109272466 (mod 603979776), clock 26, endpoint 2596016 + 14348907 z. -/
def route215 : Chain :=
  ⟨⟨109272466, 603979776⟩, 26, [], 26⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109272466 603979776 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 47601 (mod 262144): B = 109673362 (mod 603979776), clock 26, endpoint 289505 + 1594323 z. -/
def route216 : Chain :=
  ⟨⟨109673362, 603979776⟩, 26, [], 26⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109673362 603979776 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 47782 (mod 262144): B = 110090386 (mod 603979776), clock 26, endpoint 2615447 + 14348907 z. -/
def route217 : Chain :=
  ⟨⟨110090386, 603979776⟩, 26, [], 26⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110090386 603979776 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 47966 (mod 262144): B = 110514322 (mod 603979776), clock 26, endpoint 23629664 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨110514322, 603979776⟩, 26, [], 26⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110514322 603979776 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 48198 (mod 262144): B = 111048850 (mod 603979776), clock 26, endpoint 23743955 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨111048850, 603979776⟩, 26, [], 26⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111048850 603979776 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 48250 (mod 262144): B = 111168658 (mod 603979776), clock 26, endpoint 880355 + 4782969 z. -/
def route220 : Chain :=
  ⟨⟨111168658, 603979776⟩, 26, [], 26⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111168658 603979776 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 48470 (mod 262144): B = 111675538 (mod 603979776), clock 26, endpoint 884369 + 4782969 z. -/
def route221 : Chain :=
  ⟨⟨111675538, 603979776⟩, 26, [], 26⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111675538 603979776 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 48472 (mod 262144): B = 111680146 (mod 603979776), clock 26, endpoint 7959647 + 43046721 z. -/
def route222 : Chain :=
  ⟨⟨111680146, 603979776⟩, 26, [], 26⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111680146 603979776 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 48728 (mod 262144): B = 112269970 (mod 603979776), clock 26, endpoint 8001686 + 43046721 z. -/
def route223 : Chain :=
  ⟨⟨112269970, 603979776⟩, 26, [], 26⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112269970 603979776 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 48881 (mod 262144): B = 112622482 (mod 603979776), clock 26, endpoint 297290 + 1594323 z. -/
def route224 : Chain :=
  ⟨⟨112622482, 603979776⟩, 26, [], 26⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112622482 603979776 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 48998 (mod 262144): B = 112892050 (mod 603979776), clock 26, endpoint 8046020 + 43046721 z. -/
def route225 : Chain :=
  ⟨⟨112892050, 603979776⟩, 26, [], 26⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112892050 603979776 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 49138 (mod 262144): B = 113214610 (mod 603979776), clock 26, endpoint 2689670 + 14348907 z. -/
def route226 : Chain :=
  ⟨⟨113214610, 603979776⟩, 26, [], 26⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113214610 603979776 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 49846 (mod 262144): B = 114845842 (mod 603979776), clock 26, endpoint 2728424 + 14348907 z. -/
def route227 : Chain :=
  ⟨⟨114845842, 603979776⟩, 26, [], 26⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114845842 603979776 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 50118 (mod 262144): B = 115472530 (mod 603979776), clock 26, endpoint 8229935 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨115472530, 603979776⟩, 26, [], 26⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115472530 603979776 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 50134 (mod 262144): B = 115509394 (mod 603979776), clock 26, endpoint 8232563 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨115509394, 603979776⟩, 26, [], 26⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115509394 603979776 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 50579 (mod 262144): B = 116534674 (mod 603979776), clock 26, endpoint 2768546 + 14348907 z. -/
def route230 : Chain :=
  ⟨⟨116534674, 603979776⟩, 26, [], 26⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116534674 603979776 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 50594 (mod 262144): B = 116569234 (mod 603979776), clock 26, endpoint 923123 + 4782969 z. -/
def route231 : Chain :=
  ⟨⟨116569234, 603979776⟩, 26, [], 26⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116569234 603979776 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 50598 (mod 262144): B = 116578450 (mod 603979776), clock 26, endpoint 8308757 + 43046721 z. -/
def route232 : Chain :=
  ⟨⟨116578450, 603979776⟩, 26, [], 26⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116578450 603979776 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 50632 (mod 262144): B = 116656786 (mod 603979776), clock 26, endpoint 923816 + 4782969 z. -/
def route233 : Chain :=
  ⟨⟨116656786, 603979776⟩, 26, [], 26⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116656786 603979776 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 50787 (mod 262144): B = 117013906 (mod 603979776), clock 26, endpoint 2779931 + 14348907 z. -/
def route234 : Chain :=
  ⟨⟨117013906, 603979776⟩, 26, [], 26⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117013906 603979776 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 50872 (mod 262144): B = 117209746 (mod 603979776), clock 26, endpoint 2784584 + 14348907 z. -/
def route235 : Chain :=
  ⟨⟨117209746, 603979776⟩, 26, [], 26⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117209746 603979776 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 51291 (mod 262144): B = 118175122 (mod 603979776), clock 26, endpoint 935840 + 4782969 z. -/
def route236 : Chain :=
  ⟨⟨118175122, 603979776⟩, 26, [], 26⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118175122 603979776 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 51337 (mod 262144): B = 118281106 (mod 603979776), clock 26, endpoint 2810036 + 14348907 z. -/
def route237 : Chain :=
  ⟨⟨118281106, 603979776⟩, 26, [], 26⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118281106 603979776 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 51402 (mod 262144): B = 118430866 (mod 603979776), clock 26, endpoint 937865 + 4782969 z. -/
def route238 : Chain :=
  ⟨⟨118430866, 603979776⟩, 26, [], 26⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118430866 603979776 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 51410 (mod 262144): B = 118449298 (mod 603979776), clock 26, endpoint 2814032 + 14348907 z. -/
def route239 : Chain :=
  ⟨⟨118449298, 603979776⟩, 26, [], 26⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118449298 603979776 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 51547 (mod 262144): B = 118764946 (mod 603979776), clock 26, endpoint 940511 + 4782969 z. -/
def route240 : Chain :=
  ⟨⟨118764946, 603979776⟩, 26, [], 26⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118764946 603979776 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 51854 (mod 262144): B = 119472274 (mod 603979776), clock 26, endpoint 315371 + 1594323 z. -/
def route241 : Chain :=
  ⟨⟨119472274, 603979776⟩, 26, [], 26⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119472274 603979776 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 51923 (mod 262144): B = 119631250 (mod 603979776), clock 26, endpoint 2842112 + 14348907 z. -/
def route242 : Chain :=
  ⟨⟨119631250, 603979776⟩, 26, [], 26⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119631250 603979776 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 52227 (mod 262144): B = 120331666 (mod 603979776), clock 26, endpoint 2858753 + 14348907 z. -/
def route243 : Chain :=
  ⟨⟨120331666, 603979776⟩, 26, [], 26⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120331666 603979776 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 52245 (mod 262144): B = 120373138 (mod 603979776), clock 26, endpoint 953246 + 4782969 z. -/
def route244 : Chain :=
  ⟨⟨120373138, 603979776⟩, 26, [], 26⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120373138 603979776 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 52378 (mod 262144): B = 120679570 (mod 603979776), clock 26, endpoint 8601050 + 43046721 z. -/
def route245 : Chain :=
  ⟨⟨120679570, 603979776⟩, 26, [], 26⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120679570 603979776 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 52831 (mod 262144): B = 121723282 (mod 603979776), clock 26, endpoint 963938 + 4782969 z. -/
def route246 : Chain :=
  ⟨⟨121723282, 603979776⟩, 26, [], 26⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121723282 603979776 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 52952 (mod 262144): B = 122002066 (mod 603979776), clock 26, endpoint 8695307 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨122002066, 603979776⟩, 26, [], 26⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122002066 603979776 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 53055 (mod 262144): B = 122239378 (mod 603979776), clock 26, endpoint 2904074 + 14348907 z. -/
def route248 : Chain :=
  ⟨⟨122239378, 603979776⟩, 26, [], 26⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122239378 603979776 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 53530 (mod 262144): B = 123333778 (mod 603979776), clock 26, endpoint 8790221 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨123333778, 603979776⟩, 26, [], 26⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123333778 603979776 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 53597 (mod 262144): B = 123488146 (mod 603979776), clock 26, endpoint 2933741 + 14348907 z. -/
def route250 : Chain :=
  ⟨⟨123488146, 603979776⟩, 26, [], 26⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123488146 603979776 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 53624 (mod 262144): B = 123550354 (mod 603979776), clock 26, endpoint 8805656 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨123550354, 603979776⟩, 26, [], 26⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123550354 603979776 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 53694 (mod 262144): B = 123711634 (mod 603979776), clock 26, endpoint 2939051 + 14348907 z. -/
def route252 : Chain :=
  ⟨⟨123711634, 603979776⟩, 26, [], 26⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123711634 603979776 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 53711 (mod 262144): B = 123750802 (mod 603979776), clock 26, endpoint 979994 + 4782969 z. -/
def route253 : Chain :=
  ⟨⟨123750802, 603979776⟩, 26, [], 26⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123750802 603979776 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 53784 (mod 262144): B = 123918994 (mod 603979776), clock 26, endpoint 981326 + 4782969 z. -/
def route254 : Chain :=
  ⟨⟨123918994, 603979776⟩, 26, [], 26⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123918994 603979776 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 54053 (mod 262144): B = 124538770 (mod 603979776), clock 26, endpoint 328745 + 1594323 z. -/
def route255 : Chain :=
  ⟨⟨124538770, 603979776⟩, 26, [], 26⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124538770 603979776 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 54220 (mod 262144): B = 124923538 (mod 603979776), clock 26, endpoint 2967842 + 14348907 z. -/
def route256 : Chain :=
  ⟨⟨124923538, 603979776⟩, 26, [], 26⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124923538 603979776 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 54342 (mod 262144): B = 125204626 (mod 603979776), clock 26, endpoint 2974520 + 14348907 z. -/
def route257 : Chain :=
  ⟨⟨125204626, 603979776⟩, 26, [], 26⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125204626 603979776 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 54776 (mod 262144): B = 126204562 (mod 603979776), clock 26, endpoint 8994827 + 43046721 z. -/
def route258 : Chain :=
  ⟨⟨126204562, 603979776⟩, 26, [], 26⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126204562 603979776 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 55448 (mod 262144): B = 127752850 (mod 603979776), clock 26, endpoint 9105176 + 43046721 z. -/
def route259 : Chain :=
  ⟨⟨127752850, 603979776⟩, 26, [], 26⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127752850 603979776 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 55478 (mod 262144): B = 127821970 (mod 603979776), clock 26, endpoint 3036701 + 14348907 z. -/
def route260 : Chain :=
  ⟨⟨127821970, 603979776⟩, 26, [], 26⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127821970 603979776 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 55600 (mod 262144): B = 128103058 (mod 603979776), clock 26, endpoint 3043379 + 14348907 z. -/
def route261 : Chain :=
  ⟨⟨128103058, 603979776⟩, 26, [], 26⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128103058 603979776 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 55811 (mod 262144): B = 128589202 (mod 603979776), clock 26, endpoint 339437 + 1594323 z. -/
def route262 : Chain :=
  ⟨⟨128589202, 603979776⟩, 26, [], 26⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128589202 603979776 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 55912 (mod 262144): B = 128821906 (mod 603979776), clock 26, endpoint 9181370 + 43046721 z. -/
def route263 : Chain :=
  ⟨⟨128821906, 603979776⟩, 26, [], 26⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128821906 603979776 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 56186 (mod 262144): B = 129453202 (mod 603979776), clock 26, endpoint 3075455 + 14348907 z. -/
def route264 : Chain :=
  ⟨⟨129453202, 603979776⟩, 26, [], 26⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129453202 603979776 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 56678 (mod 262144): B = 130586770 (mod 603979776), clock 26, endpoint 9307154 + 43046721 z. -/
def route265 : Chain :=
  ⟨⟨130586770, 603979776⟩, 26, [], 26⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130586770 603979776 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 56914 (mod 262144): B = 131130514 (mod 603979776), clock 26, endpoint 9345908 + 43046721 z. -/
def route266 : Chain :=
  ⟨⟨131130514, 603979776⟩, 26, [], 26⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131130514 603979776 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 57343 (mod 262144): B = 132118930 (mod 603979776), clock 26, endpoint 3138785 + 14348907 z. -/
def route267 : Chain :=
  ⟨⟨132118930, 603979776⟩, 26, [], 26⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132118930 603979776 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 57488 (mod 262144): B = 132453010 (mod 603979776), clock 26, endpoint 9440165 + 43046721 z. -/
def route268 : Chain :=
  ⟨⟨132453010, 603979776⟩, 26, [], 26⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132453010 603979776 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 57576 (mod 262144): B = 132655762 (mod 603979776), clock 26, endpoint 28363844 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨132655762, 603979776⟩, 26, [], 26⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132655762 603979776 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 58047 (mod 262144): B = 133740946 (mod 603979776), clock 26, endpoint 353036 + 1594323 z. -/
def route270 : Chain :=
  ⟨⟨133740946, 603979776⟩, 26, [], 26⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133740946 603979776 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 58160 (mod 262144): B = 134001298 (mod 603979776), clock 26, endpoint 9550514 + 43046721 z. -/
def route271 : Chain :=
  ⟨⟨134001298, 603979776⟩, 26, [], 26⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134001298 603979776 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 58266 (mod 262144): B = 134245522 (mod 603979776), clock 26, endpoint 9567920 + 43046721 z. -/
def route272 : Chain :=
  ⟨⟨134245522, 603979776⟩, 26, [], 26⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134245522 603979776 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 58824 (mod 262144): B = 135531154 (mod 603979776), clock 26, endpoint 3219851 + 14348907 z. -/
def route273 : Chain :=
  ⟨⟨135531154, 603979776⟩, 26, [], 26⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135531154 603979776 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 58938 (mod 262144): B = 135793810 (mod 603979776), clock 26, endpoint 9678269 + 43046721 z. -/
def route274 : Chain :=
  ⟨⟨135793810, 603979776⟩, 26, [], 26⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135793810 603979776 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 58971 (mod 262144): B = 135869842 (mod 603979776), clock 26, endpoint 3227897 + 14348907 z. -/
def route275 : Chain :=
  ⟨⟨135869842, 603979776⟩, 26, [], 26⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135869842 603979776 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 59027 (mod 262144): B = 135998866 (mod 603979776), clock 26, endpoint 9692885 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨135998866, 603979776⟩, 26, [], 26⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135998866 603979776 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 59171 (mod 262144): B = 136330642 (mod 603979776), clock 26, endpoint 1079615 + 4782969 z. -/
def route277 : Chain :=
  ⟨⟨136330642, 603979776⟩, 26, [], 26⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136330642 603979776 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 59208 (mod 262144): B = 136415890 (mod 603979776), clock 26, endpoint 1080290 + 4782969 z. -/
def route278 : Chain :=
  ⟨⟨136415890, 603979776⟩, 26, [], 26⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136415890 603979776 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 59326 (mod 262144): B = 136687762 (mod 603979776), clock 26, endpoint 3247328 + 14348907 z. -/
def route279 : Chain :=
  ⟨⟨136687762, 603979776⟩, 26, [], 26⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136687762 603979776 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 59512 (mod 262144): B = 137116306 (mod 603979776), clock 26, endpoint 9772526 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨137116306, 603979776⟩, 26, [], 26⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137116306 603979776 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 59656 (mod 262144): B = 137448082 (mod 603979776), clock 26, endpoint 3265391 + 14348907 z. -/
def route281 : Chain :=
  ⟨⟨137448082, 603979776⟩, 26, [], 26⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137448082 603979776 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 60014 (mod 262144): B = 138272914 (mod 603979776), clock 26, endpoint 1094996 + 4782969 z. -/
def route282 : Chain :=
  ⟨⟨138272914, 603979776⟩, 26, [], 26⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138272914 603979776 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 60090 (mod 262144): B = 138448018 (mod 603979776), clock 26, endpoint 9867440 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨138448018, 603979776⟩, 26, [], 26⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138448018 603979776 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 60270 (mod 262144): B = 138862738 (mod 603979776), clock 26, endpoint 1099667 + 4782969 z. -/
def route284 : Chain :=
  ⟨⟨138862738, 603979776⟩, 26, [], 26⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138862738 603979776 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 60307 (mod 262144): B = 138947986 (mod 603979776), clock 26, endpoint 1100342 + 4782969 z. -/
def route285 : Chain :=
  ⟨⟨138947986, 603979776⟩, 26, [], 26⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138947986 603979776 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 60902 (mod 262144): B = 140318866 (mod 603979776), clock 26, endpoint 3333593 + 14348907 z. -/
def route286 : Chain :=
  ⟨⟨140318866, 603979776⟩, 26, [], 26⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140318866 603979776 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 61086 (mod 262144): B = 140742802 (mod 603979776), clock 26, endpoint 30092978 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨140742802, 603979776⟩, 26, [], 26⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140742802 603979776 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 61160 (mod 262144): B = 140913298 (mod 603979776), clock 26, endpoint 10043144 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨140913298, 603979776⟩, 26, [], 26⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140913298 603979776 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 61208 (mod 262144): B = 141023890 (mod 603979776), clock 26, endpoint 30153080 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨141023890, 603979776⟩, 26, [], 26⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141023890 603979776 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 61553 (mod 262144): B = 141818770 (mod 603979776), clock 26, endpoint 1123076 + 4782969 z. -/
def route290 : Chain :=
  ⟨⟨141818770, 603979776⟩, 26, [], 26⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141818770 603979776 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 61590 (mod 262144): B = 141904018 (mod 603979776), clock 26, endpoint 1123751 + 4782969 z. -/
def route291 : Chain :=
  ⟨⟨141904018, 603979776⟩, 26, [], 26⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141904018 603979776 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 61846 (mod 262144): B = 142493842 (mod 603979776), clock 26, endpoint 1128422 + 4782969 z. -/
def route292 : Chain :=
  ⟨⟨142493842, 603979776⟩, 26, [], 26⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142493842 603979776 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 62250 (mod 262144): B = 143424658 (mod 603979776), clock 26, endpoint 1135793 + 4782969 z. -/
def route293 : Chain :=
  ⟨⟨143424658, 603979776⟩, 26, [], 26⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143424658 603979776 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 62334 (mod 262144): B = 143618194 (mod 603979776), clock 26, endpoint 10235927 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨143618194, 603979776⟩, 26, [], 26⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143618194 603979776 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 62890 (mod 262144): B = 144899218 (mod 603979776), clock 26, endpoint 30981683 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨144899218, 603979776⟩, 26, [], 26⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144899218 603979776 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 62966 (mod 262144): B = 145074322 (mod 603979776), clock 26, endpoint 3446570 + 14348907 z. -/
def route296 : Chain :=
  ⟨⟨145074322, 603979776⟩, 26, [], 26⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145074322 603979776 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 63459 (mod 262144): B = 146210194 (mod 603979776), clock 26, endpoint 1157852 + 4782969 z. -/
def route297 : Chain :=
  ⟨⟨146210194, 603979776⟩, 26, [], 26⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146210194 603979776 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 63474 (mod 262144): B = 146244754 (mod 603979776), clock 26, endpoint 10423127 + 43046721 z. -/
def route298 : Chain :=
  ⟨⟨146244754, 603979776⟩, 26, [], 26⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146244754 603979776 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 63662 (mod 262144): B = 146677906 (mod 603979776), clock 26, endpoint 3484667 + 14348907 z. -/
def route299 : Chain :=
  ⟨⟨146677906, 603979776⟩, 26, [], 26⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146677906 603979776 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 63699 (mod 262144): B = 146763154 (mod 603979776), clock 26, endpoint 3486692 + 14348907 z. -/
def route300 : Chain :=
  ⟨⟨146763154, 603979776⟩, 26, [], 26⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146763154 603979776 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 64048 (mod 262144): B = 147567250 (mod 603979776), clock 26, endpoint 10517384 + 43046721 z. -/
def route301 : Chain :=
  ⟨⟨147567250, 603979776⟩, 26, [], 26⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147567250 603979776 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 64229 (mod 262144): B = 147984274 (mod 603979776), clock 26, endpoint 1171901 + 4782969 z. -/
def route302 : Chain :=
  ⟨⟨147984274, 603979776⟩, 26, [], 26⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147984274 603979776 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 64652 (mod 262144): B = 148958866 (mod 603979776), clock 26, endpoint 3538856 + 14348907 z. -/
def route303 : Chain :=
  ⟨⟨148958866, 603979776⟩, 26, [], 26⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148958866 603979776 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 64826 (mod 262144): B = 149359762 (mod 603979776), clock 26, endpoint 10645139 + 43046721 z. -/
def route304 : Chain :=
  ⟨⟨149359762, 603979776⟩, 26, [], 26⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149359762 603979776 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 64926 (mod 262144): B = 149590162 (mod 603979776), clock 26, endpoint 31984679 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨149590162, 603979776⟩, 26, [], 26⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149590162 603979776 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 64970 (mod 262144): B = 149691538 (mod 603979776), clock 26, endpoint 3556262 + 14348907 z. -/
def route306 : Chain :=
  ⟨⟨149691538, 603979776⟩, 26, [], 26⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149691538 603979776 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 66064 (mod 262144): B = 152212114 (mod 603979776), clock 26, endpoint 97635881 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨152212114, 603979776⟩, 26, [], 26⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152212114 603979776 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 66182 (mod 262144): B = 152483986 (mod 603979776), clock 26, endpoint 10867808 + 43046721 z. -/
def route308 : Chain :=
  ⟨⟨152483986, 603979776⟩, 26, [], 26⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152483986 603979776 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 66354 (mod 262144): B = 152880274 (mod 603979776), clock 26, endpoint 1210673 + 4782969 z. -/
def route309 : Chain :=
  ⟨⟨152880274, 603979776⟩, 26, [], 26⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152880274 603979776 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 66474 (mod 262144): B = 153156754 (mod 603979776), clock 26, endpoint 10915757 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨153156754, 603979776⟩, 26, [], 26⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153156754 603979776 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 66558 (mod 262144): B = 153350290 (mod 603979776), clock 26, endpoint 3643184 + 14348907 z. -/
def route311 : Chain :=
  ⟨⟨153350290, 603979776⟩, 26, [], 26⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153350290 603979776 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 66704 (mod 262144): B = 153686674 (mod 603979776), clock 26, endpoint 3651176 + 14348907 z. -/
def route312 : Chain :=
  ⟨⟨153686674, 603979776⟩, 26, [], 26⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153686674 603979776 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 66867 (mod 262144): B = 154062226 (mod 603979776), clock 26, endpoint 1220033 + 4782969 z. -/
def route313 : Chain :=
  ⟨⟨154062226, 603979776⟩, 26, [], 26⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154062226 603979776 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 66904 (mod 262144): B = 154147474 (mod 603979776), clock 26, endpoint 1220708 + 4782969 z. -/
def route314 : Chain :=
  ⟨⟨154147474, 603979776⟩, 26, [], 26⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154147474 603979776 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 66949 (mod 262144): B = 154251154 (mod 603979776), clock 26, endpoint 3664586 + 14348907 z. -/
def route315 : Chain :=
  ⟨⟨154251154, 603979776⟩, 26, [], 26⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154251154 603979776 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 67160 (mod 262144): B = 154737298 (mod 603979776), clock 26, endpoint 1225379 + 4782969 z. -/
def route316 : Chain :=
  ⟨⟨154737298, 603979776⟩, 26, [], 26⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154737298 603979776 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 67352 (mod 262144): B = 155179666 (mod 603979776), clock 26, endpoint 3686645 + 14348907 z. -/
def route317 : Chain :=
  ⟨⟨155179666, 603979776⟩, 26, [], 26⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155179666 603979776 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 67432 (mod 262144): B = 155363986 (mod 603979776), clock 26, endpoint 11073071 + 43046721 z. -/
def route318 : Chain :=
  ⟨⟨155363986, 603979776⟩, 26, [], 26⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155363986 603979776 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 67564 (mod 262144): B = 155668114 (mod 603979776), clock 26, endpoint 1232750 + 4782969 z. -/
def route319 : Chain :=
  ⟨⟨155668114, 603979776⟩, 26, [], 26⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155668114 603979776 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 67731 (mod 262144): B = 156052882 (mod 603979776), clock 26, endpoint 33366512 + 129140163 z. -/
def route320 : Chain :=
  ⟨⟨156052882, 603979776⟩, 26, [], 26⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156052882 603979776 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 67819 (mod 262144): B = 156255634 (mod 603979776), clock 26, endpoint 1237403 + 4782969 z. -/
def route321 : Chain :=
  ⟨⟨156255634, 603979776⟩, 26, [], 26⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156255634 603979776 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 67859 (mod 262144): B = 156347794 (mod 603979776), clock 26, endpoint 11143190 + 43046721 z. -/
def route322 : Chain :=
  ⟨⟨156347794, 603979776⟩, 26, [], 26⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156347794 603979776 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 67967 (mod 262144): B = 156596626 (mod 603979776), clock 26, endpoint 1240103 + 4782969 z. -/
def route323 : Chain :=
  ⟨⟨156596626, 603979776⟩, 26, [], 26⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156596626 603979776 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 68115 (mod 262144): B = 156937618 (mod 603979776), clock 26, endpoint 11185229 + 43046721 z. -/
def route324 : Chain :=
  ⟨⟨156937618, 603979776⟩, 26, [], 26⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156937618 603979776 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 68134 (mod 262144): B = 156981394 (mod 603979776), clock 26, endpoint 3729449 + 14348907 z. -/
def route325 : Chain :=
  ⟨⟨156981394, 603979776⟩, 26, [], 26⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156981394 603979776 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 68226 (mod 262144): B = 157193362 (mod 603979776), clock 26, endpoint 100831088 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨157193362, 603979776⟩, 26, [], 26⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157193362 603979776 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 68280 (mod 262144): B = 157317778 (mod 603979776), clock 26, endpoint 3737441 + 14348907 z. -/
def route327 : Chain :=
  ⟨⟨157317778, 603979776⟩, 26, [], 26⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157317778 603979776 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 68390 (mod 262144): B = 157571218 (mod 603979776), clock 26, endpoint 3743462 + 14348907 z. -/
def route328 : Chain :=
  ⟨⟨157571218, 603979776⟩, 26, [], 26⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157571218 603979776 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 68443 (mod 262144): B = 157693330 (mod 603979776), clock 26, endpoint 1248788 + 4782969 z. -/
def route329 : Chain :=
  ⟨⟨157693330, 603979776⟩, 26, [], 26⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157693330 603979776 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 68462 (mod 262144): B = 157737106 (mod 603979776), clock 26, endpoint 3747404 + 14348907 z. -/
def route330 : Chain :=
  ⟨⟨157737106, 603979776⟩, 26, [], 26⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157737106 603979776 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 68574 (mod 262144): B = 157995154 (mod 603979776), clock 26, endpoint 101345384 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨157995154, 603979776⟩, 26, [], 26⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157995154 603979776 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 68678 (mod 262144): B = 158234770 (mod 603979776), clock 26, endpoint 11277677 + 43046721 z. -/
def route332 : Chain :=
  ⟨⟨158234770, 603979776⟩, 26, [], 26⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158234770 603979776 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 68773 (mod 262144): B = 158453650 (mod 603979776), clock 26, endpoint 1254809 + 4782969 z. -/
def route333 : Chain :=
  ⟨⟨158453650, 603979776⟩, 26, [], 26⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158453650 603979776 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 68894 (mod 262144): B = 158732434 (mod 603979776), clock 26, endpoint 11313146 + 43046721 z. -/
def route334 : Chain :=
  ⟨⟨158732434, 603979776⟩, 26, [], 26⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158732434 603979776 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 69506 (mod 262144): B = 160142482 (mod 603979776), clock 26, endpoint 1268183 + 4782969 z. -/
def route335 : Chain :=
  ⟨⟨160142482, 603979776⟩, 26, [], 26⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160142482 603979776 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 69582 (mod 262144): B = 160317586 (mod 603979776), clock 26, endpoint 11426123 + 43046721 z. -/
def route336 : Chain :=
  ⟨⟨160317586, 603979776⟩, 26, [], 26⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160317586 603979776 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 69728 (mod 262144): B = 160653970 (mod 603979776), clock 26, endpoint 11450099 + 43046721 z. -/
def route337 : Chain :=
  ⟨⟨160653970, 603979776⟩, 26, [], 26⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160653970 603979776 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 69745 (mod 262144): B = 160693138 (mod 603979776), clock 26, endpoint 3817631 + 14348907 z. -/
def route338 : Chain :=
  ⟨⟨160693138, 603979776⟩, 26, [], 26⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160693138 603979776 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 70038 (mod 262144): B = 161368210 (mod 603979776), clock 26, endpoint 3833669 + 14348907 z. -/
def route339 : Chain :=
  ⟨⟨161368210, 603979776⟩, 26, [], 26⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161368210 603979776 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 70467 (mod 262144): B = 162356626 (mod 603979776), clock 26, endpoint 3857150 + 14348907 z. -/
def route340 : Chain :=
  ⟨⟨162356626, 603979776⟩, 26, [], 26⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162356626 603979776 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 70608 (mod 262144): B = 162681490 (mod 603979776), clock 26, endpoint 11594603 + 43046721 z. -/
def route341 : Chain :=
  ⟨⟨162681490, 603979776⟩, 26, [], 26⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162681490 603979776 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 70736 (mod 262144): B = 162976402 (mod 603979776), clock 26, endpoint 3871874 + 14348907 z. -/
def route342 : Chain :=
  ⟨⟨162976402, 603979776⟩, 26, [], 26⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162976402 603979776 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 71176 (mod 262144): B = 163990162 (mod 603979776), clock 26, endpoint 35063624 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨163990162, 603979776⟩, 26, [], 26⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163990162 603979776 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 71378 (mod 262144): B = 164455570 (mod 603979776), clock 26, endpoint 105489398 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨164455570, 603979776⟩, 26, [], 26⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164455570 603979776 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 71505 (mod 262144): B = 164748178 (mod 603979776), clock 26, endpoint 3913967 + 14348907 z. -/
def route345 : Chain :=
  ⟨⟨164748178, 603979776⟩, 26, [], 26⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164748178 603979776 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 71542 (mod 262144): B = 164833426 (mod 603979776), clock 26, endpoint 3915992 + 14348907 z. -/
def route346 : Chain :=
  ⟨⟨164833426, 603979776⟩, 26, [], 26⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164833426 603979776 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 71558 (mod 262144): B = 164870290 (mod 603979776), clock 26, endpoint 35251805 + 129140163 z. -/
def route347 : Chain :=
  ⟨⟨164870290, 603979776⟩, 26, [], 26⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164870290 603979776 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 71798 (mod 262144): B = 165423250 (mod 603979776), clock 26, endpoint 3930005 + 14348907 z. -/
def route348 : Chain :=
  ⟨⟨165423250, 603979776⟩, 26, [], 26⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165423250 603979776 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 71888 (mod 262144): B = 165630610 (mod 603979776), clock 26, endpoint 1311644 + 4782969 z. -/
def route349 : Chain :=
  ⟨⟨165630610, 603979776⟩, 26, [], 26⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165630610 603979776 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 72046 (mod 262144): B = 165994642 (mod 603979776), clock 26, endpoint 438176 + 1594323 z. -/
def route350 : Chain :=
  ⟨⟨165994642, 603979776⟩, 26, [], 26⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165994642 603979776 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 72153 (mod 262144): B = 166241170 (mod 603979776), clock 26, endpoint 3949436 + 14348907 z. -/
def route351 : Chain :=
  ⟨⟨166241170, 603979776⟩, 26, [], 26⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166241170 603979776 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 72177 (mod 262144): B = 166296466 (mod 603979776), clock 26, endpoint 1316918 + 4782969 z. -/
def route352 : Chain :=
  ⟨⟨166296466, 603979776⟩, 26, [], 26⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166296466 603979776 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 72966 (mod 262144): B = 168114322 (mod 603979776), clock 26, endpoint 11981810 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨168114322, 603979776⟩, 26, [], 26⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168114322 603979776 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 72999 (mod 262144): B = 168190354 (mod 603979776), clock 26, endpoint 443972 + 1594323 z. -/
def route354 : Chain :=
  ⟨⟨168190354, 603979776⟩, 26, [], 26⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168190354 603979776 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 73171 (mod 262144): B = 168586642 (mod 603979776), clock 26, endpoint 1335053 + 4782969 z. -/
def route355 : Chain :=
  ⟨⟨168586642, 603979776⟩, 26, [], 26⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168586642 603979776 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 73414 (mod 262144): B = 169146514 (mod 603979776), clock 26, endpoint 12055376 + 43046721 z. -/
def route356 : Chain :=
  ⟨⟨169146514, 603979776⟩, 26, [], 26⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169146514 603979776 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 73430 (mod 262144): B = 169183378 (mod 603979776), clock 26, endpoint 12058004 + 43046721 z. -/
def route357 : Chain :=
  ⟨⟨169183378, 603979776⟩, 26, [], 26⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169183378 603979776 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 73501 (mod 262144): B = 169346962 (mod 603979776), clock 26, endpoint 1341074 + 4782969 z. -/
def route358 : Chain :=
  ⟨⟨169346962, 603979776⟩, 26, [], 26⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169346962 603979776 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 73594 (mod 262144): B = 169561234 (mod 603979776), clock 26, endpoint 4028312 + 14348907 z. -/
def route359 : Chain :=
  ⟨⟨169561234, 603979776⟩, 26, [], 26⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169561234 603979776 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 73998 (mod 262144): B = 170492050 (mod 603979776), clock 26, endpoint 36453827 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨170492050, 603979776⟩, 26, [], 26⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170492050 603979776 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 74022 (mod 262144): B = 170547346 (mod 603979776), clock 26, endpoint 4051739 + 14348907 z. -/
def route361 : Chain :=
  ⟨⟨170547346, 603979776⟩, 26, [], 26⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170547346 603979776 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 74290 (mod 262144): B = 171164818 (mod 603979776), clock 26, endpoint 4066409 + 14348907 z. -/
def route362 : Chain :=
  ⟨⟨171164818, 603979776⟩, 26, [], 26⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171164818 603979776 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 75042 (mod 262144): B = 172897426 (mod 603979776), clock 26, endpoint 12322712 + 43046721 z. -/
def route363 : Chain :=
  ⟨⟨172897426, 603979776⟩, 26, [], 26⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172897426 603979776 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 75059 (mod 262144): B = 172936594 (mod 603979776), clock 26, endpoint 4108502 + 14348907 z. -/
def route364 : Chain :=
  ⟨⟨172936594, 603979776⟩, 26, [], 26⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172936594 603979776 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 75298 (mod 262144): B = 173487250 (mod 603979776), clock 26, endpoint 12364751 + 43046721 z. -/
def route365 : Chain :=
  ⟨⟨173487250, 603979776⟩, 26, [], 26⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173487250 603979776 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 75352 (mod 262144): B = 173611666 (mod 603979776), clock 26, endpoint 4124540 + 14348907 z. -/
def route366 : Chain :=
  ⟨⟨173611666, 603979776⟩, 26, [], 26⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 173611666 603979776 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 75672 (mod 262144): B = 174348946 (mod 603979776), clock 26, endpoint 37278488 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨174348946, 603979776⟩, 26, [], 26⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174348946 603979776 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 75678 (mod 262144): B = 174362770 (mod 603979776), clock 26, endpoint 12427148 + 43046721 z. -/
def route368 : Chain :=
  ⟨⟨174362770, 603979776⟩, 26, [], 26⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174362770 603979776 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 75775 (mod 262144): B = 174586258 (mod 603979776), clock 26, endpoint 12443078 + 43046721 z. -/
def route369 : Chain :=
  ⟨⟨174586258, 603979776⟩, 26, [], 26⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174586258 603979776 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 75922 (mod 262144): B = 174924946 (mod 603979776), clock 26, endpoint 12467216 + 43046721 z. -/
def route370 : Chain :=
  ⟨⟨174924946, 603979776⟩, 26, [], 26⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174924946 603979776 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 76050 (mod 262144): B = 175219858 (mod 603979776), clock 26, endpoint 4162745 + 14348907 z. -/
def route371 : Chain :=
  ⟨⟨175219858, 603979776⟩, 26, [], 26⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175219858 603979776 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 76490 (mod 262144): B = 176233618 (mod 603979776), clock 26, endpoint 37681463 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨176233618, 603979776⟩, 26, [], 26⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176233618 603979776 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 76555 (mod 262144): B = 176383378 (mod 603979776), clock 26, endpoint 465599 + 1594323 z. -/
def route373 : Chain :=
  ⟨⟨176383378, 603979776⟩, 26, [], 26⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176383378 603979776 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 76635 (mod 262144): B = 176567698 (mod 603979776), clock 26, endpoint 4194767 + 14348907 z. -/
def route374 : Chain :=
  ⟨⟨176567698, 603979776⟩, 26, [], 26⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176567698 603979776 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 76819 (mod 262144): B = 176991634 (mod 603979776), clock 26, endpoint 4204838 + 14348907 z. -/
def route375 : Chain :=
  ⟨⟨176991634, 603979776⟩, 26, [], 26⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176991634 603979776 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 76856 (mod 262144): B = 177076882 (mod 603979776), clock 26, endpoint 4206863 + 14348907 z. -/
def route376 : Chain :=
  ⟨⟨177076882, 603979776⟩, 26, [], 26⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177076882 603979776 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 76965 (mod 262144): B = 177328018 (mod 603979776), clock 26, endpoint 4212830 + 14348907 z. -/
def route377 : Chain :=
  ⟨⟨177328018, 603979776⟩, 26, [], 26⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177328018 603979776 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 77112 (mod 262144): B = 177666706 (mod 603979776), clock 26, endpoint 4220876 + 14348907 z. -/
def route378 : Chain :=
  ⟨⟨177666706, 603979776⟩, 26, [], 26⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177666706 603979776 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 77147 (mod 262144): B = 177747346 (mod 603979776), clock 26, endpoint 4222793 + 14348907 z. -/
def route379 : Chain :=
  ⟨⟨177747346, 603979776⟩, 26, [], 26⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177747346 603979776 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 77150 (mod 262144): B = 177754258 (mod 603979776), clock 26, endpoint 38006597 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨177754258, 603979776⟩, 26, [], 26⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177754258 603979776 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 77864 (mod 262144): B = 179399314 (mod 603979776), clock 26, endpoint 12786113 + 43046721 z. -/
def route381 : Chain :=
  ⟨⟨179399314, 603979776⟩, 26, [], 26⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179399314 603979776 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 77950 (mod 262144): B = 179597458 (mod 603979776), clock 26, endpoint 12800234 + 43046721 z. -/
def route382 : Chain :=
  ⟨⟨179597458, 603979776⟩, 26, [], 26⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179597458 603979776 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 78117 (mod 262144): B = 179982226 (mod 603979776), clock 26, endpoint 1425296 + 4782969 z. -/
def route383 : Chain :=
  ⟨⟨179982226, 603979776⟩, 26, [], 26⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179982226 603979776 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 78170 (mod 262144): B = 180104338 (mod 603979776), clock 26, endpoint 12836360 + 43046721 z. -/
def route384 : Chain :=
  ⟨⟨180104338, 603979776⟩, 26, [], 26⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180104338 603979776 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 78688 (mod 262144): B = 181297810 (mod 603979776), clock 26, endpoint 4307141 + 14348907 z. -/
def route385 : Chain :=
  ⟨⟨181297810, 603979776⟩, 26, [], 26⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181297810 603979776 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 78744 (mod 262144): B = 181426834 (mod 603979776), clock 26, endpoint 12930617 + 43046721 z. -/
def route386 : Chain :=
  ⟨⟨181426834, 603979776⟩, 26, [], 26⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 181426834 603979776 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 79010 (mod 262144): B = 182039698 (mod 603979776), clock 26, endpoint 480530 + 1594323 z. -/
def route387 : Chain :=
  ⟨⟨182039698, 603979776⟩, 26, [], 26⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182039698 603979776 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 79066 (mod 262144): B = 182168722 (mod 603979776), clock 26, endpoint 12983492 + 43046721 z. -/
def route388 : Chain :=
  ⟨⟨182168722, 603979776⟩, 26, [], 26⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182168722 603979776 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 79322 (mod 262144): B = 182758546 (mod 603979776), clock 26, endpoint 39076589 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨182758546, 603979776⟩, 26, [], 26⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182758546 603979776 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 79336 (mod 262144): B = 182790802 (mod 603979776), clock 26, endpoint 4342610 + 14348907 z. -/
def route390 : Chain :=
  ⟨⟨182790802, 603979776⟩, 26, [], 26⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 182790802 603979776 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 79514 (mod 262144): B = 183200914 (mod 603979776), clock 26, endpoint 117513524 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨183200914, 603979776⟩, 26, [], 26⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183200914 603979776 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 79619 (mod 262144): B = 183442834 (mod 603979776), clock 26, endpoint 1452701 + 4782969 z. -/
def route392 : Chain :=
  ⟨⟨183442834, 603979776⟩, 26, [], 26⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183442834 603979776 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 79642 (mod 262144): B = 183495826 (mod 603979776), clock 26, endpoint 39234233 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨183495826, 603979776⟩, 26, [], 26⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183495826 603979776 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 79974 (mod 262144): B = 184260754 (mod 603979776), clock 26, endpoint 13132595 + 43046721 z. -/
def route394 : Chain :=
  ⟨⟨184260754, 603979776⟩, 26, [], 26⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184260754 603979776 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 80080 (mod 262144): B = 184504978 (mod 603979776), clock 26, endpoint 4383335 + 14348907 z. -/
def route395 : Chain :=
  ⟨⟨184504978, 603979776⟩, 26, [], 26⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184504978 603979776 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 80142 (mod 262144): B = 184647826 (mod 603979776), clock 26, endpoint 4386728 + 14348907 z. -/
def route396 : Chain :=
  ⟨⟨184647826, 603979776⟩, 26, [], 26⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184647826 603979776 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 80760 (mod 262144): B = 186071698 (mod 603979776), clock 26, endpoint 119354978 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨186071698, 603979776⟩, 26, [], 26⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186071698 603979776 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 80888 (mod 262144): B = 186366610 (mod 603979776), clock 26, endpoint 39848051 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨186366610, 603979776⟩, 26, [], 26⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186366610 603979776 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 81218 (mod 262144): B = 187126930 (mod 603979776), clock 26, endpoint 360095564 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨187126930, 603979776⟩, 26, [], 26⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187126930 603979776 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 81645 (mod 262144): B = 188110738 (mod 603979776), clock 26, endpoint 4468997 + 14348907 z. -/
def route400 : Chain :=
  ⟨⟨188110738, 603979776⟩, 26, [], 26⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188110738 603979776 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 81688 (mod 262144): B = 188209810 (mod 603979776), clock 26, endpoint 13414052 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨188209810, 603979776⟩, 26, [], 26⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188209810 603979776 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 81855 (mod 262144): B = 188594578 (mod 603979776), clock 26, endpoint 1493498 + 4782969 z. -/
def route402 : Chain :=
  ⟨⟨188594578, 603979776⟩, 26, [], 26⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188594578 603979776 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 82170 (mod 262144): B = 189320338 (mod 603979776), clock 26, endpoint 4497734 + 14348907 z. -/
def route403 : Chain :=
  ⟨⟨189320338, 603979776⟩, 26, [], 26⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189320338 603979776 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 82426 (mod 262144): B = 189910162 (mod 603979776), clock 26, endpoint 4511747 + 14348907 z. -/
def route404 : Chain :=
  ⟨⟨189910162, 603979776⟩, 26, [], 26⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189910162 603979776 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 83139 (mod 262144): B = 191552914 (mod 603979776), clock 26, endpoint 1516925 + 4782969 z. -/
def route405 : Chain :=
  ⟨⟨191552914, 603979776⟩, 26, [], 26⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191552914 603979776 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 83294 (mod 262144): B = 191910034 (mod 603979776), clock 26, endpoint 4559258 + 14348907 z. -/
def route406 : Chain :=
  ⟨⟨191910034, 603979776⟩, 26, [], 26⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191910034 603979776 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 83404 (mod 262144): B = 192163474 (mod 603979776), clock 26, endpoint 4565279 + 14348907 z. -/
def route407 : Chain :=
  ⟨⟨192163474, 603979776⟩, 26, [], 26⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192163474 603979776 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 83650 (mod 262144): B = 192730258 (mod 603979776), clock 26, endpoint 1526249 + 4782969 z. -/
def route408 : Chain :=
  ⟨⟨192730258, 603979776⟩, 26, [], 26⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192730258 603979776 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 83728 (mod 262144): B = 192909970 (mod 603979776), clock 26, endpoint 13749041 + 43046721 z. -/
def route409 : Chain :=
  ⟨⟨192909970, 603979776⟩, 26, [], 26⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192909970 603979776 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 83801 (mod 262144): B = 193078162 (mod 603979776), clock 26, endpoint 13761029 + 43046721 z. -/
def route410 : Chain :=
  ⟨⟨193078162, 603979776⟩, 26, [], 26⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193078162 603979776 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 84002 (mod 262144): B = 193541266 (mod 603979776), clock 26, endpoint 4598012 + 14348907 z. -/
def route411 : Chain :=
  ⟨⟨193541266, 603979776⟩, 26, [], 26⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193541266 603979776 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 84057 (mod 262144): B = 193667986 (mod 603979776), clock 26, endpoint 13803068 + 43046721 z. -/
def route412 : Chain :=
  ⟨⟨193667986, 603979776⟩, 26, [], 26⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193667986 603979776 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 84168 (mod 262144): B = 193923730 (mod 603979776), clock 26, endpoint 124391639 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨193923730, 603979776⟩, 26, [], 26⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193923730 603979776 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 84650 (mod 262144): B = 195034258 (mod 603979776), clock 26, endpoint 4633481 + 14348907 z. -/
def route414 : Chain :=
  ⟨⟨195034258, 603979776⟩, 26, [], 26⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195034258 603979776 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 84918 (mod 262144): B = 195651730 (mod 603979776), clock 26, endpoint 4648151 + 14348907 z. -/
def route415 : Chain :=
  ⟨⟨195651730, 603979776⟩, 26, [], 26⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195651730 603979776 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 85072 (mod 262144): B = 196006546 (mod 603979776), clock 26, endpoint 13969739 + 43046721 z. -/
def route416 : Chain :=
  ⟨⟨196006546, 603979776⟩, 26, [], 26⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196006546 603979776 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 85448 (mod 262144): B = 196872850 (mod 603979776), clock 26, endpoint 1559054 + 4782969 z. -/
def route417 : Chain :=
  ⟨⟨196872850, 603979776⟩, 26, [], 26⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196872850 603979776 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 85670 (mod 262144): B = 197384338 (mod 603979776), clock 26, endpoint 14067938 + 43046721 z. -/
def route418 : Chain :=
  ⟨⟨197384338, 603979776⟩, 26, [], 26⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197384338 603979776 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 85786 (mod 262144): B = 197651602 (mod 603979776), clock 26, endpoint 4695662 + 14348907 z. -/
def route419 : Chain :=
  ⟨⟨197651602, 603979776⟩, 26, [], 26⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197651602 603979776 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 86074 (mod 262144): B = 198315154 (mod 603979776), clock 26, endpoint 127208495 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨198315154, 603979776⟩, 26, [], 26⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198315154 603979776 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 86202 (mod 262144): B = 198610066 (mod 603979776), clock 26, endpoint 42465890 + 129140163 z. -/
def route421 : Chain :=
  ⟨⟨198610066, 603979776⟩, 26, [], 26⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 198610066 603979776 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 86523 (mod 262144): B = 199349650 (mod 603979776), clock 26, endpoint 526223 + 1594323 z. -/
def route422 : Chain :=
  ⟨⟨199349650, 603979776⟩, 26, [], 26⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199349650 603979776 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 86547 (mod 262144): B = 199404946 (mod 603979776), clock 26, endpoint 1579106 + 4782969 z. -/
def route423 : Chain :=
  ⟨⟨199404946, 603979776⟩, 26, [], 26⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199404946 603979776 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 86876 (mod 262144): B = 200162962 (mod 603979776), clock 26, endpoint 1585109 + 4782969 z. -/
def route424 : Chain :=
  ⟨⟨200162962, 603979776⟩, 26, [], 26⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200162962 603979776 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 87032 (mod 262144): B = 200522386 (mod 603979776), clock 26, endpoint 4763864 + 14348907 z. -/
def route425 : Chain :=
  ⟨⟨200522386, 603979776⟩, 26, [], 26⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200522386 603979776 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 87170 (mod 262144): B = 200840338 (mod 603979776), clock 26, endpoint 1590473 + 4782969 z. -/
def route426 : Chain :=
  ⟨⟨200840338, 603979776⟩, 26, [], 26⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200840338 603979776 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 87875 (mod 262144): B = 202464658 (mod 603979776), clock 26, endpoint 4810007 + 14348907 z. -/
def route427 : Chain :=
  ⟨⟨202464658, 603979776⟩, 26, [], 26⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202464658 603979776 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 87890 (mod 262144): B = 202499218 (mod 603979776), clock 26, endpoint 14432483 + 43046721 z. -/
def route428 : Chain :=
  ⟨⟨202499218, 603979776⟩, 26, [], 26⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202499218 603979776 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 88355 (mod 262144): B = 203570578 (mod 603979776), clock 26, endpoint 537365 + 1594323 z. -/
def route429 : Chain :=
  ⟨⟨203570578, 603979776⟩, 26, [], 26⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203570578 603979776 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 89042 (mod 262144): B = 205153426 (mod 603979776), clock 26, endpoint 14621654 + 43046721 z. -/
def route430 : Chain :=
  ⟨⟨205153426, 603979776⟩, 26, [], 26⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205153426 603979776 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 89052 (mod 262144): B = 205176466 (mod 603979776), clock 26, endpoint 541604 + 1594323 z. -/
def route431 : Chain :=
  ⟨⟨205176466, 603979776⟩, 26, [], 26⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205176466 603979776 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 89113 (mod 262144): B = 205317010 (mod 603979776), clock 26, endpoint 1625924 + 4782969 z. -/
def route432 : Chain :=
  ⟨⟨205317010, 603979776⟩, 26, [], 26⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205317010 603979776 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 89170 (mod 262144): B = 205448338 (mod 603979776), clock 26, endpoint 4880891 + 14348907 z. -/
def route433 : Chain :=
  ⟨⟨205448338, 603979776⟩, 26, [], 26⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205448338 603979776 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 89368 (mod 262144): B = 205904530 (mod 603979776), clock 26, endpoint 14675186 + 43046721 z. -/
def route434 : Chain :=
  ⟨⟨205904530, 603979776⟩, 26, [], 26⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205904530 603979776 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 90269 (mod 262144): B = 207980434 (mod 603979776), clock 26, endpoint 4941047 + 14348907 z. -/
def route435 : Chain :=
  ⟨⟨207980434, 603979776⟩, 26, [], 26⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207980434 603979776 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 90288 (mod 262144): B = 208024210 (mod 603979776), clock 26, endpoint 14826260 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨208024210, 603979776⟩, 26, [], 26⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208024210 603979776 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 90386 (mod 262144): B = 208250002 (mod 603979776), clock 26, endpoint 14842352 + 43046721 z. -/
def route437 : Chain :=
  ⟨⟨208250002, 603979776⟩, 26, [], 26⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208250002 603979776 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 90590 (mod 262144): B = 208720018 (mod 603979776), clock 26, endpoint 133882652 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨208720018, 603979776⟩, 26, [], 26⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208720018 603979776 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 91070 (mod 262144): B = 209825938 (mod 603979776), clock 26, endpoint 14954672 + 43046721 z. -/
def route439 : Chain :=
  ⟨⟨209825938, 603979776⟩, 26, [], 26⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209825938 603979776 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 91290 (mod 262144): B = 210332818 (mod 603979776), clock 26, endpoint 14990798 + 43046721 z. -/
def route440 : Chain :=
  ⟨⟨210332818, 603979776⟩, 26, [], 26⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210332818 603979776 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 91331 (mod 262144): B = 210427282 (mod 603979776), clock 26, endpoint 4999178 + 14348907 z. -/
def route441 : Chain :=
  ⟨⟨210427282, 603979776⟩, 26, [], 26⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210427282 603979776 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 91478 (mod 262144): B = 210765970 (mod 603979776), clock 26, endpoint 5007224 + 14348907 z. -/
def route442 : Chain :=
  ⟨⟨210765970, 603979776⟩, 26, [], 26⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210765970 603979776 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 91614 (mod 262144): B = 211079314 (mod 603979776), clock 26, endpoint 45132005 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨211079314, 603979776⟩, 26, [], 26⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211079314 603979776 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 91864 (mod 262144): B = 211655314 (mod 603979776), clock 26, endpoint 15085055 + 43046721 z. -/
def route444 : Chain :=
  ⟨⟨211655314, 603979776⟩, 26, [], 26⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211655314 603979776 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 92186 (mod 262144): B = 212397202 (mod 603979776), clock 26, endpoint 15137930 + 43046721 z. -/
def route445 : Chain :=
  ⟨⟨212397202, 603979776⟩, 26, [], 26⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212397202 603979776 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 92346 (mod 262144): B = 212765842 (mod 603979776), clock 26, endpoint 5054735 + 14348907 z. -/
def route446 : Chain :=
  ⟨⟨212765842, 603979776⟩, 26, [], 26⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212765842 603979776 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 92536 (mod 262144): B = 213203602 (mod 603979776), clock 26, endpoint 15195404 + 43046721 z. -/
def route447 : Chain :=
  ⟨⟨213203602, 603979776⟩, 26, [], 26⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213203602 603979776 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 92560 (mod 262144): B = 213258898 (mod 603979776), clock 26, endpoint 15199346 + 43046721 z. -/
def route448 : Chain :=
  ⟨⟨213258898, 603979776⟩, 26, [], 26⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213258898 603979776 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 92646 (mod 262144): B = 213457042 (mod 603979776), clock 26, endpoint 15213467 + 43046721 z. -/
def route449 : Chain :=
  ⟨⟨213457042, 603979776⟩, 26, [], 26⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213457042 603979776 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 92761 (mod 262144): B = 213722002 (mod 603979776), clock 26, endpoint 5077451 + 14348907 z. -/
def route450 : Chain :=
  ⟨⟨213722002, 603979776⟩, 26, [], 26⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213722002 603979776 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 93083 (mod 262144): B = 214463890 (mod 603979776), clock 26, endpoint 566120 + 1594323 z. -/
def route451 : Chain :=
  ⟨⟨214463890, 603979776⟩, 26, [], 26⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214463890 603979776 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 93091 (mod 262144): B = 214482322 (mod 603979776), clock 26, endpoint 5095514 + 14348907 z. -/
def route452 : Chain :=
  ⟨⟨214482322, 603979776⟩, 26, [], 26⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214482322 603979776 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 93106 (mod 262144): B = 214516882 (mod 603979776), clock 26, endpoint 1698779 + 4782969 z. -/
def route453 : Chain :=
  ⟨⟨214516882, 603979776⟩, 26, [], 26⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214516882 603979776 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 93347 (mod 262144): B = 215072146 (mod 603979776), clock 26, endpoint 5109527 + 14348907 z. -/
def route454 : Chain :=
  ⟨⟨215072146, 603979776⟩, 26, [], 26⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215072146 603979776 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 93405 (mod 262144): B = 215205778 (mod 603979776), clock 26, endpoint 5112701 + 14348907 z. -/
def route455 : Chain :=
  ⟨⟨215205778, 603979776⟩, 26, [], 26⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215205778 603979776 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 93432 (mod 262144): B = 215267986 (mod 603979776), clock 26, endpoint 15342536 + 43046721 z. -/
def route456 : Chain :=
  ⟨⟨215267986, 603979776⟩, 26, [], 26⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215267986 603979776 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 93730 (mod 262144): B = 215954578 (mod 603979776), clock 26, endpoint 1710164 + 4782969 z. -/
def route457 : Chain :=
  ⟨⟨215954578, 603979776⟩, 26, [], 26⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215954578 603979776 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 93798 (mod 262144): B = 216111250 (mod 603979776), clock 26, endpoint 46207910 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨216111250, 603979776⟩, 26, [], 26⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216111250 603979776 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 94032 (mod 262144): B = 216650386 (mod 603979776), clock 26, endpoint 5147021 + 14348907 z. -/
def route459 : Chain :=
  ⟨⟨216650386, 603979776⟩, 26, [], 26⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216650386 603979776 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 94594 (mod 262144): B = 217945234 (mod 603979776), clock 26, endpoint 46600049 + 129140163 z. -/
def route460 : Chain :=
  ⟨⟨217945234, 603979776⟩, 26, [], 26⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217945234 603979776 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 94630 (mod 262144): B = 218028178 (mod 603979776), clock 26, endpoint 5179754 + 14348907 z. -/
def route461 : Chain :=
  ⟨⟨218028178, 603979776⟩, 26, [], 26⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218028178 603979776 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 94739 (mod 262144): B = 218279314 (mod 603979776), clock 26, endpoint 5185721 + 14348907 z. -/
def route462 : Chain :=
  ⟨⟨218279314, 603979776⟩, 26, [], 26⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218279314 603979776 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 94978 (mod 262144): B = 218829970 (mod 603979776), clock 26, endpoint 15596408 + 43046721 z. -/
def route463 : Chain :=
  ⟨⟨218829970, 603979776⟩, 26, [], 26⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218829970 603979776 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 95253 (mod 262144): B = 219463570 (mod 603979776), clock 26, endpoint 5213855 + 14348907 z. -/
def route464 : Chain :=
  ⟨⟨219463570, 603979776⟩, 26, [], 26⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219463570 603979776 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 95301 (mod 262144): B = 219574162 (mod 603979776), clock 26, endpoint 15649445 + 43046721 z. -/
def route465 : Chain :=
  ⟨⟨219574162, 603979776⟩, 26, [], 26⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219574162 603979776 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 95449 (mod 262144): B = 219915154 (mod 603979776), clock 26, endpoint 5224583 + 14348907 z. -/
def route466 : Chain :=
  ⟨⟨219915154, 603979776⟩, 26, [], 26⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219915154 603979776 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 95602 (mod 262144): B = 220267666 (mod 603979776), clock 26, endpoint 15698873 + 43046721 z. -/
def route467 : Chain :=
  ⟨⟨220267666, 603979776⟩, 26, [], 26⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220267666 603979776 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 95730 (mod 262144): B = 220562578 (mod 603979776), clock 26, endpoint 5239964 + 14348907 z. -/
def route468 : Chain :=
  ⟨⟨220562578, 603979776⟩, 26, [], 26⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220562578 603979776 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 95854 (mod 262144): B = 220848274 (mod 603979776), clock 26, endpoint 1748918 + 4782969 z. -/
def route469 : Chain :=
  ⟨⟨220848274, 603979776⟩, 26, [], 26⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220848274 603979776 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 96217 (mod 262144): B = 221684626 (mod 603979776), clock 26, endpoint 15799862 + 43046721 z. -/
def route470 : Chain :=
  ⟨⟨221684626, 603979776⟩, 26, [], 26⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221684626 603979776 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 96255 (mod 262144): B = 221772178 (mod 603979776), clock 26, endpoint 5268701 + 14348907 z. -/
def route471 : Chain :=
  ⟨⟨221772178, 603979776⟩, 26, [], 26⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221772178 603979776 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 96296 (mod 262144): B = 221866642 (mod 603979776), clock 26, endpoint 1756982 + 4782969 z. -/
def route472 : Chain :=
  ⟨⟨221866642, 603979776⟩, 26, [], 26⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221866642 603979776 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 96710 (mod 262144): B = 222820498 (mod 603979776), clock 26, endpoint 15880817 + 43046721 z. -/
def route473 : Chain :=
  ⟨⟨222820498, 603979776⟩, 26, [], 26⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222820498 603979776 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 96792 (mod 262144): B = 223009426 (mod 603979776), clock 26, endpoint 5298095 + 14348907 z. -/
def route474 : Chain :=
  ⟨⟨223009426, 603979776⟩, 26, [], 26⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223009426 603979776 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 96848 (mod 262144): B = 223138450 (mod 603979776), clock 26, endpoint 15903479 + 43046721 z. -/
def route475 : Chain :=
  ⟨⟨223138450, 603979776⟩, 26, [], 26⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223138450 603979776 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 96882 (mod 262144): B = 223216786 (mod 603979776), clock 26, endpoint 1767674 + 4782969 z. -/
def route476 : Chain :=
  ⟨⟨223216786, 603979776⟩, 26, [], 26⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223216786 603979776 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 97123 (mod 262144): B = 223772050 (mod 603979776), clock 26, endpoint 47845910 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨223772050, 603979776⟩, 26, [], 26⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223772050 603979776 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 97178 (mod 262144): B = 223898770 (mod 603979776), clock 26, endpoint 15957668 + 43046721 z. -/
def route478 : Chain :=
  ⟨⟨223898770, 603979776⟩, 26, [], 26⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223898770 603979776 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 97257 (mod 262144): B = 224080786 (mod 603979776), clock 26, endpoint 5323547 + 14348907 z. -/
def route479 : Chain :=
  ⟨⟨224080786, 603979776⟩, 26, [], 26⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224080786 603979776 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 97544 (mod 262144): B = 224742034 (mod 603979776), clock 26, endpoint 16017770 + 43046721 z. -/
def route480 : Chain :=
  ⟨⟨224742034, 603979776⟩, 26, [], 26⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224742034 603979776 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 97575 (mod 262144): B = 224813458 (mod 603979776), clock 26, endpoint 1780319 + 4782969 z. -/
def route481 : Chain :=
  ⟨⟨224813458, 603979776⟩, 26, [], 26⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224813458 603979776 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 97630 (mod 262144): B = 224940178 (mod 603979776), clock 26, endpoint 16031891 + 43046721 z. -/
def route482 : Chain :=
  ⟨⟨224940178, 603979776⟩, 26, [], 26⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224940178 603979776 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 97850 (mod 262144): B = 225447058 (mod 603979776), clock 26, endpoint 16068017 + 43046721 z. -/
def route483 : Chain :=
  ⟨⟨225447058, 603979776⟩, 26, [], 26⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 225447058 603979776 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 98127 (mod 262144): B = 226085266 (mod 603979776), clock 26, endpoint 1790390 + 4782969 z. -/
def route484 : Chain :=
  ⟨⟨226085266, 603979776⟩, 26, [], 26⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226085266 603979776 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 98424 (mod 262144): B = 226769554 (mod 603979776), clock 26, endpoint 16162274 + 43046721 z. -/
def route485 : Chain :=
  ⟨⟨226769554, 603979776⟩, 26, [], 26⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226769554 603979776 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 98531 (mod 262144): B = 227016082 (mod 603979776), clock 26, endpoint 1797761 + 4782969 z. -/
def route486 : Chain :=
  ⟨⟨227016082, 603979776⟩, 26, [], 26⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227016082 603979776 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 98746 (mod 262144): B = 227511442 (mod 603979776), clock 26, endpoint 16215149 + 43046721 z. -/
def route487 : Chain :=
  ⟨⟨227511442, 603979776⟩, 26, [], 26⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227511442 603979776 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 98751 (mod 262144): B = 227522962 (mod 603979776), clock 26, endpoint 1801775 + 4782969 z. -/
def route488 : Chain :=
  ⟨⟨227522962, 603979776⟩, 26, [], 26⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227522962 603979776 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 98979 (mod 262144): B = 228048274 (mod 603979776), clock 26, endpoint 5417804 + 14348907 z. -/
def route489 : Chain :=
  ⟨⟨228048274, 603979776⟩, 26, [], 26⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228048274 603979776 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 99313 (mod 262144): B = 228817810 (mod 603979776), clock 26, endpoint 604010 + 1594323 z. -/
def route490 : Chain :=
  ⟨⟨228817810, 603979776⟩, 26, [], 26⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228817810 603979776 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 99374 (mod 262144): B = 228958354 (mod 603979776), clock 26, endpoint 1813142 + 4782969 z. -/
def route491 : Chain :=
  ⟨⟨228958354, 603979776⟩, 26, [], 26⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228958354 603979776 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 99688 (mod 262144): B = 229681810 (mod 603979776), clock 26, endpoint 5456612 + 14348907 z. -/
def route492 : Chain :=
  ⟨⟨229681810, 603979776⟩, 26, [], 26⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229681810 603979776 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 99944 (mod 262144): B = 230271634 (mod 603979776), clock 26, endpoint 5470625 + 14348907 z. -/
def route493 : Chain :=
  ⟨⟨230271634, 603979776⟩, 26, [], 26⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230271634 603979776 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 100110 (mod 262144): B = 230654098 (mod 603979776), clock 26, endpoint 147952190 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨230654098, 603979776⟩, 26, [], 26⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230654098 603979776 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 100657 (mod 262144): B = 231914386 (mod 603979776), clock 26, endpoint 1836551 + 4782969 z. -/
def route495 : Chain :=
  ⟨⟨231914386, 603979776⟩, 26, [], 26⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231914386 603979776 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 100934 (mod 262144): B = 232552594 (mod 603979776), clock 26, endpoint 5524814 + 14348907 z. -/
def route496 : Chain :=
  ⟨⟨232552594, 603979776⟩, 26, [], 26⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232552594 603979776 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 101246 (mod 262144): B = 233271442 (mod 603979776), clock 26, endpoint 16625675 + 43046721 z. -/
def route497 : Chain :=
  ⟨⟨233271442, 603979776⟩, 26, [], 26⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233271442 603979776 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 101390 (mod 262144): B = 233603218 (mod 603979776), clock 26, endpoint 1849925 + 4782969 z. -/
def route498 : Chain :=
  ⟨⟨233603218, 603979776⟩, 26, [], 26⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233603218 603979776 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 101922 (mod 262144): B = 234828946 (mod 603979776), clock 26, endpoint 5578895 + 14348907 z. -/
def route499 : Chain :=
  ⟨⟨234828946, 603979776⟩, 26, [], 26⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234828946 603979776 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 102489 (mod 262144): B = 236135314 (mod 603979776), clock 26, endpoint 1869977 + 4782969 z. -/
def route500 : Chain :=
  ⟨⟨236135314, 603979776⟩, 26, [], 26⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236135314 603979776 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 102858 (mod 262144): B = 236985490 (mod 603979776), clock 26, endpoint 16890383 + 43046721 z. -/
def route501 : Chain :=
  ⟨⟨236985490, 603979776⟩, 26, [], 26⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236985490 603979776 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 103059 (mod 262144): B = 237448594 (mod 603979776), clock 26, endpoint 5641130 + 14348907 z. -/
def route502 : Chain :=
  ⟨⟨237448594, 603979776⟩, 26, [], 26⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237448594 603979776 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 103112 (mod 262144): B = 237570706 (mod 603979776), clock 26, endpoint 1881344 + 4782969 z. -/
def route503 : Chain :=
  ⟨⟨237570706, 603979776⟩, 26, [], 26⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237570706 603979776 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 103267 (mod 262144): B = 237927826 (mod 603979776), clock 26, endpoint 5652515 + 14348907 z. -/
def route504 : Chain :=
  ⟨⟨237927826, 603979776⟩, 26, [], 26⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237927826 603979776 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 103589 (mod 262144): B = 238669714 (mod 603979776), clock 26, endpoint 1890047 + 4782969 z. -/
def route505 : Chain :=
  ⟨⟨238669714, 603979776⟩, 26, [], 26⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238669714 603979776 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 103682 (mod 262144): B = 238883986 (mod 603979776), clock 26, endpoint 5675231 + 14348907 z. -/
def route506 : Chain :=
  ⟨⟨238883986, 603979776⟩, 26, [], 26⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238883986 603979776 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 103717 (mod 262144): B = 238964626 (mod 603979776), clock 26, endpoint 5677148 + 14348907 z. -/
def route507 : Chain :=
  ⟨⟨238964626, 603979776⟩, 26, [], 26⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238964626 603979776 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 103738 (mod 262144): B = 239013010 (mod 603979776), clock 26, endpoint 17034887 + 43046721 z. -/
def route508 : Chain :=
  ⟨⟨239013010, 603979776⟩, 26, [], 26⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239013010 603979776 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 103939 (mod 262144): B = 239476114 (mod 603979776), clock 26, endpoint 51203684 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨239476114, 603979776⟩, 26, [], 26⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239476114 603979776 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 104102 (mod 262144): B = 239851666 (mod 603979776), clock 26, endpoint 1899407 + 4782969 z. -/
def route510 : Chain :=
  ⟨⟨239851666, 603979776⟩, 26, [], 26⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239851666 603979776 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 104598 (mod 262144): B = 240994450 (mod 603979776), clock 26, endpoint 5725370 + 14348907 z. -/
def route511 : Chain :=
  ⟨⟨240994450, 603979776⟩, 26, [], 26⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240994450 603979776 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 104654 (mod 262144): B = 241123474 (mod 603979776), clock 26, endpoint 17185304 + 43046721 z. -/
def route512 : Chain :=
  ⟨⟨241123474, 603979776⟩, 26, [], 26⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241123474 603979776 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 104782 (mod 262144): B = 241418386 (mod 603979776), clock 26, endpoint 5735441 + 14348907 z. -/
def route513 : Chain :=
  ⟨⟨241418386, 603979776⟩, 26, [], 26⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241418386 603979776 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 104835 (mod 262144): B = 241540498 (mod 603979776), clock 26, endpoint 1912781 + 4782969 z. -/
def route514 : Chain :=
  ⟨⟨241540498, 603979776⟩, 26, [], 26⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241540498 603979776 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 105074 (mod 262144): B = 242091154 (mod 603979776), clock 26, endpoint 5751425 + 14348907 z. -/
def route515 : Chain :=
  ⟨⟨242091154, 603979776⟩, 26, [], 26⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242091154 603979776 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 105310 (mod 262144): B = 242634898 (mod 603979776), clock 26, endpoint 17293025 + 43046721 z. -/
def route516 : Chain :=
  ⟨⟨242634898, 603979776⟩, 26, [], 26⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242634898 603979776 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 105603 (mod 262144): B = 243309970 (mod 603979776), clock 26, endpoint 1926794 + 4782969 z. -/
def route517 : Chain :=
  ⟨⟨243309970, 603979776⟩, 26, [], 26⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243309970 603979776 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 105747 (mod 262144): B = 243641746 (mod 603979776), clock 26, endpoint 5788262 + 14348907 z. -/
def route518 : Chain :=
  ⟨⟨243641746, 603979776⟩, 26, [], 26⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243641746 603979776 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 105766 (mod 262144): B = 243685522 (mod 603979776), clock 26, endpoint 17367905 + 43046721 z. -/
def route519 : Chain :=
  ⟨⟨243685522, 603979776⟩, 26, [], 26⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243685522 603979776 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 105862 (mod 262144): B = 243906706 (mod 603979776), clock 26, endpoint 52151006 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨243906706, 603979776⟩, 26, [], 26⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243906706 603979776 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 106394 (mod 262144): B = 245132434 (mod 603979776), clock 26, endpoint 5823677 + 14348907 z. -/
def route521 : Chain :=
  ⟨⟨245132434, 603979776⟩, 26, [], 26⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245132434 603979776 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 106467 (mod 262144): B = 245300626 (mod 603979776), clock 26, endpoint 5827673 + 14348907 z. -/
def route522 : Chain :=
  ⟨⟨245300626, 603979776⟩, 26, [], 26⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245300626 603979776 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 106704 (mod 262144): B = 245846674 (mod 603979776), clock 26, endpoint 1946882 + 4782969 z. -/
def route523 : Chain :=
  ⟨⟨245846674, 603979776⟩, 26, [], 26⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245846674 603979776 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 106822 (mod 262144): B = 246118546 (mod 603979776), clock 26, endpoint 5847104 + 14348907 z. -/
def route524 : Chain :=
  ⟨⟨246118546, 603979776⟩, 26, [], 26⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246118546 603979776 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 106863 (mod 262144): B = 246213010 (mod 603979776), clock 26, endpoint 649928 + 1594323 z. -/
def route525 : Chain :=
  ⟨⟨246213010, 603979776⟩, 26, [], 26⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246213010 603979776 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 106943 (mod 262144): B = 246397330 (mod 603979776), clock 26, endpoint 5853728 + 14348907 z. -/
def route526 : Chain :=
  ⟨⟨246397330, 603979776⟩, 26, [], 26⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246397330 603979776 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 107219 (mod 262144): B = 247033234 (mod 603979776), clock 26, endpoint 17606504 + 43046721 z. -/
def route527 : Chain :=
  ⟨⟨247033234, 603979776⟩, 26, [], 26⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247033234 603979776 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 107327 (mod 262144): B = 247282066 (mod 603979776), clock 26, endpoint 1958249 + 4782969 z. -/
def route528 : Chain :=
  ⟨⟨247282066, 603979776⟩, 26, [], 26⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247282066 603979776 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 107455 (mod 262144): B = 247576978 (mod 603979776), clock 26, endpoint 5881754 + 14348907 z. -/
def route529 : Chain :=
  ⟨⟨247576978, 603979776⟩, 26, [], 26⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247576978 603979776 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 107566 (mod 262144): B = 247832722 (mod 603979776), clock 26, endpoint 5887829 + 14348907 z. -/
def route530 : Chain :=
  ⟨⟨247832722, 603979776⟩, 26, [], 26⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247832722 603979776 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 107640 (mod 262144): B = 248003218 (mod 603979776), clock 26, endpoint 5891879 + 14348907 z. -/
def route531 : Chain :=
  ⟨⟨248003218, 603979776⟩, 26, [], 26⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248003218 603979776 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 107779 (mod 262144): B = 248323474 (mod 603979776), clock 26, endpoint 655499 + 1594323 z. -/
def route532 : Chain :=
  ⟨⟨248323474, 603979776⟩, 26, [], 26⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248323474 603979776 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 107806 (mod 262144): B = 248385682 (mod 603979776), clock 26, endpoint 17702894 + 43046721 z. -/
def route533 : Chain :=
  ⟨⟨248385682, 603979776⟩, 26, [], 26⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248385682 603979776 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 108502 (mod 262144): B = 249989266 (mod 603979776), clock 26, endpoint 17817185 + 43046721 z. -/
def route534 : Chain :=
  ⟨⟨249989266, 603979776⟩, 26, [], 26⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249989266 603979776 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 108816 (mod 262144): B = 250712722 (mod 603979776), clock 26, endpoint 17868746 + 43046721 z. -/
def route535 : Chain :=
  ⟨⟨250712722, 603979776⟩, 26, [], 26⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250712722 603979776 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 109355 (mod 262144): B = 251954578 (mod 603979776), clock 26, endpoint 665084 + 1594323 z. -/
def route536 : Chain :=
  ⟨⟨251954578, 603979776⟩, 26, [], 26⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251954578 603979776 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 109636 (mod 262144): B = 252602002 (mod 603979776), clock 26, endpoint 2000378 + 4782969 z. -/
def route537 : Chain :=
  ⟨⟨252602002, 603979776⟩, 26, [], 26⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252602002 603979776 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 109912 (mod 262144): B = 253237906 (mod 603979776), clock 26, endpoint 6016241 + 14348907 z. -/
def route538 : Chain :=
  ⟨⟨253237906, 603979776⟩, 26, [], 26⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253237906 603979776 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 110002 (mod 262144): B = 253445266 (mod 603979776), clock 26, endpoint 2007056 + 4782969 z. -/
def route539 : Chain :=
  ⟨⟨253445266, 603979776⟩, 26, [], 26⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253445266 603979776 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 110066 (mod 262144): B = 253592722 (mod 603979776), clock 26, endpoint 18074009 + 43046721 z. -/
def route540 : Chain :=
  ⟨⟨253592722, 603979776⟩, 26, [], 26⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253592722 603979776 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 110536 (mod 262144): B = 254675602 (mod 603979776), clock 26, endpoint 54453566 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨254675602, 603979776⟩, 26, [], 26⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254675602 603979776 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 110624 (mod 262144): B = 254878354 (mod 603979776), clock 26, endpoint 2018405 + 4782969 z. -/
def route542 : Chain :=
  ⟨⟨254878354, 603979776⟩, 26, [], 26⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254878354 603979776 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 110627 (mod 262144): B = 254885266 (mod 603979776), clock 26, endpoint 18166133 + 43046721 z. -/
def route543 : Chain :=
  ⟨⟨254885266, 603979776⟩, 26, [], 26⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254885266 603979776 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 110681 (mod 262144): B = 255009682 (mod 603979776), clock 26, endpoint 6058334 + 14348907 z. -/
def route544 : Chain :=
  ⟨⟨255009682, 603979776⟩, 26, [], 26⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255009682 603979776 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 110783 (mod 262144): B = 255244690 (mod 603979776), clock 26, endpoint 673769 + 1594323 z. -/
def route545 : Chain :=
  ⟨⟨255244690, 603979776⟩, 26, [], 26⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255244690 603979776 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 110920 (mod 262144): B = 255560338 (mod 603979776), clock 26, endpoint 18214247 + 43046721 z. -/
def route546 : Chain :=
  ⟨⟨255560338, 603979776⟩, 26, [], 26⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255560338 603979776 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 110975 (mod 262144): B = 255687058 (mod 603979776), clock 26, endpoint 6074426 + 14348907 z. -/
def route547 : Chain :=
  ⟨⟨255687058, 603979776⟩, 26, [], 26⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255687058 603979776 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 111080 (mod 262144): B = 255928978 (mod 603979776), clock 26, endpoint 18240518 + 43046721 z. -/
def route548 : Chain :=
  ⟨⟨255928978, 603979776⟩, 26, [], 26⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255928978 603979776 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 111503 (mod 262144): B = 256903570 (mod 603979776), clock 26, endpoint 2034443 + 4782969 z. -/
def route549 : Chain :=
  ⟨⟨256903570, 603979776⟩, 26, [], 26⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256903570 603979776 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 112661 (mod 262144): B = 259571602 (mod 603979776), clock 26, endpoint 6166712 + 14348907 z. -/
def route550 : Chain :=
  ⟨⟨259571602, 603979776⟩, 26, [], 26⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259571602 603979776 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 112930 (mod 262144): B = 260191378 (mod 603979776), clock 26, endpoint 6181436 + 14348907 z. -/
def route551 : Chain :=
  ⟨⟨260191378, 603979776⟩, 26, [], 26⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260191378 603979776 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 112954 (mod 262144): B = 260246674 (mod 603979776), clock 26, endpoint 6182750 + 14348907 z. -/
def route552 : Chain :=
  ⟨⟨260246674, 603979776⟩, 26, [], 26⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260246674 603979776 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 113154 (mod 262144): B = 260707474 (mod 603979776), clock 26, endpoint 2064566 + 4782969 z. -/
def route553 : Chain :=
  ⟨⟨260707474, 603979776⟩, 26, [], 26⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260707474 603979776 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 113410 (mod 262144): B = 261297298 (mod 603979776), clock 26, endpoint 2069237 + 4782969 z. -/
def route554 : Chain :=
  ⟨⟨261297298, 603979776⟩, 26, [], 26⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261297298 603979776 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 113413 (mod 262144): B = 261304210 (mod 603979776), clock 26, endpoint 18623621 + 43046721 z. -/
def route555 : Chain :=
  ⟨⟨261304210, 603979776⟩, 26, [], 26⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261304210 603979776 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 113712 (mod 262144): B = 261993106 (mod 603979776), clock 26, endpoint 6224240 + 14348907 z. -/
def route556 : Chain :=
  ⟨⟨261993106, 603979776⟩, 26, [], 26⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261993106 603979776 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 113777 (mod 262144): B = 262142866 (mod 603979776), clock 26, endpoint 2075933 + 4782969 z. -/
def route557 : Chain :=
  ⟨⟨262142866, 603979776⟩, 26, [], 26⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262142866 603979776 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 113816 (mod 262144): B = 262232722 (mod 603979776), clock 26, endpoint 18689798 + 43046721 z. -/
def route558 : Chain :=
  ⟨⟨262232722, 603979776⟩, 26, [], 26⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262232722 603979776 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 114130 (mod 262144): B = 262956178 (mod 603979776), clock 26, endpoint 18741359 + 43046721 z. -/
def route559 : Chain :=
  ⟨⟨262956178, 603979776⟩, 26, [], 26⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262956178 603979776 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 114518 (mod 262144): B = 263850130 (mod 603979776), clock 26, endpoint 6268358 + 14348907 z. -/
def route560 : Chain :=
  ⟨⟨263850130, 603979776⟩, 26, [], 26⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263850130 603979776 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 114934 (mod 262144): B = 264808594 (mod 603979776), clock 26, endpoint 56620154 + 129140163 z. -/
def route561 : Chain :=
  ⟨⟨264808594, 603979776⟩, 26, [], 26⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264808594 603979776 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 115107 (mod 262144): B = 265207186 (mod 603979776), clock 26, endpoint 18901793 + 43046721 z. -/
def route562 : Chain :=
  ⟨⟨265207186, 603979776⟩, 26, [], 26⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265207186 603979776 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 115673 (mod 262144): B = 266511250 (mod 603979776), clock 26, endpoint 18994736 + 43046721 z. -/
def route563 : Chain :=
  ⟨⟨266511250, 603979776⟩, 26, [], 26⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266511250 603979776 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 115804 (mod 262144): B = 266813074 (mod 603979776), clock 26, endpoint 704306 + 1594323 z. -/
def route564 : Chain :=
  ⟨⟨266813074, 603979776⟩, 26, [], 26⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266813074 603979776 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 115976 (mod 262144): B = 267209362 (mod 603979776), clock 26, endpoint 2116055 + 4782969 z. -/
def route565 : Chain :=
  ⟨⟨267209362, 603979776⟩, 26, [], 26⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267209362 603979776 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 116179 (mod 262144): B = 267677074 (mod 603979776), clock 26, endpoint 6359276 + 14348907 z. -/
def route566 : Chain :=
  ⟨⟨267677074, 603979776⟩, 26, [], 26⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267677074 603979776 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 116382 (mod 262144): B = 268144786 (mod 603979776), clock 26, endpoint 172000442 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨268144786, 603979776⟩, 26, [], 26⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268144786 603979776 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 116394 (mod 262144): B = 268172434 (mod 603979776), clock 26, endpoint 19113131 + 43046721 z. -/
def route568 : Chain :=
  ⟨⟨268172434, 603979776⟩, 26, [], 26⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268172434 603979776 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 116528 (mod 262144): B = 268481170 (mod 603979776), clock 26, endpoint 19135136 + 43046721 z. -/
def route569 : Chain :=
  ⟨⟨268481170, 603979776⟩, 26, [], 26⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268481170 603979776 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 117955 (mod 262144): B = 271768978 (mod 603979776), clock 26, endpoint 2152163 + 4782969 z. -/
def route570 : Chain :=
  ⟨⟨271768978, 603979776⟩, 26, [], 26⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271768978 603979776 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 118194 (mod 262144): B = 272319634 (mod 603979776), clock 26, endpoint 6469571 + 14348907 z. -/
def route571 : Chain :=
  ⟨⟨272319634, 603979776⟩, 26, [], 26⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272319634 603979776 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 118293 (mod 262144): B = 272547730 (mod 603979776), clock 26, endpoint 6474989 + 14348907 z. -/
def route572 : Chain :=
  ⟨⟨272547730, 603979776⟩, 26, [], 26⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272547730 603979776 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 118430 (mod 262144): B = 272863378 (mod 603979776), clock 26, endpoint 19447463 + 43046721 z. -/
def route573 : Chain :=
  ⟨⟨272863378, 603979776⟩, 26, [], 26⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272863378 603979776 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 118468 (mod 262144): B = 272950930 (mod 603979776), clock 26, endpoint 2161523 + 4782969 z. -/
def route574 : Chain :=
  ⟨⟨272950930, 603979776⟩, 26, [], 26⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272950930 603979776 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 118965 (mod 262144): B = 274096018 (mod 603979776), clock 26, endpoint 6511772 + 14348907 z. -/
def route575 : Chain :=
  ⟨⟨274096018, 603979776⟩, 26, [], 26⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274096018 603979776 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 119026 (mod 262144): B = 274236562 (mod 603979776), clock 26, endpoint 6515111 + 14348907 z. -/
def route576 : Chain :=
  ⟨⟨274236562, 603979776⟩, 26, [], 26⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274236562 603979776 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 119091 (mod 262144): B = 274386322 (mod 603979776), clock 26, endpoint 2172890 + 4782969 z. -/
def route577 : Chain :=
  ⟨⟨274386322, 603979776⟩, 26, [], 26⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274386322 603979776 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 119331 (mod 262144): B = 274939282 (mod 603979776), clock 26, endpoint 6531806 + 14348907 z. -/
def route578 : Chain :=
  ⟨⟨274939282, 603979776⟩, 26, [], 26⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274939282 603979776 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 119360 (mod 262144): B = 275006098 (mod 603979776), clock 26, endpoint 725933 + 1594323 z. -/
def route579 : Chain :=
  ⟨⟨275006098, 603979776⟩, 26, [], 26⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275006098 603979776 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 119624 (mod 262144): B = 275614354 (mod 603979776), clock 26, endpoint 6547844 + 14348907 z. -/
def route580 : Chain :=
  ⟨⟨275614354, 603979776⟩, 26, [], 26⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275614354 603979776 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 119832 (mod 262144): B = 276093586 (mod 603979776), clock 26, endpoint 6559229 + 14348907 z. -/
def route581 : Chain :=
  ⟨⟨276093586, 603979776⟩, 26, [], 26⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276093586 603979776 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 119942 (mod 262144): B = 276347026 (mod 603979776), clock 26, endpoint 6565250 + 14348907 z. -/
def route582 : Chain :=
  ⟨⟨276347026, 603979776⟩, 26, [], 26⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276347026 603979776 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 120174 (mod 262144): B = 276881554 (mod 603979776), clock 26, endpoint 59201543 + 129140163 z. -/
def route583 : Chain :=
  ⟨⟨276881554, 603979776⟩, 26, [], 26⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276881554 603979776 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 120248 (mod 262144): B = 277052050 (mod 603979776), clock 26, endpoint 59237993 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨277052050, 603979776⟩, 26, [], 26⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277052050 603979776 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 120272 (mod 262144): B = 277107346 (mod 603979776), clock 26, endpoint 6583313 + 14348907 z. -/
def route585 : Chain :=
  ⟨⟨277107346, 603979776⟩, 26, [], 26⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277107346 603979776 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 120630 (mod 262144): B = 277932178 (mod 603979776), clock 26, endpoint 2200970 + 4782969 z. -/
def route586 : Chain :=
  ⟨⟨277932178, 603979776⟩, 26, [], 26⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277932178 603979776 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 120675 (mod 262144): B = 278035858 (mod 603979776), clock 26, endpoint 6605372 + 14348907 z. -/
def route587 : Chain :=
  ⟨⟨278035858, 603979776⟩, 26, [], 26⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278035858 603979776 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 120723 (mod 262144): B = 278146450 (mod 603979776), clock 26, endpoint 6608000 + 14348907 z. -/
def route588 : Chain :=
  ⟨⟨278146450, 603979776⟩, 26, [], 26⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278146450 603979776 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 121078 (mod 262144): B = 278964370 (mod 603979776), clock 26, endpoint 6627431 + 14348907 z. -/
def route589 : Chain :=
  ⟨⟨278964370, 603979776⟩, 26, [], 26⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278964370 603979776 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 121290 (mod 262144): B = 279452818 (mod 603979776), clock 26, endpoint 2213012 + 4782969 z. -/
def route590 : Chain :=
  ⟨⟨279452818, 603979776⟩, 26, [], 26⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279452818 603979776 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 121488 (mod 262144): B = 279909010 (mod 603979776), clock 26, endpoint 19949618 + 43046721 z. -/
def route591 : Chain :=
  ⟨⟨279909010, 603979776⟩, 26, [], 26⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279909010 603979776 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 121602 (mod 262144): B = 280171666 (mod 603979776), clock 26, endpoint 6656114 + 14348907 z. -/
def route592 : Chain :=
  ⟨⟨280171666, 603979776⟩, 26, [], 26⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280171666 603979776 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 121689 (mod 262144): B = 280372114 (mod 603979776), clock 26, endpoint 6660875 + 14348907 z. -/
def route593 : Chain :=
  ⟨⟨280372114, 603979776⟩, 26, [], 26⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280372114 603979776 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 121842 (mod 262144): B = 280724626 (mod 603979776), clock 26, endpoint 20007749 + 43046721 z. -/
def route594 : Chain :=
  ⟨⟨280724626, 603979776⟩, 26, [], 26⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280724626 603979776 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 122006 (mod 262144): B = 281102482 (mod 603979776), clock 26, endpoint 6678227 + 14348907 z. -/
def route595 : Chain :=
  ⟨⟨281102482, 603979776⟩, 26, [], 26⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281102482 603979776 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 122499 (mod 262144): B = 282238354 (mod 603979776), clock 26, endpoint 2235071 + 4782969 z. -/
def route596 : Chain :=
  ⟨⟨282238354, 603979776⟩, 26, [], 26⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282238354 603979776 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 123452 (mod 262144): B = 284434066 (mod 603979776), clock 26, endpoint 2252459 + 4782969 z. -/
def route597 : Chain :=
  ⟨⟨284434066, 603979776⟩, 26, [], 26⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284434066 603979776 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 123454 (mod 262144): B = 284438674 (mod 603979776), clock 26, endpoint 20272457 + 43046721 z. -/
def route598 : Chain :=
  ⟨⟨284438674, 603979776⟩, 26, [], 26⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284438674 603979776 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 123582 (mod 262144): B = 284733586 (mod 603979776), clock 26, endpoint 6764492 + 14348907 z. -/
def route599 : Chain :=
  ⟨⟨284733586, 603979776⟩, 26, [], 26⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284733586 603979776 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 123614 (mod 262144): B = 284807314 (mod 603979776), clock 26, endpoint 182688554 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨284807314, 603979776⟩, 26, [], 26⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284807314 603979776 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 124014 (mod 262144): B = 285728914 (mod 603979776), clock 26, endpoint 754238 + 1594323 z. -/
def route601 : Chain :=
  ⟨⟨285728914, 603979776⟩, 26, [], 26⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285728914 603979776 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 124334 (mod 262144): B = 286466194 (mod 603979776), clock 26, endpoint 20416961 + 43046721 z. -/
def route602 : Chain :=
  ⟨⟨286466194, 603979776⟩, 26, [], 26⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286466194 603979776 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 125562 (mod 262144): B = 289295506 (mod 603979776), clock 26, endpoint 61855832 + 129140163 z. -/
def route603 : Chain :=
  ⟨⟨289295506, 603979776⟩, 26, [], 26⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289295506 603979776 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 125586 (mod 262144): B = 289350802 (mod 603979776), clock 26, endpoint 6874184 + 14348907 z. -/
def route604 : Chain :=
  ⟨⟨289350802, 603979776⟩, 26, [], 26⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289350802 603979776 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 125614 (mod 262144): B = 289415314 (mod 603979776), clock 26, endpoint 2291906 + 4782969 z. -/
def route605 : Chain :=
  ⟨⟨289415314, 603979776⟩, 26, [], 26⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289415314 603979776 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 126392 (mod 262144): B = 291207826 (mod 603979776), clock 26, endpoint 6918302 + 14348907 z. -/
def route606 : Chain :=
  ⟨⟨291207826, 603979776⟩, 26, [], 26⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291207826 603979776 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 126530 (mod 262144): B = 291525778 (mod 603979776), clock 26, endpoint 2308619 + 4782969 z. -/
def route607 : Chain :=
  ⟨⟨291525778, 603979776⟩, 26, [], 26⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291525778 603979776 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 127174 (mod 262144): B = 293009554 (mod 603979776), clock 26, endpoint 6961106 + 14348907 z. -/
def route608 : Chain :=
  ⟨⟨293009554, 603979776⟩, 26, [], 26⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293009554 603979776 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 127248 (mod 262144): B = 293180050 (mod 603979776), clock 26, endpoint 62686406 + 129140163 z. -/
def route609 : Chain :=
  ⟨⟨293180050, 603979776⟩, 26, [], 26⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293180050 603979776 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 127320 (mod 262144): B = 293345938 (mod 603979776), clock 26, endpoint 6969098 + 14348907 z. -/
def route610 : Chain :=
  ⟨⟨293345938, 603979776⟩, 26, [], 26⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293345938 603979776 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 127333 (mod 262144): B = 293375890 (mod 603979776), clock 26, endpoint 6969809 + 14348907 z. -/
def route611 : Chain :=
  ⟨⟨293375890, 603979776⟩, 26, [], 26⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293375890 603979776 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 128262 (mod 262144): B = 295516306 (mod 603979776), clock 26, endpoint 63185933 + 129140163 z. -/
def route612 : Chain :=
  ⟨⟨295516306, 603979776⟩, 26, [], 26⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295516306 603979776 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 128822 (mod 262144): B = 296806546 (mod 603979776), clock 26, endpoint 7051313 + 14348907 z. -/
def route613 : Chain :=
  ⟨⟨296806546, 603979776⟩, 26, [], 26⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296806546 603979776 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 129059 (mod 262144): B = 297352594 (mod 603979776), clock 26, endpoint 2354762 + 4782969 z. -/
def route614 : Chain :=
  ⟨⟨297352594, 603979776⟩, 26, [], 26⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297352594 603979776 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 129096 (mod 262144): B = 297437842 (mod 603979776), clock 26, endpoint 2355437 + 4782969 z. -/
def route615 : Chain :=
  ⟨⟨297437842, 603979776⟩, 26, [], 26⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297437842 603979776 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 129299 (mod 262144): B = 297905554 (mod 603979776), clock 26, endpoint 7077422 + 14348907 z. -/
def route616 : Chain :=
  ⟨⟨297905554, 603979776⟩, 26, [], 26⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297905554 603979776 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 129301 (mod 262144): B = 297910162 (mod 603979776), clock 26, endpoint 21232592 + 43046721 z. -/
def route617 : Chain :=
  ⟨⟨297910162, 603979776⟩, 26, [], 26⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297910162 603979776 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 129352 (mod 262144): B = 298027666 (mod 603979776), clock 26, endpoint 2360108 + 4782969 z. -/
def route618 : Chain :=
  ⟨⟨298027666, 603979776⟩, 26, [], 26⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298027666 603979776 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 129681 (mod 262144): B = 298785682 (mod 603979776), clock 26, endpoint 2366111 + 4782969 z. -/
def route619 : Chain :=
  ⟨⟨298785682, 603979776⟩, 26, [], 26⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298785682 603979776 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 130691 (mod 262144): B = 301112722 (mod 603979776), clock 26, endpoint 7153616 + 14348907 z. -/
def route620 : Chain :=
  ⟨⟨301112722, 603979776⟩, 26, [], 26⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301112722 603979776 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 130723 (mod 262144): B = 301186450 (mod 603979776), clock 26, endpoint 21466100 + 43046721 z. -/
def route621 : Chain :=
  ⟨⟨301186450, 603979776⟩, 26, [], 26⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301186450 603979776 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 131168 (mod 262144): B = 302211730 (mod 603979776), clock 26, endpoint 7179725 + 14348907 z. -/
def route622 : Chain :=
  ⟨⟨302211730, 603979776⟩, 26, [], 26⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302211730 603979776 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 131590 (mod 262144): B = 303184018 (mod 603979776), clock 26, endpoint 21608471 + 43046721 z. -/
def route623 : Chain :=
  ⟨⟨303184018, 603979776⟩, 26, [], 26⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303184018 603979776 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 131644 (mod 262144): B = 303308434 (mod 603979776), clock 26, endpoint 7205780 + 14348907 z. -/
def route624 : Chain :=
  ⟨⟨303308434, 603979776⟩, 26, [], 26⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303308434 603979776 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 131698 (mod 262144): B = 303432850 (mod 603979776), clock 26, endpoint 2402912 + 4782969 z. -/
def route625 : Chain :=
  ⟨⟨303432850, 603979776⟩, 26, [], 26⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303432850 603979776 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 131706 (mod 262144): B = 303451282 (mod 603979776), clock 26, endpoint 7209173 + 14348907 z. -/
def route626 : Chain :=
  ⟨⟨303451282, 603979776⟩, 26, [], 26⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303451282 603979776 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 131792 (mod 262144): B = 303649426 (mod 603979776), clock 26, endpoint 64924922 + 129140163 z. -/
def route627 : Chain :=
  ⟨⟨303649426, 603979776⟩, 26, [], 26⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303649426 603979776 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 131843 (mod 262144): B = 303766930 (mod 603979776), clock 26, endpoint 2405558 + 4782969 z. -/
def route628 : Chain :=
  ⟨⟨303766930, 603979776⟩, 26, [], 26⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303766930 603979776 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 131857 (mod 262144): B = 303799186 (mod 603979776), clock 26, endpoint 801938 + 1594323 z. -/
def route629 : Chain :=
  ⟨⟨303799186, 603979776⟩, 26, [], 26⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303799186 603979776 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 132121 (mod 262144): B = 304407442 (mod 603979776), clock 26, endpoint 7231889 + 14348907 z. -/
def route630 : Chain :=
  ⟨⟨304407442, 603979776⟩, 26, [], 26⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304407442 603979776 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 132443 (mod 262144): B = 305149330 (mod 603979776), clock 26, endpoint 805502 + 1594323 z. -/
def route631 : Chain :=
  ⟨⟨305149330, 603979776⟩, 26, [], 26⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305149330 603979776 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 132451 (mod 262144): B = 305167762 (mod 603979776), clock 26, endpoint 7249952 + 14348907 z. -/
def route632 : Chain :=
  ⟨⟨305167762, 603979776⟩, 26, [], 26⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305167762 603979776 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 132562 (mod 262144): B = 305423506 (mod 603979776), clock 26, endpoint 65304245 + 129140163 z. -/
def route633 : Chain :=
  ⟨⟨305423506, 603979776⟩, 26, [], 26⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305423506 603979776 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 132765 (mod 262144): B = 305891218 (mod 603979776), clock 26, endpoint 7267139 + 14348907 z. -/
def route634 : Chain :=
  ⟨⟨305891218, 603979776⟩, 26, [], 26⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305891218 603979776 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 132834 (mod 262144): B = 306050194 (mod 603979776), clock 26, endpoint 2423639 + 4782969 z. -/
def route635 : Chain :=
  ⟨⟨306050194, 603979776⟩, 26, [], 26⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306050194 603979776 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 133115 (mod 262144): B = 306697618 (mod 603979776), clock 26, endpoint 2428766 + 4782969 z. -/
def route636 : Chain :=
  ⟨⟨306697618, 603979776⟩, 26, [], 26⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306697618 603979776 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 133301 (mod 262144): B = 307126162 (mod 603979776), clock 26, endpoint 21889433 + 43046721 z. -/
def route637 : Chain :=
  ⟨⟨307126162, 603979776⟩, 26, [], 26⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 307126162 603979776 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 133806 (mod 262144): B = 308289682 (mod 603979776), clock 26, endpoint 7324121 + 14348907 z. -/
def route638 : Chain :=
  ⟨⟨308289682, 603979776⟩, 26, [], 26⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308289682 603979776 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 134190 (mod 262144): B = 309174418 (mod 603979776), clock 26, endpoint 2448380 + 4782969 z. -/
def route639 : Chain :=
  ⟨⟨309174418, 603979776⟩, 26, [], 26⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309174418 603979776 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 134320 (mod 262144): B = 309473938 (mod 603979776), clock 26, endpoint 7352255 + 14348907 z. -/
def route640 : Chain :=
  ⟨⟨309473938, 603979776⟩, 26, [], 26⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309473938 603979776 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 134722 (mod 262144): B = 310400146 (mod 603979776), clock 26, endpoint 7374260 + 14348907 z. -/
def route641 : Chain :=
  ⟨⟨310400146, 603979776⟩, 26, [], 26⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310400146 603979776 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 135011 (mod 262144): B = 311066002 (mod 603979776), clock 26, endpoint 22170233 + 43046721 z. -/
def route642 : Chain :=
  ⟨⟨311066002, 603979776⟩, 26, [], 26⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311066002 603979776 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 135359 (mod 262144): B = 311867794 (mod 603979776), clock 26, endpoint 2469710 + 4782969 z. -/
def route643 : Chain :=
  ⟨⟨311867794, 603979776⟩, 26, [], 26⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 311867794 603979776 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 135622 (mod 262144): B = 312473746 (mod 603979776), clock 26, endpoint 22270565 + 43046721 z. -/
def route644 : Chain :=
  ⟨⟨312473746, 603979776⟩, 26, [], 26⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312473746 603979776 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 136070 (mod 262144): B = 313505938 (mod 603979776), clock 26, endpoint 22344131 + 43046721 z. -/
def route645 : Chain :=
  ⟨⟨313505938, 603979776⟩, 26, [], 26⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313505938 603979776 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 136208 (mod 262144): B = 313823890 (mod 603979776), clock 26, endpoint 22366793 + 43046721 z. -/
def route646 : Chain :=
  ⟨⟨313823890, 603979776⟩, 26, [], 26⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313823890 603979776 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 136242 (mod 262144): B = 313902226 (mod 603979776), clock 26, endpoint 2485820 + 4782969 z. -/
def route647 : Chain :=
  ⟨⟨313902226, 603979776⟩, 26, [], 26⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313902226 603979776 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 136482 (mod 262144): B = 314455186 (mod 603979776), clock 26, endpoint 7470596 + 14348907 z. -/
def route648 : Chain :=
  ⟨⟨314455186, 603979776⟩, 26, [], 26⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314455186 603979776 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 136497 (mod 262144): B = 314489746 (mod 603979776), clock 26, endpoint 2490473 + 4782969 z. -/
def route649 : Chain :=
  ⟨⟨314489746, 603979776⟩, 26, [], 26⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314489746 603979776 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 137430 (mod 262144): B = 316639378 (mod 603979776), clock 26, endpoint 22567457 + 43046721 z. -/
def route650 : Chain :=
  ⟨⟨316639378, 603979776⟩, 26, [], 26⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316639378 603979776 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 137544 (mod 262144): B = 316902034 (mod 603979776), clock 26, endpoint 7528727 + 14348907 z. -/
def route651 : Chain :=
  ⟨⟨316902034, 603979776⟩, 26, [], 26⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316902034 603979776 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 139174 (mod 262144): B = 320657554 (mod 603979776), clock 26, endpoint 2539316 + 4782969 z. -/
def route652 : Chain :=
  ⟨⟨320657554, 603979776⟩, 26, [], 26⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320657554 603979776 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 139304 (mod 262144): B = 320957074 (mod 603979776), clock 26, endpoint 7625063 + 14348907 z. -/
def route653 : Chain :=
  ⟨⟨320957074, 603979776⟩, 26, [], 26⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 320957074 603979776 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 139663 (mod 262144): B = 321784210 (mod 603979776), clock 26, endpoint 849413 + 1594323 z. -/
def route654 : Chain :=
  ⟨⟨321784210, 603979776⟩, 26, [], 26⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321784210 603979776 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 139952 (mod 262144): B = 322450066 (mod 603979776), clock 26, endpoint 7660532 + 14348907 z. -/
def route655 : Chain :=
  ⟨⟨322450066, 603979776⟩, 26, [], 26⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322450066 603979776 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 140294 (mod 262144): B = 323238034 (mod 603979776), clock 26, endpoint 7679252 + 14348907 z. -/
def route656 : Chain :=
  ⟨⟨323238034, 603979776⟩, 26, [], 26⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323238034 603979776 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 140355 (mod 262144): B = 323378578 (mod 603979776), clock 26, endpoint 7682591 + 14348907 z. -/
def route657 : Chain :=
  ⟨⟨323378578, 603979776⟩, 26, [], 26⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323378578 603979776 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 140380 (mod 262144): B = 323436178 (mod 603979776), clock 26, endpoint 2561321 + 4782969 z. -/
def route658 : Chain :=
  ⟨⟨323436178, 603979776⟩, 26, [], 26⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323436178 603979776 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 140899 (mod 262144): B = 324631954 (mod 603979776), clock 26, endpoint 23137103 + 43046721 z. -/
def route659 : Chain :=
  ⟨⟨324631954, 603979776⟩, 26, [], 26⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324631954 603979776 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 140932 (mod 262144): B = 324707986 (mod 603979776), clock 26, endpoint 2571392 + 4782969 z. -/
def route660 : Chain :=
  ⟨⟨324707986, 603979776⟩, 26, [], 26⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324707986 603979776 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 141046 (mod 262144): B = 324970642 (mod 603979776), clock 26, endpoint 208451171 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨324970642, 603979776⟩, 26, [], 26⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324970642 603979776 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 141146 (mod 262144): B = 325201042 (mod 603979776), clock 26, endpoint 69532985 + 129140163 z. -/
def route662 : Chain :=
  ⟨⟨325201042, 603979776⟩, 26, [], 26⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325201042 603979776 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 141522 (mod 262144): B = 326067346 (mod 603979776), clock 26, endpoint 23239406 + 43046721 z. -/
def route663 : Chain :=
  ⟨⟨326067346, 603979776⟩, 26, [], 26⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326067346 603979776 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 141686 (mod 262144): B = 326445202 (mod 603979776), clock 26, endpoint 7755446 + 14348907 z. -/
def route664 : Chain :=
  ⟨⟨326445202, 603979776⟩, 26, [], 26⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326445202 603979776 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 141886 (mod 262144): B = 326906002 (mod 603979776), clock 26, endpoint 2588798 + 4782969 z. -/
def route665 : Chain :=
  ⟨⟨326906002, 603979776⟩, 26, [], 26⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326906002 603979776 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 141950 (mod 262144): B = 327053458 (mod 603979776), clock 26, endpoint 23309687 + 43046721 z. -/
def route666 : Chain :=
  ⟨⟨327053458, 603979776⟩, 26, [], 26⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327053458 603979776 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 142326 (mod 262144): B = 327919762 (mod 603979776), clock 26, endpoint 2596826 + 4782969 z. -/
def route667 : Chain :=
  ⟨⟨327919762, 603979776⟩, 26, [], 26⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327919762 603979776 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 142334 (mod 262144): B = 327938194 (mod 603979776), clock 26, endpoint 7790915 + 14348907 z. -/
def route668 : Chain :=
  ⟨⟨327938194, 603979776⟩, 26, [], 26⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327938194 603979776 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 142426 (mod 262144): B = 328150162 (mod 603979776), clock 26, endpoint 70163552 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨328150162, 603979776⟩, 26, [], 26⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328150162 603979776 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 142744 (mod 262144): B = 328882834 (mod 603979776), clock 26, endpoint 23440070 + 43046721 z. -/
def route670 : Chain :=
  ⟨⟨328882834, 603979776⟩, 26, [], 26⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328882834 603979776 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 142847 (mod 262144): B = 329120146 (mod 603979776), clock 26, endpoint 7818995 + 14348907 z. -/
def route671 : Chain :=
  ⟨⟨329120146, 603979776⟩, 26, [], 26⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329120146 603979776 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 143186 (mod 262144): B = 329901202 (mod 603979776), clock 26, endpoint 70537952 + 129140163 z. -/
def route672 : Chain :=
  ⟨⟨329901202, 603979776⟩, 26, [], 26⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329901202 603979776 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 144434 (mod 262144): B = 332776594 (mod 603979776), clock 26, endpoint 7905863 + 14348907 z. -/
def route673 : Chain :=
  ⟨⟨332776594, 603979776⟩, 26, [], 26⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332776594 603979776 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 144488 (mod 262144): B = 332901010 (mod 603979776), clock 26, endpoint 2636273 + 4782969 z. -/
def route674 : Chain :=
  ⟨⟨332901010, 603979776⟩, 26, [], 26⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332901010 603979776 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 144818 (mod 262144): B = 333661330 (mod 603979776), clock 26, endpoint 2642294 + 4782969 z. -/
def route675 : Chain :=
  ⟨⟨333661330, 603979776⟩, 26, [], 26⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333661330 603979776 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 144990 (mod 262144): B = 334057618 (mod 603979776), clock 26, endpoint 71426657 + 129140163 z. -/
def route676 : Chain :=
  ⟨⟨334057618, 603979776⟩, 26, [], 26⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334057618 603979776 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 145241 (mod 262144): B = 334635922 (mod 603979776), clock 26, endpoint 7950035 + 14348907 z. -/
def route677 : Chain :=
  ⟨⟨334635922, 603979776⟩, 26, [], 26⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334635922 603979776 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 145266 (mod 262144): B = 334693522 (mod 603979776), clock 26, endpoint 7951403 + 14348907 z. -/
def route678 : Chain :=
  ⟨⟨334693522, 603979776⟩, 26, [], 26⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334693522 603979776 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 145590 (mod 262144): B = 335440018 (mod 603979776), clock 26, endpoint 23907413 + 43046721 z. -/
def route679 : Chain :=
  ⟨⟨335440018, 603979776⟩, 26, [], 26⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335440018 603979776 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 146261 (mod 262144): B = 336986002 (mod 603979776), clock 26, endpoint 24017597 + 43046721 z. -/
def route680 : Chain :=
  ⟨⟨336986002, 603979776⟩, 26, [], 26⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336986002 603979776 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 146360 (mod 262144): B = 337214098 (mod 603979776), clock 26, endpoint 216304688 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨337214098, 603979776⟩, 26, [], 26⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337214098 603979776 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 146579 (mod 262144): B = 337718674 (mod 603979776), clock 26, endpoint 24069818 + 43046721 z. -/
def route682 : Chain :=
  ⟨⟨337718674, 603979776⟩, 26, [], 26⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 337718674 603979776 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 146770 (mod 262144): B = 338158738 (mod 603979776), clock 26, endpoint 24101180 + 43046721 z. -/
def route683 : Chain :=
  ⟨⟨338158738, 603979776⟩, 26, [], 26⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338158738 603979776 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 146870 (mod 262144): B = 338389138 (mod 603979776), clock 26, endpoint 2679734 + 4782969 z. -/
def route684 : Chain :=
  ⟨⟨338389138, 603979776⟩, 26, [], 26⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338389138 603979776 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 147000 (mod 262144): B = 338688658 (mod 603979776), clock 26, endpoint 8046317 + 14348907 z. -/
def route685 : Chain :=
  ⟨⟨338688658, 603979776⟩, 26, [], 26⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338688658 603979776 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 147110 (mod 262144): B = 338942098 (mod 603979776), clock 26, endpoint 8052338 + 14348907 z. -/
def route686 : Chain :=
  ⟨⟨338942098, 603979776⟩, 26, [], 26⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338942098 603979776 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 147112 (mod 262144): B = 338946706 (mod 603979776), clock 26, endpoint 24157340 + 43046721 z. -/
def route687 : Chain :=
  ⟨⟨338946706, 603979776⟩, 26, [], 26⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338946706 603979776 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 147163 (mod 262144): B = 339064210 (mod 603979776), clock 26, endpoint 2685080 + 4782969 z. -/
def route688 : Chain :=
  ⟨⟨339064210, 603979776⟩, 26, [], 26⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 339064210 603979776 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 147640 (mod 262144): B = 340163218 (mod 603979776), clock 26, endpoint 2693783 + 4782969 z. -/
def route689 : Chain :=
  ⟨⟨340163218, 603979776⟩, 26, [], 26⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340163218 603979776 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 147728 (mod 262144): B = 340365970 (mod 603979776), clock 26, endpoint 24258494 + 43046721 z. -/
def route690 : Chain :=
  ⟨⟨340365970, 603979776⟩, 26, [], 26⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340365970 603979776 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 148078 (mod 262144): B = 341172370 (mod 603979776), clock 26, endpoint 2701775 + 4782969 z. -/
def route691 : Chain :=
  ⟨⟨341172370, 603979776⟩, 26, [], 26⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341172370 603979776 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 148174 (mod 262144): B = 341393554 (mod 603979776), clock 26, endpoint 72995195 + 129140163 z. -/
def route692 : Chain :=
  ⟨⟨341393554, 603979776⟩, 26, [], 26⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341393554 603979776 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 148371 (mod 262144): B = 341847442 (mod 603979776), clock 26, endpoint 2707121 + 4782969 z. -/
def route693 : Chain :=
  ⟨⟨341847442, 603979776⟩, 26, [], 26⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341847442 603979776 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 148506 (mod 262144): B = 342158482 (mod 603979776), clock 26, endpoint 24386249 + 43046721 z. -/
def route694 : Chain :=
  ⟨⟨342158482, 603979776⟩, 26, [], 26⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342158482 603979776 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 148821 (mod 262144): B = 342884242 (mod 603979776), clock 26, endpoint 8145992 + 14348907 z. -/
def route695 : Chain :=
  ⟨⟨342884242, 603979776⟩, 26, [], 26⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342884242 603979776 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 149057 (mod 262144): B = 343427986 (mod 603979776), clock 26, endpoint 2719637 + 4782969 z. -/
def route696 : Chain :=
  ⟨⟨343427986, 603979776⟩, 26, [], 26⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343427986 603979776 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 149438 (mod 262144): B = 344305810 (mod 603979776), clock 26, endpoint 24539294 + 43046721 z. -/
def route697 : Chain :=
  ⟨⟨344305810, 603979776⟩, 26, [], 26⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344305810 603979776 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 149668 (mod 262144): B = 344835730 (mod 603979776), clock 26, endpoint 910262 + 1594323 z. -/
def route698 : Chain :=
  ⟨⟨344835730, 603979776⟩, 26, [], 26⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344835730 603979776 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 149752 (mod 262144): B = 345029266 (mod 603979776), clock 26, endpoint 24590855 + 43046721 z. -/
def route699 : Chain :=
  ⟨⟨345029266, 603979776⟩, 26, [], 26⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345029266 603979776 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 149786 (mod 262144): B = 345107602 (mod 603979776), clock 26, endpoint 8198813 + 14348907 z. -/
def route700 : Chain :=
  ⟨⟨345107602, 603979776⟩, 26, [], 26⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345107602 603979776 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 149862 (mod 262144): B = 345282706 (mod 603979776), clock 26, endpoint 24608918 + 43046721 z. -/
def route701 : Chain :=
  ⟨⟨345282706, 603979776⟩, 26, [], 26⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345282706 603979776 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 150022 (mod 262144): B = 345651346 (mod 603979776), clock 26, endpoint 2737244 + 4782969 z. -/
def route702 : Chain :=
  ⟨⟨345651346, 603979776⟩, 26, [], 26⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345651346 603979776 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 150024 (mod 262144): B = 345655954 (mod 603979776), clock 26, endpoint 24635522 + 43046721 z. -/
def route703 : Chain :=
  ⟨⟨345655954, 603979776⟩, 26, [], 26⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345655954 603979776 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 150152 (mod 262144): B = 345950866 (mod 603979776), clock 26, endpoint 8218847 + 14348907 z. -/
def route704 : Chain :=
  ⟨⟨345950866, 603979776⟩, 26, [], 26⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345950866 603979776 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 150335 (mod 262144): B = 346372498 (mod 603979776), clock 26, endpoint 8228864 + 14348907 z. -/
def route705 : Chain :=
  ⟨⟨346372498, 603979776⟩, 26, [], 26⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 346372498 603979776 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 150654 (mod 262144): B = 347107474 (mod 603979776), clock 26, endpoint 74216918 + 129140163 z. -/
def route706 : Chain :=
  ⟨⟨347107474, 603979776⟩, 26, [], 26⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347107474 603979776 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 150874 (mod 262144): B = 347614354 (mod 603979776), clock 26, endpoint 74325296 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨347614354, 603979776⟩, 26, [], 26⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347614354 603979776 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 151014 (mod 262144): B = 347936914 (mod 603979776), clock 26, endpoint 24798089 + 43046721 z. -/
def route708 : Chain :=
  ⟨⟨347936914, 603979776⟩, 26, [], 26⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347936914 603979776 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 151032 (mod 262144): B = 347978386 (mod 603979776), clock 26, endpoint 8267015 + 14348907 z. -/
def route709 : Chain :=
  ⟨⟨347978386, 603979776⟩, 26, [], 26⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347978386 603979776 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 151600 (mod 262144): B = 349287058 (mod 603979776), clock 26, endpoint 24894317 + 43046721 z. -/
def route710 : Chain :=
  ⟨⟨349287058, 603979776⟩, 26, [], 26⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349287058 603979776 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 151674 (mod 262144): B = 349457554 (mod 603979776), clock 26, endpoint 224158205 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨349457554, 603979776⟩, 26, [], 26⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349457554 603979776 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 151686 (mod 262144): B = 349485202 (mod 603979776), clock 26, endpoint 24908438 + 43046721 z. -/
def route712 : Chain :=
  ⟨⟨349485202, 603979776⟩, 26, [], 26⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349485202 603979776 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 151761 (mod 262144): B = 349658002 (mod 603979776), clock 26, endpoint 8306918 + 14348907 z. -/
def route713 : Chain :=
  ⟨⟨349658002, 603979776⟩, 26, [], 26⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349658002 603979776 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 152314 (mod 262144): B = 350932114 (mod 603979776), clock 26, endpoint 8337188 + 14348907 z. -/
def route714 : Chain :=
  ⟨⟨350932114, 603979776⟩, 26, [], 26⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350932114 603979776 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 152770 (mod 262144): B = 351982738 (mod 603979776), clock 26, endpoint 2787383 + 4782969 z. -/
def route715 : Chain :=
  ⟨⟨351982738, 603979776⟩, 26, [], 26⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351982738 603979776 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 152954 (mod 262144): B = 352406674 (mod 603979776), clock 26, endpoint 2790740 + 4782969 z. -/
def route716 : Chain :=
  ⟨⟨352406674, 603979776⟩, 26, [], 26⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352406674 603979776 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 153042 (mod 262144): B = 352609426 (mod 603979776), clock 26, endpoint 25131107 + 43046721 z. -/
def route717 : Chain :=
  ⟨⟨352609426, 603979776⟩, 26, [], 26⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352609426 603979776 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 153048 (mod 262144): B = 352623250 (mod 603979776), clock 26, endpoint 75396278 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨352623250, 603979776⟩, 26, [], 26⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 352623250 603979776 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 153414 (mod 262144): B = 353466514 (mod 603979776), clock 26, endpoint 8397398 + 14348907 z. -/
def route719 : Chain :=
  ⟨⟨353466514, 603979776⟩, 26, [], 26⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353466514 603979776 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 153475 (mod 262144): B = 353607058 (mod 603979776), clock 26, endpoint 8400737 + 14348907 z. -/
def route720 : Chain :=
  ⟨⟨353607058, 603979776⟩, 26, [], 26⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353607058 603979776 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 154018 (mod 262144): B = 354858130 (mod 603979776), clock 26, endpoint 25291379 + 43046721 z. -/
def route721 : Chain :=
  ⟨⟨354858130, 603979776⟩, 26, [], 26⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354858130 603979776 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 154019 (mod 262144): B = 354860434 (mod 603979776), clock 26, endpoint 25291541 + 43046721 z. -/
def route722 : Chain :=
  ⟨⟨354860434, 603979776⟩, 26, [], 26⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354860434 603979776 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 154308 (mod 262144): B = 355526290 (mod 603979776), clock 26, endpoint 2815445 + 4782969 z. -/
def route723 : Chain :=
  ⟨⟨355526290, 603979776⟩, 26, [], 26⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355526290 603979776 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 154318 (mod 262144): B = 355549330 (mod 603979776), clock 26, endpoint 8446880 + 14348907 z. -/
def route724 : Chain :=
  ⟨⟨355549330, 603979776⟩, 26, [], 26⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355549330 603979776 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 154623 (mod 262144): B = 356252050 (mod 603979776), clock 26, endpoint 8463575 + 14348907 z. -/
def route725 : Chain :=
  ⟨⟨356252050, 603979776⟩, 26, [], 26⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356252050 603979776 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 155062 (mod 262144): B = 357263506 (mod 603979776), clock 26, endpoint 8487605 + 14348907 z. -/
def route726 : Chain :=
  ⟨⟨357263506, 603979776⟩, 26, [], 26⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357263506 603979776 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 155066 (mod 262144): B = 357272722 (mod 603979776), clock 26, endpoint 25463468 + 43046721 z. -/
def route727 : Chain :=
  ⟨⟨357272722, 603979776⟩, 26, [], 26⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357272722 603979776 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 155288 (mod 262144): B = 357784210 (mod 603979776), clock 26, endpoint 76499768 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨357784210, 603979776⟩, 26, [], 26⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357784210 603979776 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 155338 (mod 262144): B = 357899410 (mod 603979776), clock 26, endpoint 25508135 + 43046721 z. -/
def route729 : Chain :=
  ⟨⟨357899410, 603979776⟩, 26, [], 26⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357899410 603979776 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 155355 (mod 262144): B = 357938578 (mod 603979776), clock 26, endpoint 8503643 + 14348907 z. -/
def route730 : Chain :=
  ⟨⟨357938578, 603979776⟩, 26, [], 26⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357938578 603979776 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 155446 (mod 262144): B = 358148242 (mod 603979776), clock 26, endpoint 2836208 + 4782969 z. -/
def route731 : Chain :=
  ⟨⟨358148242, 603979776⟩, 26, [], 26⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358148242 603979776 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 155466 (mod 262144): B = 358194322 (mod 603979776), clock 26, endpoint 8509718 + 14348907 z. -/
def route732 : Chain :=
  ⟨⟨358194322, 603979776⟩, 26, [], 26⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358194322 603979776 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 156252 (mod 262144): B = 360005266 (mod 603979776), clock 26, endpoint 2850914 + 4782969 z. -/
def route733 : Chain :=
  ⟨⟨360005266, 603979776⟩, 26, [], 26⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360005266 603979776 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 156346 (mod 262144): B = 360221842 (mod 603979776), clock 26, endpoint 8557886 + 14348907 z. -/
def route734 : Chain :=
  ⟨⟨360221842, 603979776⟩, 26, [], 26⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360221842 603979776 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 156517 (mod 262144): B = 360615826 (mod 603979776), clock 26, endpoint 8567246 + 14348907 z. -/
def route735 : Chain :=
  ⟨⟨360615826, 603979776⟩, 26, [], 26⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360615826 603979776 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 156712 (mod 262144): B = 361065106 (mod 603979776), clock 26, endpoint 8577920 + 14348907 z. -/
def route736 : Chain :=
  ⟨⟨361065106, 603979776⟩, 26, [], 26⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361065106 603979776 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 156786 (mod 262144): B = 361235602 (mod 603979776), clock 26, endpoint 77237732 + 129140163 z. -/
def route737 : Chain :=
  ⟨⟨361235602, 603979776⟩, 26, [], 26⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361235602 603979776 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 156851 (mod 262144): B = 361385362 (mod 603979776), clock 26, endpoint 953948 + 1594323 z. -/
def route738 : Chain :=
  ⟨⟨361385362, 603979776⟩, 26, [], 26⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361385362 603979776 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 156912 (mod 262144): B = 361525906 (mod 603979776), clock 26, endpoint 2862956 + 4782969 z. -/
def route739 : Chain :=
  ⟨⟨361525906, 603979776⟩, 26, [], 26⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361525906 603979776 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 157061 (mod 262144): B = 361869202 (mod 603979776), clock 26, endpoint 25791068 + 43046721 z. -/
def route740 : Chain :=
  ⟨⟨361869202, 603979776⟩, 26, [], 26⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361869202 603979776 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 157315 (mod 262144): B = 362454418 (mod 603979776), clock 26, endpoint 2870309 + 4782969 z. -/
def route741 : Chain :=
  ⟨⟨362454418, 603979776⟩, 26, [], 26⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362454418 603979776 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 157443 (mod 262144): B = 362749330 (mod 603979776), clock 26, endpoint 8617934 + 14348907 z. -/
def route742 : Chain :=
  ⟨⟨362749330, 603979776⟩, 26, [], 26⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362749330 603979776 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 157445 (mod 262144): B = 362753938 (mod 603979776), clock 26, endpoint 8618042 + 14348907 z. -/
def route743 : Chain :=
  ⟨⟨362753938, 603979776⟩, 26, [], 26⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362753938 603979776 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 157446 (mod 262144): B = 362756242 (mod 603979776), clock 26, endpoint 77562866 + 129140163 z. -/
def route744 : Chain :=
  ⟨⟨362756242, 603979776⟩, 26, [], 26⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362756242 603979776 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 157763 (mod 262144): B = 363486610 (mod 603979776), clock 26, endpoint 8635448 + 14348907 z. -/
def route745 : Chain :=
  ⟨⟨363486610, 603979776⟩, 26, [], 26⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363486610 603979776 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 157791 (mod 262144): B = 363551122 (mod 603979776), clock 26, endpoint 2878994 + 4782969 z. -/
def route746 : Chain :=
  ⟨⟨363551122, 603979776⟩, 26, [], 26⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363551122 603979776 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 158160 (mod 262144): B = 364401298 (mod 603979776), clock 26, endpoint 25971536 + 43046721 z. -/
def route747 : Chain :=
  ⟨⟨364401298, 603979776⟩, 26, [], 26⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364401298 603979776 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 158268 (mod 262144): B = 364650130 (mod 603979776), clock 26, endpoint 2887697 + 4782969 z. -/
def route748 : Chain :=
  ⟨⟨364650130, 603979776⟩, 26, [], 26⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364650130 603979776 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 158609 (mod 262144): B = 365435794 (mod 603979776), clock 26, endpoint 964640 + 1594323 z. -/
def route749 : Chain :=
  ⟨⟨365435794, 603979776⟩, 26, [], 26⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365435794 603979776 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 158682 (mod 262144): B = 365603986 (mod 603979776), clock 26, endpoint 26057252 + 43046721 z. -/
def route750 : Chain :=
  ⟨⟨365603986, 603979776⟩, 26, [], 26⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365603986 603979776 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 158801 (mod 262144): B = 365878162 (mod 603979776), clock 26, endpoint 8692265 + 14348907 z. -/
def route751 : Chain :=
  ⟨⟨365878162, 603979776⟩, 26, [], 26⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365878162 603979776 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 158984 (mod 262144): B = 366299794 (mod 603979776), clock 26, endpoint 8702282 + 14348907 z. -/
def route752 : Chain :=
  ⟨⟨366299794, 603979776⟩, 26, [], 26⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366299794 603979776 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 159013 (mod 262144): B = 366366610 (mod 603979776), clock 26, endpoint 967097 + 1594323 z. -/
def route753 : Chain :=
  ⟨⟨366366610, 603979776⟩, 26, [], 26⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366366610 603979776 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 159039 (mod 262144): B = 366426514 (mod 603979776), clock 26, endpoint 26115878 + 43046721 z. -/
def route754 : Chain :=
  ⟨⟨366426514, 603979776⟩, 26, [], 26⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366426514 603979776 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 159192 (mod 262144): B = 366779026 (mod 603979776), clock 26, endpoint 8713667 + 14348907 z. -/
def route755 : Chain :=
  ⟨⟨366779026, 603979776⟩, 26, [], 26⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366779026 603979776 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 159578 (mod 262144): B = 367668370 (mod 603979776), clock 26, endpoint 235839458 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨367668370, 603979776⟩, 26, [], 26⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367668370 603979776 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 159921 (mod 262144): B = 368458642 (mod 603979776), clock 26, endpoint 8753570 + 14348907 z. -/
def route757 : Chain :=
  ⟨⟨368458642, 603979776⟩, 26, [], 26⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368458642 603979776 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 160430 (mod 262144): B = 369631378 (mod 603979776), clock 26, endpoint 2927144 + 4782969 z. -/
def route758 : Chain :=
  ⟨⟨369631378, 603979776⟩, 26, [], 26⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369631378 603979776 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 160579 (mod 262144): B = 369974674 (mod 603979776), clock 26, endpoint 26368760 + 43046721 z. -/
def route759 : Chain :=
  ⟨⟨369974674, 603979776⟩, 26, [], 26⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369974674 603979776 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 160962 (mod 262144): B = 370857106 (mod 603979776), clock 26, endpoint 8810552 + 14348907 z. -/
def route760 : Chain :=
  ⟨⟨370857106, 603979776⟩, 26, [], 26⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370857106 603979776 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 161178 (mod 262144): B = 371354770 (mod 603979776), clock 26, endpoint 26467121 + 43046721 z. -/
def route761 : Chain :=
  ⟨⟨371354770, 603979776⟩, 26, [], 26⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371354770 603979776 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 161474 (mod 262144): B = 372036754 (mod 603979776), clock 26, endpoint 8838578 + 14348907 z. -/
def route762 : Chain :=
  ⟨⟨372036754, 603979776⟩, 26, [], 26⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372036754 603979776 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 162302 (mod 262144): B = 373944466 (mod 603979776), clock 26, endpoint 239865239 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨373944466, 603979776⟩, 26, [], 26⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373944466 603979776 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 162344 (mod 262144): B = 374041234 (mod 603979776), clock 26, endpoint 8886197 + 14348907 z. -/
def route764 : Chain :=
  ⟨⟨374041234, 603979776⟩, 26, [], 26⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374041234 603979776 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 162424 (mod 262144): B = 374225554 (mod 603979776), clock 26, endpoint 26671727 + 43046721 z. -/
def route765 : Chain :=
  ⟨⟨374225554, 603979776⟩, 26, [], 26⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374225554 603979776 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 162751 (mod 262144): B = 374978962 (mod 603979776), clock 26, endpoint 989831 + 1594323 z. -/
def route766 : Chain :=
  ⟨⟨374978962, 603979776⟩, 26, [], 26⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374978962 603979776 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 163077 (mod 262144): B = 375730066 (mod 603979776), clock 26, endpoint 8926319 + 14348907 z. -/
def route767 : Chain :=
  ⟨⟨375730066, 603979776⟩, 26, [], 26⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375730066 603979776 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 163157 (mod 262144): B = 375914386 (mod 603979776), clock 26, endpoint 26792093 + 43046721 z. -/
def route768 : Chain :=
  ⟨⟨375914386, 603979776⟩, 26, [], 26⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375914386 603979776 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 163235 (mod 262144): B = 376094098 (mod 603979776), clock 26, endpoint 8934968 + 14348907 z. -/
def route769 : Chain :=
  ⟨⟨376094098, 603979776⟩, 26, [], 26⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376094098 603979776 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 163422 (mod 262144): B = 376524946 (mod 603979776), clock 26, endpoint 241520474 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨376524946, 603979776⟩, 26, [], 26⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376524946 603979776 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 163474 (mod 262144): B = 376644754 (mod 603979776), clock 26, endpoint 26844149 + 43046721 z. -/
def route771 : Chain :=
  ⟨⟨376644754, 603979776⟩, 26, [], 26⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376644754 603979776 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 163590 (mod 262144): B = 376912018 (mod 603979776), clock 26, endpoint 8954399 + 14348907 z. -/
def route772 : Chain :=
  ⟨⟨376912018, 603979776⟩, 26, [], 26⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376912018 603979776 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 163728 (mod 262144): B = 377229970 (mod 603979776), clock 26, endpoint 2987318 + 4782969 z. -/
def route773 : Chain :=
  ⟨⟨377229970, 603979776⟩, 26, [], 26⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377229970 603979776 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 163994 (mod 262144): B = 377842834 (mod 603979776), clock 26, endpoint 80788610 + 129140163 z. -/
def route774 : Chain :=
  ⟨⟨377842834, 603979776⟩, 26, [], 26⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377842834 603979776 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 164005 (mod 262144): B = 377868178 (mod 603979776), clock 26, endpoint 8977115 + 14348907 z. -/
def route775 : Chain :=
  ⟨⟨377868178, 603979776⟩, 26, [], 26⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 377868178 603979776 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 164095 (mod 262144): B = 378075538 (mod 603979776), clock 26, endpoint 2994014 + 4782969 z. -/
def route776 : Chain :=
  ⟨⟨378075538, 603979776⟩, 26, [], 26⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378075538 603979776 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 164134 (mod 262144): B = 378165394 (mod 603979776), clock 26, endpoint 26952527 + 43046721 z. -/
def route777 : Chain :=
  ⟨⟨378165394, 603979776⟩, 26, [], 26⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378165394 603979776 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 164298 (mod 262144): B = 378543250 (mod 603979776), clock 26, endpoint 8993153 + 14348907 z. -/
def route778 : Chain :=
  ⟨⟨378543250, 603979776⟩, 26, [], 26⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378543250 603979776 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 164518 (mod 262144): B = 379050130 (mod 603979776), clock 26, endpoint 9005195 + 14348907 z. -/
def route779 : Chain :=
  ⟨⟨379050130, 603979776⟩, 26, [], 26⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379050130 603979776 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 164946 (mod 262144): B = 380036242 (mod 603979776), clock 26, endpoint 9028622 + 14348907 z. -/
def route780 : Chain :=
  ⟨⟨380036242, 603979776⟩, 26, [], 26⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380036242 603979776 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 165011 (mod 262144): B = 380186002 (mod 603979776), clock 26, endpoint 3010727 + 4782969 z. -/
def route781 : Chain :=
  ⟨⟨380186002, 603979776⟩, 26, [], 26⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380186002 603979776 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 165240 (mod 262144): B = 380713618 (mod 603979776), clock 26, endpoint 81402428 + 129140163 z. -/
def route782 : Chain :=
  ⟨⟨380713618, 603979776⟩, 26, [], 26⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 380713618 603979776 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 165574 (mod 262144): B = 381483154 (mod 603979776), clock 26, endpoint 81566966 + 129140163 z. -/
def route783 : Chain :=
  ⟨⟨381483154, 603979776⟩, 26, [], 26⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381483154 603979776 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 165983 (mod 262144): B = 382425490 (mod 603979776), clock 26, endpoint 9085385 + 14348907 z. -/
def route784 : Chain :=
  ⟨⟨382425490, 603979776⟩, 26, [], 26⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382425490 603979776 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 166792 (mod 262144): B = 384289426 (mod 603979776), clock 26, endpoint 27388997 + 43046721 z. -/
def route785 : Chain :=
  ⟨⟨384289426, 603979776⟩, 26, [], 26⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384289426 603979776 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 166880 (mod 262144): B = 384492178 (mod 603979776), clock 26, endpoint 3044828 + 4782969 z. -/
def route786 : Chain :=
  ⟨⟨384492178, 603979776⟩, 26, [], 26⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384492178 603979776 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 166938 (mod 262144): B = 384625810 (mod 603979776), clock 26, endpoint 82238915 + 129140163 z. -/
def route787 : Chain :=
  ⟨⟨384625810, 603979776⟩, 26, [], 26⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384625810 603979776 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 167438 (mod 262144): B = 385777810 (mod 603979776), clock 26, endpoint 9165026 + 14348907 z. -/
def route788 : Chain :=
  ⟨⟨385777810, 603979776⟩, 26, [], 26⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 385777810 603979776 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 167738 (mod 262144): B = 386469010 (mod 603979776), clock 26, endpoint 27544340 + 43046721 z. -/
def route789 : Chain :=
  ⟨⟨386469010, 603979776⟩, 26, [], 26⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386469010 603979776 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 168184 (mod 262144): B = 387496594 (mod 603979776), clock 26, endpoint 82852733 + 129140163 z. -/
def route790 : Chain :=
  ⟨⟨387496594, 603979776⟩, 26, [], 26⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387496594 603979776 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 168419 (mod 262144): B = 388038034 (mod 603979776), clock 26, endpoint 3072908 + 4782969 z. -/
def route791 : Chain :=
  ⟨⟨388038034, 603979776⟩, 26, [], 26⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388038034 603979776 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 168456 (mod 262144): B = 388123282 (mod 603979776), clock 26, endpoint 3073583 + 4782969 z. -/
def route792 : Chain :=
  ⟨⟨388123282, 603979776⟩, 26, [], 26⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388123282 603979776 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 168654 (mod 262144): B = 388579474 (mod 603979776), clock 26, endpoint 27694757 + 43046721 z. -/
def route793 : Chain :=
  ⟨⟨388579474, 603979776⟩, 26, [], 26⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388579474 603979776 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 168659 (mod 262144): B = 388590994 (mod 603979776), clock 26, endpoint 9231860 + 14348907 z. -/
def route794 : Chain :=
  ⟨⟨388590994, 603979776⟩, 26, [], 26⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388590994 603979776 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 168674 (mod 262144): B = 388625554 (mod 603979776), clock 26, endpoint 3077561 + 4782969 z. -/
def route795 : Chain :=
  ⟨⟨388625554, 603979776⟩, 26, [], 26⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388625554 603979776 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 168990 (mod 262144): B = 389353618 (mod 603979776), clock 26, endpoint 83249795 + 129140163 z. -/
def route796 : Chain :=
  ⟨⟨389353618, 603979776⟩, 26, [], 26⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 389353618 603979776 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 169283 (mod 262144): B = 390028690 (mod 603979776), clock 26, endpoint 83394137 + 129140163 z. -/
def route797 : Chain :=
  ⟨⟨390028690, 603979776⟩, 26, [], 26⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390028690 603979776 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 169448 (mod 262144): B = 390408850 (mod 603979776), clock 26, endpoint 27825140 + 43046721 z. -/
def route798 : Chain :=
  ⟨⟨390408850, 603979776⟩, 26, [], 26⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 390408850 603979776 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 169778 (mod 262144): B = 391169170 (mod 603979776), clock 26, endpoint 250913963 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨391169170, 603979776⟩, 26, [], 26⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391169170 603979776 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 170032 (mod 262144): B = 391754386 (mod 603979776), clock 26, endpoint 3102338 + 4782969 z. -/
def route800 : Chain :=
  ⟨⟨391754386, 603979776⟩, 26, [], 26⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391754386 603979776 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 170254 (mod 262144): B = 392265874 (mod 603979776), clock 26, endpoint 27957494 + 43046721 z. -/
def route801 : Chain :=
  ⟨⟨392265874, 603979776⟩, 26, [], 26⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392265874 603979776 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 170398 (mod 262144): B = 392597650 (mod 603979776), clock 26, endpoint 83943416 + 129140163 z. -/
def route802 : Chain :=
  ⟨⟨392597650, 603979776⟩, 26, [], 26⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392597650 603979776 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 170554 (mod 262144): B = 392957074 (mod 603979776), clock 26, endpoint 84020267 + 129140163 z. -/
def route803 : Chain :=
  ⟨⟨392957074, 603979776⟩, 26, [], 26⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392957074 603979776 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 171058 (mod 262144): B = 394118290 (mod 603979776), clock 26, endpoint 3121058 + 4782969 z. -/
def route804 : Chain :=
  ⟨⟨394118290, 603979776⟩, 26, [], 26⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394118290 603979776 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 171230 (mod 262144): B = 394514578 (mod 603979776), clock 26, endpoint 84353285 + 129140163 z. -/
def route805 : Chain :=
  ⟨⟨394514578, 603979776⟩, 26, [], 26⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394514578 603979776 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 171910 (mod 262144): B = 396081298 (mod 603979776), clock 26, endpoint 84688274 + 129140163 z. -/
def route806 : Chain :=
  ⟨⟨396081298, 603979776⟩, 26, [], 26⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396081298 603979776 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 171920 (mod 262144): B = 396104338 (mod 603979776), clock 26, endpoint 9410357 + 14348907 z. -/
def route807 : Chain :=
  ⟨⟨396104338, 603979776⟩, 26, [], 26⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396104338 603979776 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 172067 (mod 262144): B = 396443026 (mod 603979776), clock 26, endpoint 9418403 + 14348907 z. -/
def route808 : Chain :=
  ⟨⟨396443026, 603979776⟩, 26, [], 26⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396443026 603979776 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 172106 (mod 262144): B = 396532882 (mod 603979776), clock 26, endpoint 28261610 + 43046721 z. -/
def route809 : Chain :=
  ⟨⟨396532882, 603979776⟩, 26, [], 26⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396532882 603979776 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 172194 (mod 262144): B = 396735634 (mod 603979776), clock 26, endpoint 3141785 + 4782969 z. -/
def route810 : Chain :=
  ⟨⟨396735634, 603979776⟩, 26, [], 26⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396735634 603979776 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 172450 (mod 262144): B = 397325458 (mod 603979776), clock 26, endpoint 3146456 + 4782969 z. -/
def route811 : Chain :=
  ⟨⟨397325458, 603979776⟩, 26, [], 26⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397325458 603979776 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 173150 (mod 262144): B = 398938258 (mod 603979776), clock 26, endpoint 255897407 + 387420489 z. -/
def route812 : Chain :=
  ⟨⟨398938258, 603979776⟩, 26, [], 26⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398938258 603979776 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 173158 (mod 262144): B = 398956690 (mod 603979776), clock 26, endpoint 28434359 + 43046721 z. -/
def route813 : Chain :=
  ⟨⟨398956690, 603979776⟩, 26, [], 26⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398956690 603979776 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 173442 (mod 262144): B = 399611026 (mod 603979776), clock 26, endpoint 28480997 + 43046721 z. -/
def route814 : Chain :=
  ⟨⟨399611026, 603979776⟩, 26, [], 26⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399611026 603979776 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 173498 (mod 262144): B = 399740050 (mod 603979776), clock 26, endpoint 85470572 + 129140163 z. -/
def route815 : Chain :=
  ⟨⟨399740050, 603979776⟩, 26, [], 26⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399740050 603979776 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 173678 (mod 262144): B = 400154770 (mod 603979776), clock 26, endpoint 9506585 + 14348907 z. -/
def route816 : Chain :=
  ⟨⟨400154770, 603979776⟩, 26, [], 26⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400154770 603979776 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 173685 (mod 262144): B = 400170898 (mod 603979776), clock 26, endpoint 85562693 + 129140163 z. -/
def route817 : Chain :=
  ⟨⟨400170898, 603979776⟩, 26, [], 26⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400170898 603979776 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 173770 (mod 262144): B = 400366738 (mod 603979776), clock 26, endpoint 3170540 + 4782969 z. -/
def route818 : Chain :=
  ⟨⟨400366738, 603979776⟩, 26, [], 26⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400366738 603979776 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 173998 (mod 262144): B = 400892050 (mod 603979776), clock 26, endpoint 9524099 + 14348907 z. -/
def route819 : Chain :=
  ⟨⟨400892050, 603979776⟩, 26, [], 26⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400892050 603979776 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 174170 (mod 262144): B = 401288338 (mod 603979776), clock 26, endpoint 85801619 + 129140163 z. -/
def route820 : Chain :=
  ⟨⟨401288338, 603979776⟩, 26, [], 26⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401288338 603979776 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 174744 (mod 262144): B = 402610834 (mod 603979776), clock 26, endpoint 86084390 + 129140163 z. -/
def route821 : Chain :=
  ⟨⟨402610834, 603979776⟩, 26, [], 26⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402610834 603979776 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 174762 (mod 262144): B = 402652306 (mod 603979776), clock 26, endpoint 28697753 + 43046721 z. -/
def route822 : Chain :=
  ⟨⟨402652306, 603979776⟩, 26, [], 26⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402652306 603979776 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 174914 (mod 262144): B = 403002514 (mod 603979776), clock 26, endpoint 9574238 + 14348907 z. -/
def route823 : Chain :=
  ⟨⟨403002514, 603979776⟩, 26, [], 26⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403002514 603979776 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 174982 (mod 262144): B = 403159186 (mod 603979776), clock 26, endpoint 28733879 + 43046721 z. -/
def route824 : Chain :=
  ⟨⟨403159186, 603979776⟩, 26, [], 26⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403159186 603979776 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 175134 (mod 262144): B = 403509394 (mod 603979776), clock 26, endpoint 9586280 + 14348907 z. -/
def route825 : Chain :=
  ⟨⟨403509394, 603979776⟩, 26, [], 26⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403509394 603979776 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 175198 (mod 262144): B = 403656850 (mod 603979776), clock 26, endpoint 28769348 + 43046721 z. -/
def route826 : Chain :=
  ⟨⟨403656850, 603979776⟩, 26, [], 26⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403656850 603979776 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 175234 (mod 262144): B = 403739794 (mod 603979776), clock 26, endpoint 3197252 + 4782969 z. -/
def route827 : Chain :=
  ⟨⟨403739794, 603979776⟩, 26, [], 26⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403739794 603979776 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 175464 (mod 262144): B = 404269714 (mod 603979776), clock 26, endpoint 9604343 + 14348907 z. -/
def route828 : Chain :=
  ⟨⟨404269714, 603979776⟩, 26, [], 26⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404269714 603979776 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 175550 (mod 262144): B = 404467858 (mod 603979776), clock 26, endpoint 86481452 + 129140163 z. -/
def route829 : Chain :=
  ⟨⟨404467858, 603979776⟩, 26, [], 26⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404467858 603979776 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 175898 (mod 262144): B = 405269650 (mod 603979776), clock 26, endpoint 28884296 + 43046721 z. -/
def route830 : Chain :=
  ⟨⟨405269650, 603979776⟩, 26, [], 26⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405269650 603979776 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 176392 (mod 262144): B = 406407826 (mod 603979776), clock 26, endpoint 9655139 + 14348907 z. -/
def route831 : Chain :=
  ⟨⟨406407826, 603979776⟩, 26, [], 26⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406407826 603979776 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 176592 (mod 262144): B = 406868626 (mod 603979776), clock 26, endpoint 3222029 + 4782969 z. -/
def route832 : Chain :=
  ⟨⟨406868626, 603979776⟩, 26, [], 26⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406868626 603979776 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 176611 (mod 262144): B = 406912402 (mod 603979776), clock 26, endpoint 9667127 + 14348907 z. -/
def route833 : Chain :=
  ⟨⟨406912402, 603979776⟩, 26, [], 26⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406912402 603979776 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 176710 (mod 262144): B = 407140498 (mod 603979776), clock 26, endpoint 9672545 + 14348907 z. -/
def route834 : Chain :=
  ⟨⟨407140498, 603979776⟩, 26, [], 26⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407140498 603979776 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 176998 (mod 262144): B = 407804050 (mod 603979776), clock 26, endpoint 261584336 + 387420489 z. -/
def route835 : Chain :=
  ⟨⟨407804050, 603979776⟩, 26, [], 26⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407804050 603979776 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 177144 (mod 262144): B = 408140434 (mod 603979776), clock 26, endpoint 29088902 + 43046721 z. -/
def route836 : Chain :=
  ⟨⟨408140434, 603979776⟩, 26, [], 26⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408140434 603979776 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 177215 (mod 262144): B = 408304018 (mod 603979776), clock 26, endpoint 3233396 + 4782969 z. -/
def route837 : Chain :=
  ⟨⟨408304018, 603979776⟩, 26, [], 26⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408304018 603979776 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 177471 (mod 262144): B = 408893842 (mod 603979776), clock 26, endpoint 3238067 + 4782969 z. -/
def route838 : Chain :=
  ⟨⟨408893842, 603979776⟩, 26, [], 26⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408893842 603979776 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 177790 (mod 262144): B = 409628818 (mod 603979776), clock 26, endpoint 87584942 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨409628818, 603979776⟩, 26, [], 26⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409628818 603979776 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 177926 (mod 262144): B = 409942162 (mod 603979776), clock 26, endpoint 29217314 + 43046721 z. -/
def route840 : Chain :=
  ⟨⟨409942162, 603979776⟩, 26, [], 26⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409942162 603979776 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 178371 (mod 262144): B = 410967442 (mod 603979776), clock 26, endpoint 9763463 + 14348907 z. -/
def route841 : Chain :=
  ⟨⟨410967442, 603979776⟩, 26, [], 26⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 410967442 603979776 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 179984 (mod 262144): B = 414683794 (mod 603979776), clock 26, endpoint 9851753 + 14348907 z. -/
def route842 : Chain :=
  ⟨⟨414683794, 603979776⟩, 26, [], 26⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 414683794 603979776 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 180240 (mod 262144): B = 415273618 (mod 603979776), clock 26, endpoint 9865766 + 14348907 z. -/
def route843 : Chain :=
  ⟨⟨415273618, 603979776⟩, 26, [], 26⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415273618 603979776 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 180558 (mod 262144): B = 416006290 (mod 603979776), clock 26, endpoint 9883172 + 14348907 z. -/
def route844 : Chain :=
  ⟨⟨416006290, 603979776⟩, 26, [], 26⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416006290 603979776 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 180642 (mod 262144): B = 416199826 (mod 603979776), clock 26, endpoint 9887771 + 14348907 z. -/
def route845 : Chain :=
  ⟨⟨416199826, 603979776⟩, 26, [], 26⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 416199826 603979776 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 181686 (mod 262144): B = 418605202 (mod 603979776), clock 26, endpoint 3314972 + 4782969 z. -/
def route846 : Chain :=
  ⟨⟨418605202, 603979776⟩, 26, [], 26⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418605202 603979776 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 181694 (mod 262144): B = 418623634 (mod 603979776), clock 26, endpoint 9945353 + 14348907 z. -/
def route847 : Chain :=
  ⟨⟨418623634, 603979776⟩, 26, [], 26⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418623634 603979776 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 181706 (mod 262144): B = 418651282 (mod 603979776), clock 26, endpoint 9946010 + 14348907 z. -/
def route848 : Chain :=
  ⟨⟨418651282, 603979776⟩, 26, [], 26⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418651282 603979776 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 181827 (mod 262144): B = 418930066 (mod 603979776), clock 26, endpoint 29857898 + 43046721 z. -/
def route849 : Chain :=
  ⟨⟨418930066, 603979776⟩, 26, [], 26⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418930066 603979776 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 181906 (mod 262144): B = 419112082 (mod 603979776), clock 26, endpoint 3318986 + 4782969 z. -/
def route850 : Chain :=
  ⟨⟨419112082, 603979776⟩, 26, [], 26⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419112082 603979776 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 182012 (mod 262144): B = 419356306 (mod 603979776), clock 26, endpoint 9962759 + 14348907 z. -/
def route851 : Chain :=
  ⟨⟨419356306, 603979776⟩, 26, [], 26⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419356306 603979776 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 182024 (mod 262144): B = 419383954 (mod 603979776), clock 26, endpoint 9963416 + 14348907 z. -/
def route852 : Chain :=
  ⟨⟨419383954, 603979776⟩, 26, [], 26⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419383954 603979776 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 182458 (mod 262144): B = 420383890 (mod 603979776), clock 26, endpoint 29961515 + 43046721 z. -/
def route853 : Chain :=
  ⟨⟨420383890, 603979776⟩, 26, [], 26⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420383890 603979776 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 183154 (mod 262144): B = 421987474 (mod 603979776), clock 26, endpoint 30075806 + 43046721 z. -/
def route854 : Chain :=
  ⟨⟨421987474, 603979776⟩, 26, [], 26⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421987474 603979776 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 183185 (mod 262144): B = 422058898 (mod 603979776), clock 26, endpoint 3342323 + 4782969 z. -/
def route855 : Chain :=
  ⟨⟨422058898, 603979776⟩, 26, [], 26⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 422058898 603979776 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 184226 (mod 262144): B = 424457362 (mod 603979776), clock 26, endpoint 1120439 + 1594323 z. -/
def route856 : Chain :=
  ⟨⟨424457362, 603979776⟩, 26, [], 26⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424457362 603979776 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 184323 (mod 262144): B = 424680850 (mod 603979776), clock 26, endpoint 3363086 + 4782969 z. -/
def route857 : Chain :=
  ⟨⟨424680850, 603979776⟩, 26, [], 26⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424680850 603979776 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 184894 (mod 262144): B = 425996434 (mod 603979776), clock 26, endpoint 10120511 + 14348907 z. -/
def route858 : Chain :=
  ⟨⟨425996434, 603979776⟩, 26, [], 26⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 425996434 603979776 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 185030 (mod 262144): B = 426309778 (mod 603979776), clock 26, endpoint 91151588 + 129140163 z. -/
def route859 : Chain :=
  ⟨⟨426309778, 603979776⟩, 26, [], 26⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426309778 603979776 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 185298 (mod 262144): B = 426927250 (mod 603979776), clock 26, endpoint 10142624 + 14348907 z. -/
def route860 : Chain :=
  ⟨⟨426927250, 603979776⟩, 26, [], 26⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426927250 603979776 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 185518 (mod 262144): B = 427434130 (mod 603979776), clock 26, endpoint 91391996 + 129140163 z. -/
def route861 : Chain :=
  ⟨⟨427434130, 603979776⟩, 26, [], 26⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427434130 603979776 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 185554 (mod 262144): B = 427517074 (mod 603979776), clock 26, endpoint 10156637 + 14348907 z. -/
def route862 : Chain :=
  ⟨⟨427517074, 603979776⟩, 26, [], 26⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427517074 603979776 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 185606 (mod 262144): B = 427636882 (mod 603979776), clock 26, endpoint 30478448 + 43046721 z. -/
def route863 : Chain :=
  ⟨⟨427636882, 603979776⟩, 26, [], 26⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427636882 603979776 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 185663 (mod 262144): B = 427768210 (mod 603979776), clock 26, endpoint 10162604 + 14348907 z. -/
def route864 : Chain :=
  ⟨⟨427768210, 603979776⟩, 26, [], 26⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427768210 603979776 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 187071 (mod 262144): B = 431012242 (mod 603979776), clock 26, endpoint 3413225 + 4782969 z. -/
def route865 : Chain :=
  ⟨⟨431012242, 603979776⟩, 26, [], 26⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431012242 603979776 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 187338 (mod 262144): B = 431627410 (mod 603979776), clock 26, endpoint 10254287 + 14348907 z. -/
def route866 : Chain :=
  ⟨⟨431627410, 603979776⟩, 26, [], 26⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431627410 603979776 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 187369 (mod 262144): B = 431698834 (mod 603979776), clock 26, endpoint 30767951 + 43046721 z. -/
def route867 : Chain :=
  ⟨⟨431698834, 603979776⟩, 26, [], 26⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431698834 603979776 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 187418 (mod 262144): B = 431811730 (mod 603979776), clock 26, endpoint 30775997 + 43046721 z. -/
def route868 : Chain :=
  ⟨⟨431811730, 603979776⟩, 26, [], 26⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431811730 603979776 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 187586 (mod 262144): B = 432198802 (mod 603979776), clock 26, endpoint 3422621 + 4782969 z. -/
def route869 : Chain :=
  ⟨⟨432198802, 603979776⟩, 26, [], 26⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 432198802 603979776 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 188664 (mod 262144): B = 434682514 (mod 603979776), clock 26, endpoint 30980603 + 43046721 z. -/
def route870 : Chain :=
  ⟨⟨434682514, 603979776⟩, 26, [], 26⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434682514 603979776 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 188721 (mod 262144): B = 434813842 (mod 603979776), clock 26, endpoint 3443330 + 4782969 z. -/
def route871 : Chain :=
  ⟨⟨434813842, 603979776⟩, 26, [], 26⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434813842 603979776 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 188722 (mod 262144): B = 434816146 (mod 603979776), clock 26, endpoint 3443348 + 4782969 z. -/
def route872 : Chain :=
  ⟨⟨434816146, 603979776⟩, 26, [], 26⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434816146 603979776 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 188774 (mod 262144): B = 434935954 (mod 603979776), clock 26, endpoint 30998666 + 43046721 z. -/
def route873 : Chain :=
  ⟨⟨434935954, 603979776⟩, 26, [], 26⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434935954 603979776 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 188878 (mod 262144): B = 435175570 (mod 603979776), clock 26, endpoint 93047231 + 129140163 z. -/
def route874 : Chain :=
  ⟨⟨435175570, 603979776⟩, 26, [], 26⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435175570 603979776 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 189091 (mod 262144): B = 435666322 (mod 603979776), clock 26, endpoint 31050722 + 43046721 z. -/
def route875 : Chain :=
  ⟨⟨435666322, 603979776⟩, 26, [], 26⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435666322 603979776 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 189327 (mod 262144): B = 436210066 (mod 603979776), clock 26, endpoint 10363160 + 14348907 z. -/
def route876 : Chain :=
  ⟨⟨436210066, 603979776⟩, 26, [], 26⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436210066 603979776 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 189384 (mod 262144): B = 436341394 (mod 603979776), clock 26, endpoint 31098836 + 43046721 z. -/
def route877 : Chain :=
  ⟨⟨436341394, 603979776⟩, 26, [], 26⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436341394 603979776 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 189670 (mod 262144): B = 437000338 (mod 603979776), clock 26, endpoint 31145798 + 43046721 z. -/
def route878 : Chain :=
  ⟨⟨437000338, 603979776⟩, 26, [], 26⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437000338 603979776 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 190246 (mod 262144): B = 438327442 (mod 603979776), clock 26, endpoint 93721151 + 129140163 z. -/
def route879 : Chain :=
  ⟨⟨438327442, 603979776⟩, 26, [], 26⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438327442 603979776 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 190563 (mod 262144): B = 439057810 (mod 603979776), clock 26, endpoint 10430813 + 14348907 z. -/
def route880 : Chain :=
  ⟨⟨439057810, 603979776⟩, 26, [], 26⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439057810 603979776 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 190686 (mod 262144): B = 439341202 (mod 603979776), clock 26, endpoint 93937907 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨439341202, 603979776⟩, 26, [], 26⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439341202 603979776 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 191176 (mod 262144): B = 440470162 (mod 603979776), clock 26, endpoint 3488123 + 4782969 z. -/
def route882 : Chain :=
  ⟨⟨440470162, 603979776⟩, 26, [], 26⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440470162 603979776 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 191874 (mod 262144): B = 442078354 (mod 603979776), clock 26, endpoint 3500858 + 4782969 z. -/
def route883 : Chain :=
  ⟨⟨442078354, 603979776⟩, 26, [], 26⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442078354 603979776 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 192933 (mod 262144): B = 444518290 (mod 603979776), clock 26, endpoint 10560539 + 14348907 z. -/
def route884 : Chain :=
  ⟨⟨444518290, 603979776⟩, 26, [], 26⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444518290 603979776 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 193030 (mod 262144): B = 444741778 (mod 603979776), clock 26, endpoint 10565849 + 14348907 z. -/
def route885 : Chain :=
  ⟨⟨444741778, 603979776⟩, 26, [], 26⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444741778 603979776 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 193120 (mod 262144): B = 444949138 (mod 603979776), clock 26, endpoint 3523592 + 4782969 z. -/
def route886 : Chain :=
  ⟨⟨444949138, 603979776⟩, 26, [], 26⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444949138 603979776 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 193178 (mod 262144): B = 445082770 (mod 603979776), clock 26, endpoint 95165543 + 129140163 z. -/
def route887 : Chain :=
  ⟨⟨445082770, 603979776⟩, 26, [], 26⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445082770 603979776 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 193379 (mod 262144): B = 445545874 (mod 603979776), clock 26, endpoint 31754855 + 43046721 z. -/
def route888 : Chain :=
  ⟨⟨445545874, 603979776⟩, 26, [], 26⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445545874 603979776 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 193398 (mod 262144): B = 445589650 (mod 603979776), clock 26, endpoint 857465291 + 1162261467 z. -/
def route889 : Chain :=
  ⟨⟨445589650, 603979776⟩, 26, [], 26⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445589650 603979776 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 193978 (mod 262144): B = 446925970 (mod 603979776), clock 26, endpoint 31853216 + 43046721 z. -/
def route890 : Chain :=
  ⟨⟨446925970, 603979776⟩, 26, [], 26⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446925970 603979776 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 194424 (mod 262144): B = 447953554 (mod 603979776), clock 26, endpoint 95779361 + 129140163 z. -/
def route891 : Chain :=
  ⟨⟨447953554, 603979776⟩, 26, [], 26⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447953554 603979776 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 194536 (mod 262144): B = 448211602 (mod 603979776), clock 26, endpoint 31944845 + 43046721 z. -/
def route892 : Chain :=
  ⟨⟨448211602, 603979776⟩, 26, [], 26⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448211602 603979776 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 194606 (mod 262144): B = 448372882 (mod 603979776), clock 26, endpoint 10652114 + 14348907 z. -/
def route893 : Chain :=
  ⟨⟨448372882, 603979776⟩, 26, [], 26⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448372882 603979776 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 195107 (mod 262144): B = 449527186 (mod 603979776), clock 26, endpoint 10679537 + 14348907 z. -/
def route894 : Chain :=
  ⟨⟨449527186, 603979776⟩, 26, [], 26⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449527186 603979776 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 195254 (mod 262144): B = 449865874 (mod 603979776), clock 26, endpoint 10687583 + 14348907 z. -/
def route895 : Chain :=
  ⟨⟨449865874, 603979776⟩, 26, [], 26⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449865874 603979776 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 195979 (mod 262144): B = 451536274 (mod 603979776), clock 26, endpoint 3575756 + 4782969 z. -/
def route896 : Chain :=
  ⟨⟨451536274, 603979776⟩, 26, [], 26⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451536274 603979776 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 196146 (mod 262144): B = 451921042 (mod 603979776), clock 26, endpoint 96627674 + 129140163 z. -/
def route897 : Chain :=
  ⟨⟨451921042, 603979776⟩, 26, [], 26⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451921042 603979776 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 196234 (mod 262144): B = 452123794 (mod 603979776), clock 26, endpoint 3580409 + 4782969 z. -/
def route898 : Chain :=
  ⟨⟨452123794, 603979776⟩, 26, [], 26⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452123794 603979776 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 196390 (mod 262144): B = 452483218 (mod 603979776), clock 26, endpoint 10749764 + 14348907 z. -/
def route899 : Chain :=
  ⟨⟨452483218, 603979776⟩, 26, [], 26⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452483218 603979776 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 196530 (mod 262144): B = 452805778 (mod 603979776), clock 26, endpoint 32272283 + 43046721 z. -/
def route900 : Chain :=
  ⟨⟨452805778, 603979776⟩, 26, [], 26⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452805778 603979776 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 196678 (mod 262144): B = 453146770 (mod 603979776), clock 26, endpoint 290669249 + 387420489 z. -/
def route901 : Chain :=
  ⟨⟨453146770, 603979776⟩, 26, [], 26⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453146770 603979776 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 196690 (mod 262144): B = 453174418 (mod 603979776), clock 26, endpoint 32298554 + 43046721 z. -/
def route902 : Chain :=
  ⟨⟨453174418, 603979776⟩, 26, [], 26⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 453174418 603979776 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 197188 (mod 262144): B = 454321810 (mod 603979776), clock 26, endpoint 3597815 + 4782969 z. -/
def route903 : Chain :=
  ⟨⟨454321810, 603979776⟩, 26, [], 26⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454321810 603979776 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 197246 (mod 262144): B = 454455442 (mod 603979776), clock 26, endpoint 97169564 + 129140163 z. -/
def route904 : Chain :=
  ⟨⟨454455442, 603979776⟩, 26, [], 26⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454455442 603979776 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 198381 (mod 262144): B = 457070482 (mod 603979776), clock 26, endpoint 10858745 + 14348907 z. -/
def route905 : Chain :=
  ⟨⟨457070482, 603979776⟩, 26, [], 26⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457070482 603979776 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 198712 (mod 262144): B = 457833106 (mod 603979776), clock 26, endpoint 881025842 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨457833106, 603979776⟩, 26, [], 26⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457833106 603979776 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 199057 (mod 262144): B = 458627986 (mod 603979776), clock 26, endpoint 3631916 + 4782969 z. -/
def route907 : Chain :=
  ⟨⟨458627986, 603979776⟩, 26, [], 26⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458627986 603979776 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 199322 (mod 262144): B = 459238546 (mod 603979776), clock 26, endpoint 10910252 + 14348907 z. -/
def route908 : Chain :=
  ⟨⟨459238546, 603979776⟩, 26, [], 26⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459238546 603979776 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 199387 (mod 262144): B = 459388306 (mod 603979776), clock 26, endpoint 3637937 + 4782969 z. -/
def route909 : Chain :=
  ⟨⟨459388306, 603979776⟩, 26, [], 26⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459388306 603979776 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 199717 (mod 262144): B = 460148626 (mod 603979776), clock 26, endpoint 3643958 + 4782969 z. -/
def route910 : Chain :=
  ⟨⟨460148626, 603979776⟩, 26, [], 26⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460148626 603979776 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 199738 (mod 262144): B = 460197010 (mod 603979776), clock 26, endpoint 98397200 + 129140163 z. -/
def route911 : Chain :=
  ⟨⟨460197010, 603979776⟩, 26, [], 26⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460197010 603979776 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 199850 (mod 262144): B = 460455058 (mod 603979776), clock 26, endpoint 32817458 + 43046721 z. -/
def route912 : Chain :=
  ⟨⟨460455058, 603979776⟩, 26, [], 26⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460455058 603979776 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 199920 (mod 262144): B = 460616338 (mod 603979776), clock 26, endpoint 10942985 + 14348907 z. -/
def route913 : Chain :=
  ⟨⟨460616338, 603979776⟩, 26, [], 26⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460616338 603979776 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 200083 (mod 262144): B = 460991890 (mod 603979776), clock 26, endpoint 3650636 + 4782969 z. -/
def route914 : Chain :=
  ⟨⟨460991890, 603979776⟩, 26, [], 26⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460991890 603979776 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 200558 (mod 262144): B = 462086290 (mod 603979776), clock 26, endpoint 3659303 + 4782969 z. -/
def route915 : Chain :=
  ⟨⟨462086290, 603979776⟩, 26, [], 26⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462086290 603979776 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 200568 (mod 262144): B = 462109330 (mod 603979776), clock 26, endpoint 10978454 + 14348907 z. -/
def route916 : Chain :=
  ⟨⟨462109330, 603979776⟩, 26, [], 26⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462109330 603979776 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 200910 (mod 262144): B = 462897298 (mod 603979776), clock 26, endpoint 10997174 + 14348907 z. -/
def route917 : Chain :=
  ⟨⟨462897298, 603979776⟩, 26, [], 26⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462897298 603979776 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 201218 (mod 262144): B = 463606930 (mod 603979776), clock 26, endpoint 3671345 + 4782969 z. -/
def route918 : Chain :=
  ⟨⟨463606930, 603979776⟩, 26, [], 26⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463606930 603979776 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 201312 (mod 262144): B = 463823506 (mod 603979776), clock 26, endpoint 11019179 + 14348907 z. -/
def route919 : Chain :=
  ⟨⟨463823506, 603979776⟩, 26, [], 26⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463823506 603979776 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 201366 (mod 262144): B = 463947922 (mod 603979776), clock 26, endpoint 3674045 + 4782969 z. -/
def route920 : Chain :=
  ⟨⟨463947922, 603979776⟩, 26, [], 26⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463947922 603979776 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 201548 (mod 262144): B = 464367250 (mod 603979776), clock 26, endpoint 3677366 + 4782969 z. -/
def route921 : Chain :=
  ⟨⟨464367250, 603979776⟩, 26, [], 26⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464367250 603979776 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 201586 (mod 262144): B = 464454802 (mod 603979776), clock 26, endpoint 3678059 + 4782969 z. -/
def route922 : Chain :=
  ⟨⟨464454802, 603979776⟩, 26, [], 26⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464454802 603979776 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 201841 (mod 262144): B = 465042322 (mod 603979776), clock 26, endpoint 3682712 + 4782969 z. -/
def route923 : Chain :=
  ⟨⟨465042322, 603979776⟩, 26, [], 26⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465042322 603979776 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 201916 (mod 262144): B = 465215122 (mod 603979776), clock 26, endpoint 3684080 + 4782969 z. -/
def route924 : Chain :=
  ⟨⟨465215122, 603979776⟩, 26, [], 26⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465215122 603979776 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 201955 (mod 262144): B = 465304978 (mod 603979776), clock 26, endpoint 298468091 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨465304978, 603979776⟩, 26, [], 26⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465304978 603979776 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 202120 (mod 262144): B = 465685138 (mod 603979776), clock 26, endpoint 99570647 + 129140163 z. -/
def route926 : Chain :=
  ⟨⟨465685138, 603979776⟩, 26, [], 26⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465685138 603979776 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 202134 (mod 262144): B = 465717394 (mod 603979776), clock 26, endpoint 3688058 + 4782969 z. -/
def route927 : Chain :=
  ⟨⟨465717394, 603979776⟩, 26, [], 26⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465717394 603979776 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 202790 (mod 262144): B = 467228818 (mod 603979776), clock 26, endpoint 33300236 + 43046721 z. -/
def route928 : Chain :=
  ⟨⟨467228818, 603979776⟩, 26, [], 26⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467228818 603979776 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 203235 (mod 262144): B = 468254098 (mod 603979776), clock 26, endpoint 3708146 + 4782969 z. -/
def route929 : Chain :=
  ⟨⟨468254098, 603979776⟩, 26, [], 26⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468254098 603979776 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 204026 (mod 262144): B = 470076562 (mod 603979776), clock 26, endpoint 904586393 + 1162261467 z. -/
def route930 : Chain :=
  ⟨⟨470076562, 603979776⟩, 26, [], 26⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470076562 603979776 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 204371 (mod 262144): B = 470871442 (mod 603979776), clock 26, endpoint 3728873 + 4782969 z. -/
def route931 : Chain :=
  ⟨⟨470871442, 603979776⟩, 26, [], 26⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 470871442 603979776 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 204510 (mod 262144): B = 471191698 (mod 603979776), clock 26, endpoint 302244095 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨471191698, 603979776⟩, 26, [], 26⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471191698 603979776 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 204611 (mod 262144): B = 471424402 (mod 603979776), clock 26, endpoint 11199755 + 14348907 z. -/
def route933 : Chain :=
  ⟨⟨471424402, 603979776⟩, 26, [], 26⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471424402 603979776 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 204630 (mod 262144): B = 471468178 (mod 603979776), clock 26, endpoint 33602384 + 43046721 z. -/
def route934 : Chain :=
  ⟨⟨471468178, 603979776⟩, 26, [], 26⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471468178 603979776 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 205104 (mod 262144): B = 472560274 (mod 603979776), clock 26, endpoint 3742247 + 4782969 z. -/
def route935 : Chain :=
  ⟨⟨472560274, 603979776⟩, 26, [], 26⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472560274 603979776 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 205234 (mod 262144): B = 472859794 (mod 603979776), clock 26, endpoint 11233856 + 14348907 z. -/
def route936 : Chain :=
  ⟨⟨472859794, 603979776⟩, 26, [], 26⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472859794 603979776 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 205274 (mod 262144): B = 472951954 (mod 603979776), clock 26, endpoint 33708134 + 43046721 z. -/
def route937 : Chain :=
  ⟨⟨472951954, 603979776⟩, 26, [], 26⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472951954 603979776 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 205326 (mod 262144): B = 473071762 (mod 603979776), clock 26, endpoint 33716675 + 43046721 z. -/
def route938 : Chain :=
  ⟨⟨473071762, 603979776⟩, 26, [], 26⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473071762 603979776 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 205617 (mod 262144): B = 473742226 (mod 603979776), clock 26, endpoint 3751607 + 4782969 z. -/
def route939 : Chain :=
  ⟨⟨473742226, 603979776⟩, 26, [], 26⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473742226 603979776 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 205882 (mod 262144): B = 474352786 (mod 603979776), clock 26, endpoint 11269325 + 14348907 z. -/
def route940 : Chain :=
  ⟨⟨474352786, 603979776⟩, 26, [], 26⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474352786 603979776 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 205950 (mod 262144): B = 474509458 (mod 603979776), clock 26, endpoint 304372262 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨474509458, 603979776⟩, 26, [], 26⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474509458 603979776 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 206321 (mod 262144): B = 475364242 (mod 603979776), clock 26, endpoint 1254818 + 1594323 z. -/
def route942 : Chain :=
  ⟨⟨475364242, 603979776⟩, 26, [], 26⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475364242 603979776 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 206532 (mod 262144): B = 475850386 (mod 603979776), clock 26, endpoint 3768302 + 4782969 z. -/
def route943 : Chain :=
  ⟨⟨475850386, 603979776⟩, 26, [], 26⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475850386 603979776 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 206680 (mod 262144): B = 476191378 (mod 603979776), clock 26, endpoint 3771002 + 4782969 z. -/
def route944 : Chain :=
  ⟨⟨476191378, 603979776⟩, 26, [], 26⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476191378 603979776 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 206774 (mod 262144): B = 476407954 (mod 603979776), clock 26, endpoint 101863352 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨476407954, 603979776⟩, 26, [], 26⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476407954 603979776 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 207103 (mod 262144): B = 477165970 (mod 603979776), clock 26, endpoint 11336159 + 14348907 z. -/
def route946 : Chain :=
  ⟨⟨477165970, 603979776⟩, 26, [], 26⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477165970 603979776 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 207155 (mod 262144): B = 477285778 (mod 603979776), clock 26, endpoint 3779669 + 4782969 z. -/
def route947 : Chain :=
  ⟨⟨477285778, 603979776⟩, 26, [], 26⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477285778 603979776 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 207208 (mod 262144): B = 477407890 (mod 603979776), clock 26, endpoint 34025717 + 43046721 z. -/
def route948 : Chain :=
  ⟨⟨477407890, 603979776⟩, 26, [], 26⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477407890 603979776 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 207299 (mod 262144): B = 477617554 (mod 603979776), clock 26, endpoint 11346887 + 14348907 z. -/
def route949 : Chain :=
  ⟨⟨477617554, 603979776⟩, 26, [], 26⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477617554 603979776 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 207434 (mod 262144): B = 477928594 (mod 603979776), clock 26, endpoint 102188486 + 129140163 z. -/
def route950 : Chain :=
  ⟨⟨477928594, 603979776⟩, 26, [], 26⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477928594 603979776 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 207448 (mod 262144): B = 477960850 (mod 603979776), clock 26, endpoint 3785015 + 4782969 z. -/
def route951 : Chain :=
  ⟨⟨477960850, 603979776⟩, 26, [], 26⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477960850 603979776 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 207451 (mod 262144): B = 477967762 (mod 603979776), clock 26, endpoint 34065623 + 43046721 z. -/
def route952 : Chain :=
  ⟨⟨477967762, 603979776⟩, 26, [], 26⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477967762 603979776 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 207816 (mod 262144): B = 478808722 (mod 603979776), clock 26, endpoint 3791729 + 4782969 z. -/
def route953 : Chain :=
  ⟨⟨478808722, 603979776⟩, 26, [], 26⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 478808722 603979776 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 207998 (mod 262144): B = 479228050 (mod 603979776), clock 26, endpoint 34155443 + 43046721 z. -/
def route954 : Chain :=
  ⟨⟨479228050, 603979776⟩, 26, [], 26⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479228050 603979776 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 208019 (mod 262144): B = 479276434 (mod 603979776), clock 26, endpoint 11386298 + 14348907 z. -/
def route955 : Chain :=
  ⟨⟨479276434, 603979776⟩, 26, [], 26⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479276434 603979776 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 208034 (mod 262144): B = 479310994 (mod 603979776), clock 26, endpoint 3795707 + 4782969 z. -/
def route956 : Chain :=
  ⟨⟨479310994, 603979776⟩, 26, [], 26⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479310994 603979776 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 208104 (mod 262144): B = 479472274 (mod 603979776), clock 26, endpoint 34172849 + 43046721 z. -/
def route957 : Chain :=
  ⟨⟨479472274, 603979776⟩, 26, [], 26⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479472274 603979776 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 208218 (mod 262144): B = 479734930 (mod 603979776), clock 26, endpoint 34191569 + 43046721 z. -/
def route958 : Chain :=
  ⟨⟨479734930, 603979776⟩, 26, [], 26⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479734930 603979776 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 208264 (mod 262144): B = 479840914 (mod 603979776), clock 26, endpoint 11399708 + 14348907 z. -/
def route959 : Chain :=
  ⟨⟨479840914, 603979776⟩, 26, [], 26⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479840914 603979776 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 208374 (mod 262144): B = 480094354 (mod 603979776), clock 26, endpoint 11405729 + 14348907 z. -/
def route960 : Chain :=
  ⟨⟨480094354, 603979776⟩, 26, [], 26⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480094354 603979776 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 208405 (mod 262144): B = 480165778 (mod 603979776), clock 26, endpoint 34222277 + 43046721 z. -/
def route961 : Chain :=
  ⟨⟨480165778, 603979776⟩, 26, [], 26⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480165778 603979776 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 208771 (mod 262144): B = 481009042 (mod 603979776), clock 26, endpoint 34282379 + 43046721 z. -/
def route962 : Chain :=
  ⟨⟨481009042, 603979776⟩, 26, [], 26⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481009042 603979776 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 209027 (mod 262144): B = 481598866 (mod 603979776), clock 26, endpoint 34324418 + 43046721 z. -/
def route963 : Chain :=
  ⟨⟨481598866, 603979776⟩, 26, [], 26⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481598866 603979776 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 209944 (mod 262144): B = 483711634 (mod 603979776), clock 26, endpoint 34474997 + 43046721 z. -/
def route964 : Chain :=
  ⟨⟨483711634, 603979776⟩, 26, [], 26⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483711634 603979776 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 209973 (mod 262144): B = 483778450 (mod 603979776), clock 26, endpoint 34479758 + 43046721 z. -/
def route965 : Chain :=
  ⟨⟨483778450, 603979776⟩, 26, [], 26⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483778450 603979776 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 210015 (mod 262144): B = 483875218 (mod 603979776), clock 26, endpoint 3831851 + 4782969 z. -/
def route966 : Chain :=
  ⟨⟨483875218, 603979776⟩, 26, [], 26⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483875218 603979776 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 210054 (mod 262144): B = 483965074 (mod 603979776), clock 26, endpoint 34493060 + 43046721 z. -/
def route967 : Chain :=
  ⟨⟨483965074, 603979776⟩, 26, [], 26⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483965074 603979776 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 210060 (mod 262144): B = 483978898 (mod 603979776), clock 26, endpoint 11498015 + 14348907 z. -/
def route968 : Chain :=
  ⟨⟨483978898, 603979776⟩, 26, [], 26⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483978898 603979776 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 210640 (mod 262144): B = 485315218 (mod 603979776), clock 26, endpoint 34589288 + 43046721 z. -/
def route969 : Chain :=
  ⟨⟨485315218, 603979776⟩, 26, [], 26⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485315218 603979776 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 210768 (mod 262144): B = 485610130 (mod 603979776), clock 26, endpoint 11536769 + 14348907 z. -/
def route970 : Chain :=
  ⟨⟨485610130, 603979776⟩, 26, [], 26⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485610130 603979776 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 211190 (mod 262144): B = 486582418 (mod 603979776), clock 26, endpoint 34679603 + 43046721 z. -/
def route971 : Chain :=
  ⟨⟨486582418, 603979776⟩, 26, [], 26⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486582418 603979776 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 211464 (mod 262144): B = 487213714 (mod 603979776), clock 26, endpoint 11574866 + 14348907 z. -/
def route972 : Chain :=
  ⟨⟨487213714, 603979776⟩, 26, [], 26⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487213714 603979776 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 211886 (mod 262144): B = 488186002 (mod 603979776), clock 26, endpoint 34793894 + 43046721 z. -/
def route973 : Chain :=
  ⟨⟨488186002, 603979776⟩, 26, [], 26⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488186002 603979776 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 211929 (mod 262144): B = 488285074 (mod 603979776), clock 26, endpoint 11600318 + 14348907 z. -/
def route974 : Chain :=
  ⟨⟨488285074, 603979776⟩, 26, [], 26⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488285074 603979776 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 212070 (mod 262144): B = 488609938 (mod 603979776), clock 26, endpoint 34824107 + 43046721 z. -/
def route975 : Chain :=
  ⟨⟨488609938, 603979776⟩, 26, [], 26⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488609938 603979776 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 212112 (mod 262144): B = 488706706 (mod 603979776), clock 26, endpoint 11610335 + 14348907 z. -/
def route976 : Chain :=
  ⟨⟨488706706, 603979776⟩, 26, [], 26⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488706706 603979776 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 212302 (mod 262144): B = 489144466 (mod 603979776), clock 26, endpoint 34862204 + 43046721 z. -/
def route977 : Chain :=
  ⟨⟨489144466, 603979776⟩, 26, [], 26⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489144466 603979776 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 212739 (mod 262144): B = 490151314 (mod 603979776), clock 26, endpoint 1293851 + 1594323 z. -/
def route978 : Chain :=
  ⟨⟨490151314, 603979776⟩, 26, [], 26⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490151314 603979776 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 212968 (mod 262144): B = 490678930 (mod 603979776), clock 26, endpoint 104914703 + 129140163 z. -/
def route979 : Chain :=
  ⟨⟨490678930, 603979776⟩, 26, [], 26⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490678930 603979776 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 213040 (mod 262144): B = 490844818 (mod 603979776), clock 26, endpoint 11661131 + 14348907 z. -/
def route980 : Chain :=
  ⟨⟨490844818, 603979776⟩, 26, [], 26⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490844818 603979776 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 213418 (mod 262144): B = 491715730 (mod 603979776), clock 26, endpoint 35045462 + 43046721 z. -/
def route981 : Chain :=
  ⟨⟨491715730, 603979776⟩, 26, [], 26⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 491715730 603979776 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 213578 (mod 262144): B = 492084370 (mod 603979776), clock 26, endpoint 11690579 + 14348907 z. -/
def route982 : Chain :=
  ⟨⟨492084370, 603979776⟩, 26, [], 26⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492084370 603979776 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 213658 (mod 262144): B = 492268690 (mod 603979776), clock 26, endpoint 35084873 + 43046721 z. -/
def route983 : Chain :=
  ⟨⟨492268690, 603979776⟩, 26, [], 26⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492268690 603979776 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 213688 (mod 262144): B = 492337810 (mod 603979776), clock 26, endpoint 11696600 + 14348907 z. -/
def route984 : Chain :=
  ⟨⟨492337810, 603979776⟩, 26, [], 26⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492337810 603979776 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 213809 (mod 262144): B = 492616594 (mod 603979776), clock 26, endpoint 11703224 + 14348907 z. -/
def route985 : Chain :=
  ⟨⟨492616594, 603979776⟩, 26, [], 26⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492616594 603979776 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 214193 (mod 262144): B = 493501330 (mod 603979776), clock 26, endpoint 3908081 + 4782969 z. -/
def route986 : Chain :=
  ⟨⟨493501330, 603979776⟩, 26, [], 26⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493501330 603979776 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 214286 (mod 262144): B = 493715602 (mod 603979776), clock 26, endpoint 11729333 + 14348907 z. -/
def route987 : Chain :=
  ⟨⟨493715602, 603979776⟩, 26, [], 26⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493715602 603979776 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 214321 (mod 262144): B = 493796242 (mod 603979776), clock 26, endpoint 11731250 + 14348907 z. -/
def route988 : Chain :=
  ⟨⟨493796242, 603979776⟩, 26, [], 26⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493796242 603979776 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 214706 (mod 262144): B = 494683282 (mod 603979776), clock 26, endpoint 3917441 + 4782969 z. -/
def route989 : Chain :=
  ⟨⟨494683282, 603979776⟩, 26, [], 26⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494683282 603979776 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 214904 (mod 262144): B = 495139474 (mod 603979776), clock 26, endpoint 35289479 + 43046721 z. -/
def route990 : Chain :=
  ⟨⟨495139474, 603979776⟩, 26, [], 26⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495139474 603979776 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 214962 (mod 262144): B = 495273106 (mod 603979776), clock 26, endpoint 3922112 + 4782969 z. -/
def route991 : Chain :=
  ⟨⟨495273106, 603979776⟩, 26, [], 26⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495273106 603979776 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 215231 (mod 262144): B = 495892882 (mod 603979776), clock 26, endpoint 1309007 + 1594323 z. -/
def route992 : Chain :=
  ⟨⟨495892882, 603979776⟩, 26, [], 26⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495892882 603979776 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 215862 (mod 262144): B = 497346706 (mod 603979776), clock 26, endpoint 11815598 + 14348907 z. -/
def route993 : Chain :=
  ⟨⟨497346706, 603979776⟩, 26, [], 26⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497346706 603979776 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 216070 (mod 262144): B = 497825938 (mod 603979776), clock 26, endpoint 11826983 + 14348907 z. -/
def route994 : Chain :=
  ⟨⟨497825938, 603979776⟩, 26, [], 26⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497825938 603979776 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 216363 (mod 262144): B = 498501010 (mod 603979776), clock 26, endpoint 1315892 + 1594323 z. -/
def route995 : Chain :=
  ⟨⟨498501010, 603979776⟩, 26, [], 26⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498501010 603979776 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 216486 (mod 262144): B = 498784402 (mod 603979776), clock 26, endpoint 106647779 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨498784402, 603979776⟩, 26, [], 26⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498784402 603979776 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 216504 (mod 262144): B = 498825874 (mod 603979776), clock 26, endpoint 35552216 + 43046721 z. -/
def route997 : Chain :=
  ⟨⟨498825874, 603979776⟩, 26, [], 26⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498825874 603979776 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 216770 (mod 262144): B = 499438738 (mod 603979776), clock 26, endpoint 1318367 + 1594323 z. -/
def route998 : Chain :=
  ⟨⟨499438738, 603979776⟩, 26, [], 26⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499438738 603979776 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 216778 (mod 262144): B = 499457170 (mod 603979776), clock 26, endpoint 11865737 + 14348907 z. -/
def route999 : Chain :=
  ⟨⟨499457170, 603979776⟩, 26, [], 26⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 499457170 603979776 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 217160 (mod 262144): B = 500337298 (mod 603979776), clock 26, endpoint 3962216 + 4782969 z. -/
def route1000 : Chain :=
  ⟨⟨500337298, 603979776⟩, 26, [], 26⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500337298 603979776 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 217225 (mod 262144): B = 500487058 (mod 603979776), clock 26, endpoint 35670611 + 43046721 z. -/
def route1001 : Chain :=
  ⟨⟨500487058, 603979776⟩, 26, [], 26⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500487058 603979776 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 217379 (mod 262144): B = 500841874 (mod 603979776), clock 26, endpoint 3966212 + 4782969 z. -/
def route1002 : Chain :=
  ⟨⟨500841874, 603979776⟩, 26, [], 26⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500841874 603979776 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 217467 (mod 262144): B = 501044626 (mod 603979776), clock 26, endpoint 1322606 + 1594323 z. -/
def route1003 : Chain :=
  ⟨⟨501044626, 603979776⟩, 26, [], 26⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501044626 603979776 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 217731 (mod 262144): B = 501652882 (mod 603979776), clock 26, endpoint 11917901 + 14348907 z. -/
def route1004 : Chain :=
  ⟨⟨501652882, 603979776⟩, 26, [], 26⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501652882 603979776 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 218019 (mod 262144): B = 502316434 (mod 603979776), clock 26, endpoint 35800994 + 43046721 z. -/
def route1005 : Chain :=
  ⟨⟨502316434, 603979776⟩, 26, [], 26⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502316434 603979776 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 218062 (mod 262144): B = 502415506 (mod 603979776), clock 26, endpoint 107424164 + 129140163 z. -/
def route1006 : Chain :=
  ⟨⟨502415506, 603979776⟩, 26, [], 26⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502415506 603979776 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 218282 (mod 262144): B = 502922386 (mod 603979776), clock 26, endpoint 107532542 + 129140163 z. -/
def route1007 : Chain :=
  ⟨⟨502922386, 603979776⟩, 26, [], 26⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 502922386 603979776 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 218684 (mod 262144): B = 503848594 (mod 603979776), clock 26, endpoint 11970065 + 14348907 z. -/
def route1008 : Chain :=
  ⟨⟨503848594, 603979776⟩, 26, [], 26⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503848594 603979776 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 218737 (mod 262144): B = 503970706 (mod 603979776), clock 26, endpoint 3990989 + 4782969 z. -/
def route1009 : Chain :=
  ⟨⟨503970706, 603979776⟩, 26, [], 26⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503970706 603979776 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 219002 (mod 262144): B = 504581266 (mod 603979776), clock 26, endpoint 11987471 + 14348907 z. -/
def route1010 : Chain :=
  ⟨⟨504581266, 603979776⟩, 26, [], 26⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 504581266 603979776 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 219417 (mod 262144): B = 505537426 (mod 603979776), clock 26, endpoint 12010187 + 14348907 z. -/
def route1011 : Chain :=
  ⟨⟨505537426, 603979776⟩, 26, [], 26⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505537426 603979776 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 219600 (mod 262144): B = 505959058 (mod 603979776), clock 26, endpoint 12020204 + 14348907 z. -/
def route1012 : Chain :=
  ⟨⟨505959058, 603979776⟩, 26, [], 26⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505959058 603979776 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 219674 (mod 262144): B = 506129554 (mod 603979776), clock 26, endpoint 12024254 + 14348907 z. -/
def route1013 : Chain :=
  ⟨⟨506129554, 603979776⟩, 26, [], 26⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506129554 603979776 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 219930 (mod 262144): B = 506719378 (mod 603979776), clock 26, endpoint 12038267 + 14348907 z. -/
def route1014 : Chain :=
  ⟨⟨506719378, 603979776⟩, 26, [], 26⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506719378 603979776 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 220218 (mod 262144): B = 507382930 (mod 603979776), clock 26, endpoint 36162092 + 43046721 z. -/
def route1015 : Chain :=
  ⟨⟨507382930, 603979776⟩, 26, [], 26⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507382930 603979776 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 220252 (mod 262144): B = 507461266 (mod 603979776), clock 26, endpoint 1339544 + 1594323 z. -/
def route1016 : Chain :=
  ⟨⟨507461266, 603979776⟩, 26, [], 26⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507461266 603979776 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 220898 (mod 262144): B = 508949650 (mod 603979776), clock 26, endpoint 4030418 + 4782969 z. -/
def route1017 : Chain :=
  ⟨⟨508949650, 603979776⟩, 26, [], 26⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508949650 603979776 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 220899 (mod 262144): B = 508951954 (mod 603979776), clock 26, endpoint 4030436 + 4782969 z. -/
def route1018 : Chain :=
  ⟨⟨508951954, 603979776⟩, 26, [], 26⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508951954 603979776 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 220920 (mod 262144): B = 509000338 (mod 603979776), clock 26, endpoint 12092456 + 14348907 z. -/
def route1019 : Chain :=
  ⟨⟨509000338, 603979776⟩, 26, [], 26⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509000338 603979776 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 221176 (mod 262144): B = 509590162 (mod 603979776), clock 26, endpoint 12106469 + 14348907 z. -/
def route1020 : Chain :=
  ⟨⟨509590162, 603979776⟩, 26, [], 26⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509590162 603979776 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 221338 (mod 262144): B = 509963410 (mod 603979776), clock 26, endpoint 36346007 + 43046721 z. -/
def route1021 : Chain :=
  ⟨⟨509963410, 603979776⟩, 26, [], 26⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 509963410 603979776 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 221506 (mod 262144): B = 510350482 (mod 603979776), clock 26, endpoint 12124532 + 14348907 z. -/
def route1022 : Chain :=
  ⟨⟨510350482, 603979776⟩, 26, [], 26⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510350482 603979776 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 221762 (mod 262144): B = 510940306 (mod 603979776), clock 26, endpoint 12138545 + 14348907 z. -/
def route1023 : Chain :=
  ⟨⟨510940306, 603979776⟩, 26, [], 26⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510940306 603979776 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 221800 (mod 262144): B = 511027858 (mod 603979776), clock 26, endpoint 109265618 + 129140163 z. -/
def route1024 : Chain :=
  ⟨⟨511027858, 603979776⟩, 26, [], 26⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511027858 603979776 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 221818 (mod 262144): B = 511069330 (mod 603979776), clock 26, endpoint 36424829 + 43046721 z. -/
def route1025 : Chain :=
  ⟨⟨511069330, 603979776⟩, 26, [], 26⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511069330 603979776 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 221820 (mod 262144): B = 511073938 (mod 603979776), clock 26, endpoint 12141719 + 14348907 z. -/
def route1026 : Chain :=
  ⟨⟨511073938, 603979776⟩, 26, [], 26⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511073938 603979776 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 222107 (mod 262144): B = 511735186 (mod 603979776), clock 26, endpoint 4052477 + 4782969 z. -/
def route1027 : Chain :=
  ⟨⟨511735186, 603979776⟩, 26, [], 26⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511735186 603979776 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 222584 (mod 262144): B = 512834194 (mod 603979776), clock 26, endpoint 36550613 + 43046721 z. -/
def route1028 : Chain :=
  ⟨⟨512834194, 603979776⟩, 26, [], 26⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512834194 603979776 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 222630 (mod 262144): B = 512940178 (mod 603979776), clock 26, endpoint 12186056 + 14348907 z. -/
def route1029 : Chain :=
  ⟨⟨512940178, 603979776⟩, 26, [], 26⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512940178 603979776 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 223154 (mod 262144): B = 514147474 (mod 603979776), clock 26, endpoint 12214739 + 14348907 z. -/
def route1030 : Chain :=
  ⟨⟨514147474, 603979776⟩, 26, [], 26⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514147474 603979776 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 223428 (mod 262144): B = 514778770 (mod 603979776), clock 26, endpoint 4076579 + 4782969 z. -/
def route1031 : Chain :=
  ⟨⟨514778770, 603979776⟩, 26, [], 26⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514778770 603979776 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 223558 (mod 262144): B = 515078290 (mod 603979776), clock 26, endpoint 12236852 + 14348907 z. -/
def route1032 : Chain :=
  ⟨⟨515078290, 603979776⟩, 26, [], 26⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515078290 603979776 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 223689 (mod 262144): B = 515380114 (mod 603979776), clock 26, endpoint 12244022 + 14348907 z. -/
def route1033 : Chain :=
  ⟨⟨515380114, 603979776⟩, 26, [], 26⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515380114 603979776 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 223758 (mod 262144): B = 515539090 (mod 603979776), clock 26, endpoint 4082600 + 4782969 z. -/
def route1034 : Chain :=
  ⟨⟨515539090, 603979776⟩, 26, [], 26⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515539090 603979776 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 224051 (mod 262144): B = 516214162 (mod 603979776), clock 26, endpoint 4087946 + 4782969 z. -/
def route1035 : Chain :=
  ⟨⟨516214162, 603979776⟩, 26, [], 26⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516214162 603979776 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 224206 (mod 262144): B = 516571282 (mod 603979776), clock 26, endpoint 12272321 + 14348907 z. -/
def route1036 : Chain :=
  ⟨⟨516571282, 603979776⟩, 26, [], 26⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516571282 603979776 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 224784 (mod 262144): B = 517902994 (mod 603979776), clock 26, endpoint 4101320 + 4782969 z. -/
def route1037 : Chain :=
  ⟨⟨517902994, 603979776⟩, 26, [], 26⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517902994 603979776 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 224914 (mod 262144): B = 518202514 (mod 603979776), clock 26, endpoint 12311075 + 14348907 z. -/
def route1038 : Chain :=
  ⟨⟨518202514, 603979776⟩, 26, [], 26⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 518202514 603979776 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 225562 (mod 262144): B = 519695506 (mod 603979776), clock 26, endpoint 12346544 + 14348907 z. -/
def route1039 : Chain :=
  ⟨⟨519695506, 603979776⟩, 26, [], 26⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519695506 603979776 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 225627 (mod 262144): B = 519845266 (mod 603979776), clock 26, endpoint 4116701 + 4782969 z. -/
def route1040 : Chain :=
  ⟨⟨519845266, 603979776⟩, 26, [], 26⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519845266 603979776 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 225672 (mod 262144): B = 519948946 (mod 603979776), clock 26, endpoint 12352565 + 14348907 z. -/
def route1041 : Chain :=
  ⟨⟨519948946, 603979776⟩, 26, [], 26⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519948946 603979776 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 225883 (mod 262144): B = 520435090 (mod 603979776), clock 26, endpoint 4121372 + 4782969 z. -/
def route1042 : Chain :=
  ⟨⟨520435090, 603979776⟩, 26, [], 26⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520435090 603979776 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 226067 (mod 262144): B = 520859026 (mod 603979776), clock 26, endpoint 4124729 + 4782969 z. -/
def route1043 : Chain :=
  ⟨⟨520859026, 603979776⟩, 26, [], 26⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520859026 603979776 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 226234 (mod 262144): B = 521243794 (mod 603979776), clock 26, endpoint 12383327 + 14348907 z. -/
def route1044 : Chain :=
  ⟨⟨521243794, 603979776⟩, 26, [], 26⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521243794 603979776 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 226490 (mod 262144): B = 521833618 (mod 603979776), clock 26, endpoint 12397340 + 14348907 z. -/
def route1045 : Chain :=
  ⟨⟨521833618, 603979776⟩, 26, [], 26⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521833618 603979776 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 226808 (mod 262144): B = 522566290 (mod 603979776), clock 26, endpoint 12414746 + 14348907 z. -/
def route1046 : Chain :=
  ⟨⟨522566290, 603979776⟩, 26, [], 26⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522566290 603979776 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 226835 (mod 262144): B = 522628498 (mod 603979776), clock 26, endpoint 4138742 + 4782969 z. -/
def route1047 : Chain :=
  ⟨⟨522628498, 603979776⟩, 26, [], 26⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522628498 603979776 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 226873 (mod 262144): B = 522716050 (mod 603979776), clock 26, endpoint 4139435 + 4782969 z. -/
def route1048 : Chain :=
  ⟨⟨522716050, 603979776⟩, 26, [], 26⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522716050 603979776 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 226946 (mod 262144): B = 522884242 (mod 603979776), clock 26, endpoint 4140767 + 4782969 z. -/
def route1049 : Chain :=
  ⟨⟨522884242, 603979776⟩, 26, [], 26⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522884242 603979776 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 227408 (mod 262144): B = 523948690 (mod 603979776), clock 26, endpoint 37342763 + 43046721 z. -/
def route1050 : Chain :=
  ⟨⟨523948690, 603979776⟩, 26, [], 26⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523948690 603979776 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 227459 (mod 262144): B = 524066194 (mod 603979776), clock 26, endpoint 4150127 + 4782969 z. -/
def route1051 : Chain :=
  ⟨⟨524066194, 603979776⟩, 26, [], 26⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 524066194 603979776 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 227898 (mod 262144): B = 525077650 (mod 603979776), clock 26, endpoint 37423226 + 43046721 z. -/
def route1052 : Chain :=
  ⟨⟨525077650, 603979776⟩, 26, [], 26⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525077650 603979776 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 227936 (mod 262144): B = 525165202 (mod 603979776), clock 26, endpoint 4158830 + 4782969 z. -/
def route1053 : Chain :=
  ⟨⟨525165202, 603979776⟩, 26, [], 26⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525165202 603979776 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 227944 (mod 262144): B = 525183634 (mod 603979776), clock 26, endpoint 12476927 + 14348907 z. -/
def route1054 : Chain :=
  ⟨⟨525183634, 603979776⟩, 26, [], 26⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 525183634 603979776 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 228323 (mod 262144): B = 526056850 (mod 603979776), clock 26, endpoint 112479050 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨526056850, 603979776⟩, 26, [], 26⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526056850 603979776 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 228451 (mod 262144): B = 526351762 (mod 603979776), clock 26, endpoint 37514036 + 43046721 z. -/
def route1056 : Chain :=
  ⟨⟨526351762, 603979776⟩, 26, [], 26⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526351762 603979776 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 228974 (mod 262144): B = 527556754 (mod 603979776), clock 26, endpoint 1392590 + 1594323 z. -/
def route1057 : Chain :=
  ⟨⟨527556754, 603979776⟩, 26, [], 26⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527556754 603979776 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 229072 (mod 262144): B = 527782546 (mod 603979776), clock 26, endpoint 4179557 + 4782969 z. -/
def route1058 : Chain :=
  ⟨⟨527782546, 603979776⟩, 26, [], 26⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527782546 603979776 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 229653 (mod 262144): B = 529121170 (mod 603979776), clock 26, endpoint 37711415 + 43046721 z. -/
def route1059 : Chain :=
  ⟨⟨529121170, 603979776⟩, 26, [], 26⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529121170 603979776 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 229695 (mod 262144): B = 529217938 (mod 603979776), clock 26, endpoint 4190924 + 4782969 z. -/
def route1060 : Chain :=
  ⟨⟨529217938, 603979776⟩, 26, [], 26⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 529217938 603979776 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 230098 (mod 262144): B = 530146450 (mod 603979776), clock 26, endpoint 4198277 + 4782969 z. -/
def route1061 : Chain :=
  ⟨⟨530146450, 603979776⟩, 26, [], 26⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530146450 603979776 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 230110 (mod 262144): B = 530174098 (mod 603979776), clock 26, endpoint 113359376 + 129140163 z. -/
def route1062 : Chain :=
  ⟨⟨530174098, 603979776⟩, 26, [], 26⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530174098 603979776 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 230318 (mod 262144): B = 530653330 (mod 603979776), clock 26, endpoint 4202291 + 4782969 z. -/
def route1063 : Chain :=
  ⟨⟨530653330, 603979776⟩, 26, [], 26⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530653330 603979776 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 230448 (mod 262144): B = 530952850 (mod 603979776), clock 26, endpoint 12613988 + 14348907 z. -/
def route1064 : Chain :=
  ⟨⟨530952850, 603979776⟩, 26, [], 26⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530952850 603979776 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 230467 (mod 262144): B = 530996626 (mod 603979776), clock 26, endpoint 37845083 + 43046721 z. -/
def route1065 : Chain :=
  ⟨⟨530996626, 603979776⟩, 26, [], 26⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 530996626 603979776 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 230611 (mod 262144): B = 531328402 (mod 603979776), clock 26, endpoint 4207637 + 4782969 z. -/
def route1066 : Chain :=
  ⟨⟨531328402, 603979776⟩, 26, [], 26⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531328402 603979776 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 230986 (mod 262144): B = 532192402 (mod 603979776), clock 26, endpoint 12643436 + 14348907 z. -/
def route1067 : Chain :=
  ⟨⟨532192402, 603979776⟩, 26, [], 26⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532192402 603979776 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 231059 (mod 262144): B = 532360594 (mod 603979776), clock 26, endpoint 12647432 + 14348907 z. -/
def route1068 : Chain :=
  ⟨⟨532360594, 603979776⟩, 26, [], 26⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532360594 603979776 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 231514 (mod 262144): B = 533408914 (mod 603979776), clock 26, endpoint 38017010 + 43046721 z. -/
def route1069 : Chain :=
  ⟨⟨533408914, 603979776⟩, 26, [], 26⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533408914 603979776 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 231620 (mod 262144): B = 533653138 (mod 603979776), clock 26, endpoint 12678140 + 14348907 z. -/
def route1070 : Chain :=
  ⟨⟨533653138, 603979776⟩, 26, [], 26⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533653138 603979776 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 231902 (mod 262144): B = 534302866 (mod 603979776), clock 26, endpoint 342726509 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨534302866, 603979776⟩, 26, [], 26⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534302866 603979776 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 232088 (mod 262144): B = 534731410 (mod 603979776), clock 26, endpoint 38111267 + 43046721 z. -/
def route1072 : Chain :=
  ⟨⟨534731410, 603979776⟩, 26, [], 26⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534731410 603979776 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 232122 (mod 262144): B = 534809746 (mod 603979776), clock 26, endpoint 12705617 + 14348907 z. -/
def route1073 : Chain :=
  ⟨⟨534809746, 603979776⟩, 26, [], 26⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534809746 603979776 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 232132 (mod 262144): B = 534832786 (mod 603979776), clock 26, endpoint 12706166 + 14348907 z. -/
def route1074 : Chain :=
  ⟨⟨534832786, 603979776⟩, 26, [], 26⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 534832786 603979776 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 232354 (mod 262144): B = 535344274 (mod 603979776), clock 26, endpoint 114464846 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨535344274, 603979776⟩, 26, [], 26⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535344274 603979776 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 232446 (mod 262144): B = 535556242 (mod 603979776), clock 26, endpoint 38170055 + 43046721 z. -/
def route1076 : Chain :=
  ⟨⟨535556242, 603979776⟩, 26, [], 26⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535556242 603979776 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 232722 (mod 262144): B = 536192146 (mod 603979776), clock 26, endpoint 38215376 + 43046721 z. -/
def route1077 : Chain :=
  ⟨⟨536192146, 603979776⟩, 26, [], 26⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536192146 603979776 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 232862 (mod 262144): B = 536514706 (mod 603979776), clock 26, endpoint 344145287 + 387420489 z. -/
def route1078 : Chain :=
  ⟨⟨536514706, 603979776⟩, 26, [], 26⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 536514706 603979776 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 233142 (mod 262144): B = 537159826 (mod 603979776), clock 26, endpoint 38284346 + 43046721 z. -/
def route1079 : Chain :=
  ⟨⟨537159826, 603979776⟩, 26, [], 26⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537159826 603979776 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 233250 (mod 262144): B = 537408658 (mod 603979776), clock 26, endpoint 4255787 + 4782969 z. -/
def route1080 : Chain :=
  ⟨⟨537408658, 603979776⟩, 26, [], 26⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537408658 603979776 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 233448 (mod 262144): B = 537864850 (mod 603979776), clock 26, endpoint 38334593 + 43046721 z. -/
def route1081 : Chain :=
  ⟨⟨537864850, 603979776⟩, 26, [], 26⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537864850 603979776 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 234018 (mod 262144): B = 539178130 (mod 603979776), clock 26, endpoint 4269800 + 4782969 z. -/
def route1082 : Chain :=
  ⟨⟨539178130, 603979776⟩, 26, [], 26⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539178130 603979776 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 234075 (mod 262144): B = 539309458 (mod 603979776), clock 26, endpoint 12812519 + 14348907 z. -/
def route1083 : Chain :=
  ⟨⟨539309458, 603979776⟩, 26, [], 26⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 539309458 603979776 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 234882 (mod 262144): B = 541168786 (mod 603979776), clock 26, endpoint 12856691 + 14348907 z. -/
def route1084 : Chain :=
  ⟨⟨541168786, 603979776⟩, 26, [], 26⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541168786 603979776 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 234910 (mod 262144): B = 541233298 (mod 603979776), clock 26, endpoint 38574668 + 43046721 z. -/
def route1085 : Chain :=
  ⟨⟨541233298, 603979776⟩, 26, [], 26⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541233298 603979776 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 235065 (mod 262144): B = 541590418 (mod 603979776), clock 26, endpoint 12866708 + 14348907 z. -/
def route1086 : Chain :=
  ⟨⟨541590418, 603979776⟩, 26, [], 26⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541590418 603979776 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 235634 (mod 262144): B = 542901394 (mod 603979776), clock 26, endpoint 38693558 + 43046721 z. -/
def route1087 : Chain :=
  ⟨⟨542901394, 603979776⟩, 26, [], 26⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542901394 603979776 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 235651 (mod 262144): B = 542940562 (mod 603979776), clock 26, endpoint 12898784 + 14348907 z. -/
def route1088 : Chain :=
  ⟨⟨542940562, 603979776⟩, 26, [], 26⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 542940562 603979776 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 235762 (mod 262144): B = 543196306 (mod 603979776), clock 26, endpoint 12904859 + 14348907 z. -/
def route1089 : Chain :=
  ⟨⟨543196306, 603979776⟩, 26, [], 26⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543196306 603979776 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 236080 (mod 262144): B = 543928978 (mod 603979776), clock 26, endpoint 12922265 + 14348907 z. -/
def route1090 : Chain :=
  ⟨⟨543928978, 603979776⟩, 26, [], 26⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543928978 603979776 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 236194 (mod 262144): B = 544191634 (mod 603979776), clock 26, endpoint 1436501 + 1594323 z. -/
def route1091 : Chain :=
  ⟨⟨544191634, 603979776⟩, 26, [], 26⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 544191634 603979776 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 237008 (mod 262144): B = 546067090 (mod 603979776), clock 26, endpoint 12973061 + 14348907 z. -/
def route1092 : Chain :=
  ⟨⟨546067090, 603979776⟩, 26, [], 26⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546067090 603979776 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 237464 (mod 262144): B = 547117714 (mod 603979776), clock 26, endpoint 116982182 + 129140163 z. -/
def route1093 : Chain :=
  ⟨⟨547117714, 603979776⟩, 26, [], 26⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547117714 603979776 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 237550 (mod 262144): B = 547315858 (mod 603979776), clock 26, endpoint 481583 + 531441 z. -/
def route1094 : Chain :=
  ⟨⟨547315858, 603979776⟩, 26, [], 26⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547315858 603979776 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 237659 (mod 262144): B = 547566994 (mod 603979776), clock 26, endpoint 1445411 + 1594323 z. -/
def route1095 : Chain :=
  ⟨⟨547566994, 603979776⟩, 26, [], 26⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547566994 603979776 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 237794 (mod 262144): B = 547878034 (mod 603979776), clock 26, endpoint 4338695 + 4782969 z. -/
def route1096 : Chain :=
  ⟨⟨547878034, 603979776⟩, 26, [], 26⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547878034 603979776 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 238542 (mod 262144): B = 549601426 (mod 603979776), clock 26, endpoint 39171080 + 43046721 z. -/
def route1097 : Chain :=
  ⟨⟨549601426, 603979776⟩, 26, [], 26⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549601426 603979776 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 238710 (mod 262144): B = 549988498 (mod 603979776), clock 26, endpoint 4355408 + 4782969 z. -/
def route1098 : Chain :=
  ⟨⟨549988498, 603979776⟩, 26, [], 26⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549988498 603979776 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 238762 (mod 262144): B = 550108306 (mod 603979776), clock 26, endpoint 39207206 + 43046721 z. -/
def route1099 : Chain :=
  ⟨⟨550108306, 603979776⟩, 26, [], 26⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550108306 603979776 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 238784 (mod 262144): B = 550158994 (mod 603979776), clock 26, endpoint 4356758 + 4782969 z. -/
def route1100 : Chain :=
  ⟨⟨550158994, 603979776⟩, 26, [], 26⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550158994 603979776 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 238803 (mod 262144): B = 550202770 (mod 603979776), clock 26, endpoint 13071314 + 14348907 z. -/
def route1101 : Chain :=
  ⟨⟨550202770, 603979776⟩, 26, [], 26⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550202770 603979776 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 238872 (mod 262144): B = 550361746 (mod 603979776), clock 26, endpoint 39225269 + 43046721 z. -/
def route1102 : Chain :=
  ⟨⟨550361746, 603979776⟩, 26, [], 26⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550361746 603979776 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 238982 (mod 262144): B = 550615186 (mod 603979776), clock 26, endpoint 39243332 + 43046721 z. -/
def route1103 : Chain :=
  ⟨⟨550615186, 603979776⟩, 26, [], 26⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550615186 603979776 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 240008 (mod 262144): B = 552979090 (mod 603979776), clock 26, endpoint 39411812 + 43046721 z. -/
def route1104 : Chain :=
  ⟨⟨552979090, 603979776⟩, 26, [], 26⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552979090 603979776 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 240326 (mod 262144): B = 553711762 (mod 603979776), clock 26, endpoint 355176272 + 387420489 z. -/
def route1105 : Chain :=
  ⟨⟨553711762, 603979776⟩, 26, [], 26⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553711762 603979776 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 240344 (mod 262144): B = 553753234 (mod 603979776), clock 26, endpoint 118400960 + 129140163 z. -/
def route1106 : Chain :=
  ⟨⟨553753234, 603979776⟩, 26, [], 26⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553753234 603979776 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 241899 (mod 262144): B = 557335954 (mod 603979776), clock 26, endpoint 4413593 + 4782969 z. -/
def route1107 : Chain :=
  ⟨⟨557335954, 603979776⟩, 26, [], 26⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557335954 603979776 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 242009 (mod 262144): B = 557589394 (mod 603979776), clock 26, endpoint 4415600 + 4782969 z. -/
def route1108 : Chain :=
  ⟨⟨557589394, 603979776⟩, 26, [], 26⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557589394 603979776 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 242322 (mod 262144): B = 558310546 (mod 603979776), clock 26, endpoint 13263932 + 14348907 z. -/
def route1109 : Chain :=
  ⟨⟨558310546, 603979776⟩, 26, [], 26⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558310546 603979776 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 242374 (mod 262144): B = 558430354 (mod 603979776), clock 26, endpoint 39800333 + 43046721 z. -/
def route1110 : Chain :=
  ⟨⟨558430354, 603979776⟩, 26, [], 26⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558430354 603979776 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 242598 (mod 262144): B = 558946450 (mod 603979776), clock 26, endpoint 358534046 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨558946450, 603979776⟩, 26, [], 26⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 558946450 603979776 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 242640 (mod 262144): B = 559043218 (mod 603979776), clock 26, endpoint 13281338 + 14348907 z. -/
def route1112 : Chain :=
  ⟨⟨559043218, 603979776⟩, 26, [], 26⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559043218 603979776 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 242725 (mod 262144): B = 559239058 (mod 603979776), clock 26, endpoint 13285991 + 14348907 z. -/
def route1113 : Chain :=
  ⟨⟨559239058, 603979776⟩, 26, [], 26⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559239058 603979776 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 242777 (mod 262144): B = 559358866 (mod 603979776), clock 26, endpoint 4429613 + 4782969 z. -/
def route1114 : Chain :=
  ⟨⟨559358866, 603979776⟩, 26, [], 26⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559358866 603979776 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 242888 (mod 262144): B = 559614610 (mod 603979776), clock 26, endpoint 4431638 + 4782969 z. -/
def route1115 : Chain :=
  ⟨⟨559614610, 603979776⟩, 26, [], 26⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559614610 603979776 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 243731 (mod 262144): B = 561556882 (mod 603979776), clock 26, endpoint 4447019 + 4782969 z. -/
def route1116 : Chain :=
  ⟨⟨561556882, 603979776⟩, 26, [], 26⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561556882 603979776 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 243878 (mod 262144): B = 561895570 (mod 603979776), clock 26, endpoint 4449701 + 4782969 z. -/
def route1117 : Chain :=
  ⟨⟨561895570, 603979776⟩, 26, [], 26⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561895570 603979776 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 244024 (mod 262144): B = 562231954 (mod 603979776), clock 26, endpoint 4452365 + 4782969 z. -/
def route1118 : Chain :=
  ⟨⟨562231954, 603979776⟩, 26, [], 26⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562231954 603979776 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 244219 (mod 262144): B = 562681234 (mod 603979776), clock 26, endpoint 1485308 + 1594323 z. -/
def route1119 : Chain :=
  ⟨⟨562681234, 603979776⟩, 26, [], 26⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562681234 603979776 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 244594 (mod 262144): B = 563545234 (mod 603979776), clock 26, endpoint 13388294 + 14348907 z. -/
def route1120 : Chain :=
  ⟨⟨563545234, 603979776⟩, 26, [], 26⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563545234 603979776 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 245322 (mod 262144): B = 565222546 (mod 603979776), clock 26, endpoint 40284425 + 43046721 z. -/
def route1121 : Chain :=
  ⟨⟨565222546, 603979776⟩, 26, [], 26⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565222546 603979776 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 245338 (mod 262144): B = 565259410 (mod 603979776), clock 26, endpoint 120861155 + 129140163 z. -/
def route1122 : Chain :=
  ⟨⟨565259410, 603979776⟩, 26, [], 26⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565259410 603979776 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 245694 (mod 262144): B = 566079634 (mod 603979776), clock 26, endpoint 13448504 + 14348907 z. -/
def route1123 : Chain :=
  ⟨⟨566079634, 603979776⟩, 26, [], 26⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566079634 603979776 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 245986 (mod 262144): B = 566752402 (mod 603979776), clock 26, endpoint 13464488 + 14348907 z. -/
def route1124 : Chain :=
  ⟨⟨566752402, 603979776⟩, 26, [], 26⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566752402 603979776 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 246077 (mod 262144): B = 566962066 (mod 603979776), clock 26, endpoint 4489823 + 4782969 z. -/
def route1125 : Chain :=
  ⟨⟨566962066, 603979776⟩, 26, [], 26⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566962066 603979776 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 246222 (mod 262144): B = 567296146 (mod 603979776), clock 26, endpoint 40432214 + 43046721 z. -/
def route1126 : Chain :=
  ⟨⟨567296146, 603979776⟩, 26, [], 26⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567296146 603979776 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 246262 (mod 262144): B = 567388306 (mod 603979776), clock 26, endpoint 40438784 + 43046721 z. -/
def route1127 : Chain :=
  ⟨⟨567388306, 603979776⟩, 26, [], 26⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567388306 603979776 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 246488 (mod 262144): B = 567909010 (mod 603979776), clock 26, endpoint 13491965 + 14348907 z. -/
def route1128 : Chain :=
  ⟨⟨567909010, 603979776⟩, 26, [], 26⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567909010 603979776 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 246498 (mod 262144): B = 567932050 (mod 603979776), clock 26, endpoint 13492514 + 14348907 z. -/
def route1129 : Chain :=
  ⟨⟨567932050, 603979776⟩, 26, [], 26⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567932050 603979776 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 246659 (mod 262144): B = 568302994 (mod 603979776), clock 26, endpoint 13501325 + 14348907 z. -/
def route1130 : Chain :=
  ⟨⟨568302994, 603979776⟩, 26, [], 26⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568302994 603979776 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 246846 (mod 262144): B = 568733842 (mod 603979776), clock 26, endpoint 4503854 + 4782969 z. -/
def route1131 : Chain :=
  ⟨⟨568733842, 603979776⟩, 26, [], 26⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568733842 603979776 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 246883 (mod 262144): B = 568819090 (mod 603979776), clock 26, endpoint 4504529 + 4782969 z. -/
def route1132 : Chain :=
  ⟨⟨568819090, 603979776⟩, 26, [], 26⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568819090 603979776 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 246902 (mod 262144): B = 568862866 (mod 603979776), clock 26, endpoint 13514627 + 14348907 z. -/
def route1133 : Chain :=
  ⟨⟨568862866, 603979776⟩, 26, [], 26⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568862866 603979776 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 247270 (mod 262144): B = 569710738 (mod 603979776), clock 26, endpoint 13534769 + 14348907 z. -/
def route1134 : Chain :=
  ⟨⟨569710738, 603979776⟩, 26, [], 26⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569710738 603979776 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 247912 (mod 262144): B = 571189906 (mod 603979776), clock 26, endpoint 366387563 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨571189906, 603979776⟩, 26, [], 26⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571189906 603979776 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 247946 (mod 262144): B = 571268242 (mod 603979776), clock 26, endpoint 4523924 + 4782969 z. -/
def route1136 : Chain :=
  ⟨⟨571268242, 603979776⟩, 26, [], 26⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571268242 603979776 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 247954 (mod 262144): B = 571286674 (mod 603979776), clock 26, endpoint 13572209 + 14348907 z. -/
def route1137 : Chain :=
  ⟨⟨571286674, 603979776⟩, 26, [], 26⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571286674 603979776 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 248030 (mod 262144): B = 571461778 (mod 603979776), clock 26, endpoint 40729106 + 43046721 z. -/
def route1138 : Chain :=
  ⟨⟨571461778, 603979776⟩, 26, [], 26⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571461778 603979776 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 248131 (mod 262144): B = 571694482 (mod 603979776), clock 26, endpoint 40745693 + 43046721 z. -/
def route1139 : Chain :=
  ⟨⟨571694482, 603979776⟩, 26, [], 26⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571694482 603979776 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 248467 (mod 262144): B = 572468626 (mod 603979776), clock 26, endpoint 13600289 + 14348907 z. -/
def route1140 : Chain :=
  ⟨⟨572468626, 603979776⟩, 26, [], 26⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572468626 603979776 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 249304 (mod 262144): B = 574397074 (mod 603979776), clock 26, endpoint 40938311 + 43046721 z. -/
def route1141 : Chain :=
  ⟨⟨574397074, 603979776⟩, 26, [], 26⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574397074 603979776 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 249338 (mod 262144): B = 574475410 (mod 603979776), clock 26, endpoint 4549322 + 4782969 z. -/
def route1142 : Chain :=
  ⟨⟨574475410, 603979776⟩, 26, [], 26⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574475410 603979776 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 250526 (mod 262144): B = 577212562 (mod 603979776), clock 26, endpoint 41138975 + 43046721 z. -/
def route1143 : Chain :=
  ⟨⟨577212562, 603979776⟩, 26, [], 26⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577212562 603979776 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 250824 (mod 262144): B = 577899154 (mod 603979776), clock 26, endpoint 13729304 + 14348907 z. -/
def route1144 : Chain :=
  ⟨⟨577899154, 603979776⟩, 26, [], 26⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 577899154 603979776 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 250914 (mod 262144): B = 578106514 (mod 603979776), clock 26, endpoint 4578077 + 4782969 z. -/
def route1145 : Chain :=
  ⟨⟨578106514, 603979776⟩, 26, [], 26⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578106514 603979776 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 251526 (mod 262144): B = 579516562 (mod 603979776), clock 26, endpoint 123909554 + 129140163 z. -/
def route1146 : Chain :=
  ⟨⟨579516562, 603979776⟩, 26, [], 26⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579516562 603979776 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 251574 (mod 262144): B = 579627154 (mod 603979776), clock 26, endpoint 4590119 + 4782969 z. -/
def route1147 : Chain :=
  ⟨⟨579627154, 603979776⟩, 26, [], 26⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579627154 603979776 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 251576 (mod 262144): B = 579631762 (mod 603979776), clock 26, endpoint 41311397 + 43046721 z. -/
def route1148 : Chain :=
  ⟨⟨579631762, 603979776⟩, 26, [], 26⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579631762 603979776 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 251802 (mod 262144): B = 580152466 (mod 603979776), clock 26, endpoint 13782836 + 14348907 z. -/
def route1149 : Chain :=
  ⟨⟨580152466, 603979776⟩, 26, [], 26⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580152466 603979776 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 251923 (mod 262144): B = 580431250 (mod 603979776), clock 26, endpoint 13789460 + 14348907 z. -/
def route1150 : Chain :=
  ⟨⟨580431250, 603979776⟩, 26, [], 26⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580431250 603979776 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 252102 (mod 262144): B = 580843666 (mod 603979776), clock 26, endpoint 41397770 + 43046721 z. -/
def route1151 : Chain :=
  ⟨⟨580843666, 603979776⟩, 26, [], 26⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580843666 603979776 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 252197 (mod 262144): B = 581062546 (mod 603979776), clock 26, endpoint 4601486 + 4782969 z. -/
def route1152 : Chain :=
  ⟨⟨581062546, 603979776⟩, 26, [], 26⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581062546 603979776 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 252216 (mod 262144): B = 581106322 (mod 603979776), clock 26, endpoint 13805498 + 14348907 z. -/
def route1153 : Chain :=
  ⟨⟨581106322, 603979776⟩, 26, [], 26⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581106322 603979776 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 252402 (mod 262144): B = 581534866 (mod 603979776), clock 26, endpoint 41447033 + 43046721 z. -/
def route1154 : Chain :=
  ⟨⟨581534866, 603979776⟩, 26, [], 26⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581534866 603979776 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 252456 (mod 262144): B = 581659282 (mod 603979776), clock 26, endpoint 41455901 + 43046721 z. -/
def route1155 : Chain :=
  ⟨⟨581659282, 603979776⟩, 26, [], 26⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581659282 603979776 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 252584 (mod 262144): B = 581954194 (mod 603979776), clock 26, endpoint 13825640 + 14348907 z. -/
def route1156 : Chain :=
  ⟨⟨581954194, 603979776⟩, 26, [], 26⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581954194 603979776 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 253048 (mod 262144): B = 583023250 (mod 603979776), clock 26, endpoint 13851038 + 14348907 z. -/
def route1157 : Chain :=
  ⟨⟨583023250, 603979776⟩, 26, [], 26⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583023250 603979776 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 253260 (mod 262144): B = 583511698 (mod 603979776), clock 26, endpoint 4620881 + 4782969 z. -/
def route1158 : Chain :=
  ⟨⟨583511698, 603979776⟩, 26, [], 26⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583511698 603979776 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 253406 (mod 262144): B = 583848082 (mod 603979776), clock 26, endpoint 124835699 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨583848082, 603979776⟩, 26, [], 26⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583848082 603979776 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 253698 (mod 262144): B = 584520850 (mod 603979776), clock 26, endpoint 4628873 + 4782969 z. -/
def route1160 : Chain :=
  ⟨⟨584520850, 603979776⟩, 26, [], 26⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584520850 603979776 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 254066 (mod 262144): B = 585368722 (mod 603979776), clock 26, endpoint 4635587 + 4782969 z. -/
def route1161 : Chain :=
  ⟨⟨585368722, 603979776⟩, 26, [], 26⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585368722 603979776 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 254449 (mod 262144): B = 586251154 (mod 603979776), clock 26, endpoint 13927727 + 14348907 z. -/
def route1162 : Chain :=
  ⟨⟨586251154, 603979776⟩, 26, [], 26⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586251154 603979776 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 254590 (mod 262144): B = 586576018 (mod 603979776), clock 26, endpoint 41806325 + 43046721 z. -/
def route1163 : Chain :=
  ⟨⟨586576018, 603979776⟩, 26, [], 26⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586576018 603979776 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 254814 (mod 262144): B = 587092114 (mod 603979776), clock 26, endpoint 41843108 + 43046721 z. -/
def route1164 : Chain :=
  ⟨⟨587092114, 603979776⟩, 26, [], 26⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587092114 603979776 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 254918 (mod 262144): B = 587331730 (mod 603979776), clock 26, endpoint 125580557 + 129140163 z. -/
def route1165 : Chain :=
  ⟨⟨587331730, 603979776⟩, 26, [], 26⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587331730 603979776 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 255038 (mod 262144): B = 587608210 (mod 603979776), clock 26, endpoint 13959965 + 14348907 z. -/
def route1166 : Chain :=
  ⟨⟨587608210, 603979776⟩, 26, [], 26⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587608210 603979776 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 255058 (mod 262144): B = 587654290 (mod 603979776), clock 26, endpoint 41883176 + 43046721 z. -/
def route1167 : Chain :=
  ⟨⟨587654290, 603979776⟩, 26, [], 26⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587654290 603979776 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 255125 (mod 262144): B = 587808658 (mod 603979776), clock 26, endpoint 13964726 + 14348907 z. -/
def route1168 : Chain :=
  ⟨⟨587808658, 603979776⟩, 26, [], 26⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 587808658 603979776 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 255222 (mod 262144): B = 588032146 (mod 603979776), clock 26, endpoint 13970036 + 14348907 z. -/
def route1169 : Chain :=
  ⟨⟨588032146, 603979776⟩, 26, [], 26⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588032146 603979776 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 255760 (mod 262144): B = 589271698 (mod 603979776), clock 26, endpoint 13999484 + 14348907 z. -/
def route1170 : Chain :=
  ⟨⟨589271698, 603979776⟩, 26, [], 26⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589271698 603979776 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 255935 (mod 262144): B = 589674898 (mod 603979776), clock 26, endpoint 4669688 + 4782969 z. -/
def route1171 : Chain :=
  ⟨⟨589674898, 603979776⟩, 26, [], 26⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589674898 603979776 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 256286 (mod 262144): B = 590483602 (mod 603979776), clock 26, endpoint 126254477 + 129140163 z. -/
def route1172 : Chain :=
  ⟨⟨590483602, 603979776⟩, 26, [], 26⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590483602 603979776 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 256452 (mod 262144): B = 590866066 (mod 603979776), clock 26, endpoint 14037362 + 14348907 z. -/
def route1173 : Chain :=
  ⟨⟨590866066, 603979776⟩, 26, [], 26⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590866066 603979776 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 256890 (mod 262144): B = 591875218 (mod 603979776), clock 26, endpoint 42184010 + 43046721 z. -/
def route1174 : Chain :=
  ⟨⟨591875218, 603979776⟩, 26, [], 26⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591875218 603979776 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 257009 (mod 262144): B = 592149394 (mod 603979776), clock 26, endpoint 1563095 + 1594323 z. -/
def route1175 : Chain :=
  ⟨⟨592149394, 603979776⟩, 26, [], 26⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592149394 603979776 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 257093 (mod 262144): B = 592342930 (mod 603979776), clock 26, endpoint 42217343 + 43046721 z. -/
def route1176 : Chain :=
  ⟨⟨592342930, 603979776⟩, 26, [], 26⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592342930 603979776 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 257181 (mod 262144): B = 592545682 (mod 603979776), clock 26, endpoint 4692422 + 4782969 z. -/
def route1177 : Chain :=
  ⟨⟨592545682, 603979776⟩, 26, [], 26⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592545682 603979776 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 257201 (mod 262144): B = 592591762 (mod 603979776), clock 26, endpoint 14078360 + 14348907 z. -/
def route1178 : Chain :=
  ⟨⟨592591762, 603979776⟩, 26, [], 26⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592591762 603979776 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 257306 (mod 262144): B = 592833682 (mod 603979776), clock 26, endpoint 42252320 + 43046721 z. -/
def route1179 : Chain :=
  ⟨⟨592833682, 603979776⟩, 26, [], 26⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 592833682 603979776 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 257530 (mod 262144): B = 593349778 (mod 603979776), clock 26, endpoint 14096369 + 14348907 z. -/
def route1180 : Chain :=
  ⟨⟨593349778, 603979776⟩, 26, [], 26⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593349778 603979776 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 258069 (mod 262144): B = 594591634 (mod 603979776), clock 26, endpoint 14125871 + 14348907 z. -/
def route1181 : Chain :=
  ⟨⟨594591634, 603979776⟩, 26, [], 26⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594591634 603979776 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 258362 (mod 262144): B = 595266706 (mod 603979776), clock 26, endpoint 14141909 + 14348907 z. -/
def route1182 : Chain :=
  ⟨⟨595266706, 603979776⟩, 26, [], 26⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595266706 603979776 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 258552 (mod 262144): B = 595704466 (mod 603979776), clock 26, endpoint 42456926 + 43046721 z. -/
def route1183 : Chain :=
  ⟨⟨595704466, 603979776⟩, 26, [], 26⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595704466 603979776 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 258704 (mod 262144): B = 596054674 (mod 603979776), clock 26, endpoint 14160629 + 14348907 z. -/
def route1184 : Chain :=
  ⟨⟨596054674, 603979776⟩, 26, [], 26⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596054674 603979776 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 258830 (mod 262144): B = 596344978 (mod 603979776), clock 26, endpoint 4722509 + 4782969 z. -/
def route1185 : Chain :=
  ⟨⟨596344978, 603979776⟩, 26, [], 26⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596344978 603979776 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 258960 (mod 262144): B = 596644498 (mod 603979776), clock 26, endpoint 14174642 + 14348907 z. -/
def route1186 : Chain :=
  ⟨⟨596644498, 603979776⟩, 26, [], 26⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596644498 603979776 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 259106 (mod 262144): B = 596980882 (mod 603979776), clock 26, endpoint 14182634 + 14348907 z. -/
def route1187 : Chain :=
  ⟨⟨596980882, 603979776⟩, 26, [], 26⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596980882 603979776 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 259110 (mod 262144): B = 596990098 (mod 603979776), clock 26, endpoint 42548555 + 43046721 z. -/
def route1188 : Chain :=
  ⟨⟨596990098, 603979776⟩, 26, [], 26⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596990098 603979776 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 259673 (mod 262144): B = 598287250 (mod 603979776), clock 26, endpoint 4737890 + 4782969 z. -/
def route1189 : Chain :=
  ⟨⟨598287250, 603979776⟩, 26, [], 26⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598287250 603979776 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 260258 (mod 262144): B = 599635090 (mod 603979776), clock 26, endpoint 4748564 + 4782969 z. -/
def route1190 : Chain :=
  ⟨⟨599635090, 603979776⟩, 26, [], 26⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599635090 603979776 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 260259 (mod 262144): B = 599637394 (mod 603979776), clock 26, endpoint 4748582 + 4782969 z. -/
def route1191 : Chain :=
  ⟨⟨599637394, 603979776⟩, 26, [], 26⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599637394 603979776 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 260390 (mod 262144): B = 599939218 (mod 603979776), clock 26, endpoint 14252915 + 14348907 z. -/
def route1192 : Chain :=
  ⟨⟨599939218, 603979776⟩, 26, [], 26⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 599939218 603979776 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 260536 (mod 262144): B = 600275602 (mod 603979776), clock 26, endpoint 14260907 + 14348907 z. -/
def route1193 : Chain :=
  ⟨⟨600275602, 603979776⟩, 26, [], 26⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600275602 603979776 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 260570 (mod 262144): B = 600353938 (mod 603979776), clock 26, endpoint 128364905 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨600353938, 603979776⟩, 26, [], 26⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600353938 603979776 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 260824 (mod 262144): B = 600939154 (mod 603979776), clock 26, endpoint 42830012 + 43046721 z. -/
def route1195 : Chain :=
  ⟨⟨600939154, 603979776⟩, 26, [], 26⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600939154 603979776 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 260956 (mod 262144): B = 601243282 (mod 603979776), clock 26, endpoint 4761299 + 4782969 z. -/
def route1196 : Chain :=
  ⟨⟨601243282, 603979776⟩, 26, [], 26⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601243282 603979776 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 261074 (mod 262144): B = 601515154 (mod 603979776), clock 26, endpoint 14290355 + 14348907 z. -/
def route1197 : Chain :=
  ⟨⟨601515154, 603979776⟩, 26, [], 26⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601515154 603979776 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 261180 (mod 262144): B = 601759378 (mod 603979776), clock 26, endpoint 14296157 + 14348907 z. -/
def route1198 : Chain :=
  ⟨⟨601759378, 603979776⟩, 26, [], 26⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 601759378 603979776 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 261467 (mod 262144): B = 602420626 (mod 603979776), clock 26, endpoint 4770623 + 4782969 z. -/
def route1199 : Chain :=
  ⟨⟨602420626, 603979776⟩, 26, [], 26⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602420626 603979776 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 261478 (mod 262144): B = 602445970 (mod 603979776), clock 26, endpoint 128812214 + 129140163 z. -/
def route1200 : Chain :=
  ⟨⟨602445970, 603979776⟩, 26, [], 26⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602445970 603979776 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 262002 (mod 262144): B = 603653266 (mod 603979776), clock 26, endpoint 14341151 + 14348907 z. -/
def route1201 : Chain :=
  ⟨⟨603653266, 603979776⟩, 26, [], 26⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603653266 603979776 :=
  path (face J) hinv route1201 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow2Depth18
