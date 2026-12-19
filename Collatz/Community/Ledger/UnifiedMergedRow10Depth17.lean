import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10) depth 17: 832 merged classes

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow10Depth16 and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 16, 76, 95, 319, 723, 784, 828, 1154, 1519, 1644, 1752, 1764, 1829, 2354, 2421, 2581, 2583, 2586, 2621, 3147, 3240, 3373, 4138, 4252, 4283, 4504, 4560, 4600, 4654, 4762, 5052, 5127, 5162, 5335, 5496, 5515, 5525, 5562, 5580, 6162, 6539, 6626, 6806, 7088, 7237, 7311, 7333, 7562, 7650, 7726, 7880, 8187, 8744, 8757, 8784, 9067, 9085, 9140, 9228, 9234, 9311, 9483, 9820, 10045, 10050, 10443, 10478, 10538, 10717, 10727, 10743, 10839, 11022, 11162, 11278, 11364, 11467, 11471, 11799, 11980, 12024, 12742, 13026, 13146, 13215, 13362, 13550, 13591, 13695, 13733, 14090, 14173, 14343, 14927, 14938, 15004, 15114, 15230, 15436, 15448, 15662, 15738, 15837, 15982, 16082, 16114, 16171, 16248, 16308, 16434, 16447, 16578, 16711, 16730, 17000, 17066, 17189, 17228, 17565, 17602, 17735, 17780, 17904, 18301, 18528, 18671, 18736, 18828, 18884, 18981, 19168, 19386, 19554, 20412, 20508, 20630, 20655, 20679, 20695, 20844, 20960, 21016, 21471, 21639, 22090, 22487, 22663, 22708, 23203, 23286, 23370, 23402, 23486, 23543, 23860, 23995, 24144, 24214, 24221, 24362, 24370, 24382, 24439, 24532, 24578, 24618, 25029, 25196, 25306, 25603, 25858, 25890, 26123, 26141, 26200, 26348, 26639, 26644, 26792, 26850, 26908, 26952, 26992, 27106, 27122, 27732, 27744, 27979, 28282, 28308, 28874, 28933, 29387, 29423, 29466, 29642, 29778, 29855, 29867, 29896, 30364, 31362, 31608, 31685, 31703, 31704, 32130, 32156, 32703, 32955, 33128, 33197, 33456, 33599, 33605, 33743, 34077, 34416, 34442, 34478, 34484, 34570, 34660, 35088, 35316, 35508, 35566, 35583, 35607, 35643, 35861, 36244, 36351, 36395, 36397, 36661, 36930, 36972, 37058, 37093, 37319, 37326, 37391, 37462, 38066, 38104, 38149, 38204, 38415, 38544, 38700, 38887, 38923, 39134, 39175, 39310, 39316, 39581, 39636, 40127, 40167, 40208, 40554, 40583, 40662, 40786, 40818, 41188, 41194, 41373, 41541, 41560, 41936, 42108, 42124, 42167, 42429, 42436, 42655, 42672, 43042, 43352, 43447, 43682, 43863, 44351, 44430, 44541, 44783, 44860, 44879, 45012, 45613, 45674, 45813, 46045, 46290, 46613, 46780, 46922, 47045, 47179, 47278, 47405, 47412, 47421, 47546, 48162, 48527, 48592, 48652, 48837, 49117, 49262, 49400, 49410, 49740, 49893, 49900, 50119, 50268, 50512, 50586, 50589, 50789, 50895, 50996, 51060, 51279, 51324, 51325, 51493, 51831, 52014, 52021, 52076, 52247, 52522, 52523, 52566, 53304, 53471, 54036, 54077, 54212, 54244, 54303, 54546, 54716, 54964, 55010, 56056, 56116, 56148, 56298, 57295, 57316, 57452, 57547, 57568, 57942, 57970, 57976, 58030, 58053, 58375, 58448, 58786, 59214, 59540, 59581, 59711, 59764, 59798, 59898, 60014, 60125, 60220, 60232, 60541, 60722, 60762, 60768, 61032, 61333, 61464, 61582, 61674, 61676, 61708, 61942, 61973, 62012, 62333, 62520, 62559, 62581, 62923, 63068, 63090, 63316, 63765, 63952, 63964, 64162, 64190, 64338, 64668, 64780, 65047, 65195, 65245, 65291, 65453, 65518, 65744, 65836, 65912, 65931, 66477, 66800, 67060, 67723, 68324, 68743, 68908, 68912, 69023, 69078, 69166, 69195, 69421, 69437, 69716, 69983, 69984, 70184, 70416, 70549, 70604, 70655, 70674, 70799, 70868, 70984, 71151, 71228, 71229, 71396, 71416, 71453, 71776, 71792, 71918, 72314, 72357, 72463, 73208, 73379, 73488, 73771, 73847, 74111, 74119, 74264, 74475, 74507, 74692, 74948, 74960, 75160, 75290, 75317, 75374, 75696, 75775, 75788, 75863, 75864, 76052, 76246, 76392, 76487, 76695, 76762, 77127, 77166, 77503, 77675, 77718, 77874, 77940, 78031, 78181, 78239, 78389, 78448, 78597, 78766, 78860, 78917, 78919, 79087, 79332, 79899, 80266, 80346, 80391, 80427, 80445, 80782, 81103, 81450, 81492, 81612, 82026, 82156, 82202, 82412, 82424, 82516, 82646, 82754, 83053, 83226, 83365, 83402, 83798, 83876, 83938, 83952, 84159, 84349, 84496, 84514, 84684, 84798, 84829, 84855, 84912, 84951, 85134, 85237, 85532, 85703, 85704, 85819, 85890, 86061, 86079, 86286, 86344, 86437, 86704, 86796, 86827, 86891, 86952, 87060, 87116, 87178, 87450, 87530, 87581, 87642, 87951, 88136, 88202, 88826, 88869, 89418, 89616, 89666, 89754, 89824, 89962, 90018, 90283, 90314, 90690, 90848, 91356, 91397, 91415, 91623, 91764, 91772, 91906, 91979, 92092, 92094, 92375, 92450, 92605, 92802, 93034, 93792, 93808, 94015, 94351, 94420, 94422, 94920, 95045, 95254, 95348, 95446, 95522, 95600, 95610, 95787, 95824, 96006, 96277, 96540, 96728, 96910, 97778, 97802, 98004, 98148, 98482, 98578, 98638, 98861, 98933, 99442, 99519, 99612, 99688, 100197, 100290, 100631, 100756, 100989, 101310, 101311, 101327, 101367, 101972, 102044, 102062, 102367, 102552, 102760, 102968, 103124, 103175, 103288, 103706, 103837, 103882, 104331, 104479, 104572, 104733, 104816, 105135, 105612, 105983, 106370, 106700, 106717, 107082, 107350, 107359, 107378, 107424, 107485, 107531, 107707, 107730, 107736, 108220, 108453, 108460, 108590, 108596, 108682, 108720, 109055, 109200, 109570, 109608, 109678, 109834, 109838, 109903, 109941, 110255, 110283, 110432, 110444, 110450, 110527, 110808, 110934, 110948, 110998, 111082, 111130, 111170, 111205, 111261, 111263, 111301, 111796, 111952, 112014, 112055, 112197, 112322, 113240, 113258, 113334, 113372, 113530, 113570, 113789, 113938, 114015, 114581, 114666, 114902, 115087, 115445, 115485, 115527, 115564, 115684, 115746, 115768, 116054, 116106, 116463, 116747, 116976, 117154, 117298, 117390, 117908, 117991, 118159, 118412, 118490, 118539, 118594, 118725, 118727, 119416, 119519, 119702, 119786, 119818, 120063, 120396, 120479, 120648, 120911, 121271, 121479, 121614, 121628, 121646, 121700, 122149, 122155, 122271, 122274, 122306, 122855, 122949, 123028, 123148, 123232, 123304, 123434, 123482, 123700, 123701, 123879, 123983, 124342, 124380, 124476, 124498, 124568, 124586, 124605, 124675, 124718, 124759, 125003, 125170, 125183, 125229, 125258, 125360, 125372, 125437, 125774, 125869, 125922, 126135, 126635, 126871, 126998, 127074, 127159, 127339, 127354, 127403, 127661, 127717, 127746, 127943, 128208, 128846, 129076, 129104, 129164, 129375, 129735, 129738, 129751, 130348, 130354, 130542, 130674, 130810, 130845, 130932 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 33, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 832/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from
mali's largest paid row-10 class `n = 1 (mod 8)` (further
depth-17 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 16 (mod 131072): B = 9826066 (mod 77309411328), clock 33, endpoint 147725 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨9826066, 77309411328⟩, 33, [], 33⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9826066 77309411328 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 76 (mod 131072): B = 45215506 (mod 77309411328), clock 33, endpoint 75530 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨45215506, 77309411328⟩, 33, [], 33⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45215506 77309411328 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 95 (mod 131072): B = 56422162 (mod 77309411328), clock 33, endpoint 94250 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨56422162, 77309411328⟩, 33, [], 33⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56422162 77309411328 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 319 (mod 131072): B = 188542738 (mod 77309411328), clock 33, endpoint 2834534 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨188542738, 77309411328⟩, 33, [], 33⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188542738 77309411328 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 723 (mod 131072): B = 426831634 (mod 77309411328), clock 33, endpoint 237665 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨426831634, 77309411328⟩, 33, [], 33⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 426831634 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 784 (mod 131072): B = 462810898 (mod 77309411328), clock 33, endpoint 2319284 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨462810898, 77309411328⟩, 33, [], 33⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462810898 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 828 (mod 131072): B = 488763154 (mod 77309411328), clock 33, endpoint 7348016 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨488763154, 77309411328⟩, 33, [], 33⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488763154 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1154 (mod 131072): B = 681045778 (mod 77309411328), clock 33, endpoint 10238771 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨681045778, 77309411328⟩, 33, [], 33⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 681045778 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1519 (mod 131072): B = 896331538 (mod 77309411328), clock 33, endpoint 4491785 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨896331538, 77309411328⟩, 33, [], 33⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896331538 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1644 (mod 131072): B = 970059538 (mod 77309411328), clock 33, endpoint 14583773 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨970059538, 77309411328⟩, 33, [], 33⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 970059538 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1752 (mod 131072): B = 1033760530 (mod 77309411328), clock 33, endpoint 5180483 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨1033760530, 77309411328⟩, 33, [], 33⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033760530 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1764 (mod 131072): B = 1040838418 (mod 77309411328), clock 33, endpoint 5215952 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨1040838418, 77309411328⟩, 33, [], 33⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1040838418 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1829 (mod 131072): B = 1079176978 (mod 77309411328), clock 33, endpoint 1802693 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨1079176978, 77309411328⟩, 33, [], 33⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1079176978 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2354 (mod 131072): B = 1388834578 (mod 77309411328), clock 33, endpoint 62638778 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨1388834578, 77309411328⟩, 33, [], 33⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1388834578 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2421 (mod 131072): B = 1428352786 (mod 77309411328), clock 33, endpoint 21473705 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨1428352786, 77309411328⟩, 33, [], 33⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1428352786 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2581 (mod 131072): B = 1522724626 (mod 77309411328), clock 33, endpoint 22892483 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨1522724626, 77309411328⟩, 33, [], 33⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1522724626 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2583 (mod 131072): B = 1523904274 (mod 77309411328), clock 33, endpoint 2545580 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨1523904274, 77309411328⟩, 33, [], 33⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523904274 77309411328 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2586 (mod 131072): B = 1525673746 (mod 77309411328), clock 33, endpoint 206431355 + 10460353203 z. -/
def route17 : Chain :=
  ⟨⟨1525673746, 77309411328⟩, 33, [], 33⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1525673746 77309411328 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2621 (mod 131072): B = 1546317586 (mod 77309411328), clock 33, endpoint 2583020 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨1546317586, 77309411328⟩, 33, [], 33⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1546317586 77309411328 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3147 (mod 131072): B = 1856565010 (mod 77309411328), clock 33, endpoint 27911405 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨1856565010, 77309411328⟩, 33, [], 33⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1856565010 77309411328 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3240 (mod 131072): B = 1911418642 (mod 77309411328), clock 33, endpoint 28736066 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨1911418642, 77309411328⟩, 33, [], 33⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1911418642 77309411328 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3373 (mod 131072): B = 1989865234 (mod 77309411328), clock 33, endpoint 29915426 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨1989865234, 77309411328⟩, 33, [], 33⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989865234 77309411328 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4138 (mod 131072): B = 2441080594 (mod 77309411328), clock 33, endpoint 110096840 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨2441080594, 77309411328⟩, 33, [], 33⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441080594 77309411328 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4252 (mod 131072): B = 2508320530 (mod 77309411328), clock 33, endpoint 12569942 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨2508320530, 77309411328⟩, 33, [], 33⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2508320530 77309411328 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4283 (mod 131072): B = 2526605074 (mod 77309411328), clock 33, endpoint 4220525 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨2526605074, 77309411328⟩, 33, [], 33⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2526605074 77309411328 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4504 (mod 131072): B = 2656956178 (mod 77309411328), clock 33, endpoint 13314800 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨2656956178, 77309411328⟩, 33, [], 33⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656956178 77309411328 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4560 (mod 131072): B = 2689986322 (mod 77309411328), clock 33, endpoint 40440971 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨2689986322, 77309411328⟩, 33, [], 33⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2689986322 77309411328 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4600 (mod 131072): B = 2713579282 (mod 77309411328), clock 33, endpoint 4532852 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨2713579282, 77309411328⟩, 33, [], 33⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2713579282 77309411328 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4654 (mod 131072): B = 2745429778 (mod 77309411328), clock 33, endpoint 13758167 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨2745429778, 77309411328⟩, 33, [], 33⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2745429778 77309411328 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4762 (mod 131072): B = 2809130770 (mod 77309411328), clock 33, endpoint 126696521 + 3486784401 z. -/
def route29 : Chain :=
  ⟨⟨2809130770, 77309411328⟩, 33, [], 33⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2809130770 77309411328 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5052 (mod 131072): B = 2980179730 (mod 77309411328), clock 33, endpoint 4978190 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨2980179730, 77309411328⟩, 33, [], 33⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2980179730 77309411328 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5127 (mod 131072): B = 3024416530 (mod 77309411328), clock 33, endpoint 15156254 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨3024416530, 77309411328⟩, 33, [], 33⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3024416530 77309411328 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5162 (mod 131072): B = 3045060370 (mod 77309411328), clock 33, endpoint 412012028 + 10460353203 z. -/
def route32 : Chain :=
  ⟨⟨3045060370, 77309411328⟩, 33, [], 33⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3045060370 77309411328 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5335 (mod 131072): B = 3147099922 (mod 77309411328), clock 33, endpoint 5257019 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨3147099922, 77309411328⟩, 33, [], 33⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3147099922 77309411328 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5496 (mod 131072): B = 3242061586 (mod 77309411328), clock 33, endpoint 16246937 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨3242061586, 77309411328⟩, 33, [], 33⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3242061586 77309411328 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5515 (mod 131072): B = 3253268242 (mod 77309411328), clock 33, endpoint 16303097 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨3253268242, 77309411328⟩, 33, [], 33⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3253268242 77309411328 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5525 (mod 131072): B = 3259166482 (mod 77309411328), clock 33, endpoint 5444219 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨3259166482, 77309411328⟩, 33, [], 33⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3259166482 77309411328 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5562 (mod 131072): B = 3280989970 (mod 77309411328), clock 33, endpoint 147978164 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨3280989970, 77309411328⟩, 33, [], 33⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3280989970 77309411328 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5580 (mod 131072): B = 3291606802 (mod 77309411328), clock 33, endpoint 5498408 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨3291606802, 77309411328⟩, 33, [], 33⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291606802 77309411328 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6162 (mod 131072): B = 3634884370 (mod 77309411328), clock 33, endpoint 18215489 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨3634884370, 77309411328⟩, 33, [], 33⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3634884370 77309411328 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6539 (mod 131072): B = 3857248018 (mod 77309411328), clock 33, endpoint 57989459 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨3857248018, 77309411328⟩, 33, [], 33⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3857248018 77309411328 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6626 (mod 131072): B = 3908562706 (mod 77309411328), clock 33, endpoint 176282750 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨3908562706, 77309411328⟩, 33, [], 33⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3908562706 77309411328 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6806 (mod 131072): B = 4014731026 (mod 77309411328), clock 33, endpoint 181071119 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨4014731026, 77309411328⟩, 33, [], 33⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4014731026 77309411328 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7088 (mod 131072): B = 4181061394 (mod 77309411328), clock 33, endpoint 6984182 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨4181061394, 77309411328⟩, 33, [], 33⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181061394 77309411328 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7237 (mod 131072): B = 4268945170 (mod 77309411328), clock 33, endpoint 21392957 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨4268945170, 77309411328⟩, 33, [], 33⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4268945170 77309411328 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7311 (mod 131072): B = 4312592146 (mod 77309411328), clock 33, endpoint 194505158 + 3486784401 z. -/
def route45 : Chain :=
  ⟨⟨4312592146, 77309411328⟩, 33, [], 33⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4312592146 77309411328 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 7333 (mod 131072): B = 4325568274 (mod 77309411328), clock 33, endpoint 7225571 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨4325568274, 77309411328⟩, 33, [], 33⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4325568274 77309411328 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 7562 (mod 131072): B = 4460637970 (mod 77309411328), clock 33, endpoint 603546815 + 10460353203 z. -/
def route47 : Chain :=
  ⟨⟨4460637970, 77309411328⟩, 33, [], 33⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460637970 77309411328 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 7650 (mod 131072): B = 4512542482 (mod 77309411328), clock 33, endpoint 610569758 + 10460353203 z. -/
def route48 : Chain :=
  ⟨⟨4512542482, 77309411328⟩, 33, [], 33⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4512542482 77309411328 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7726 (mod 131072): B = 4557369106 (mod 77309411328), clock 33, endpoint 68515004 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨4557369106, 77309411328⟩, 33, [], 33⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4557369106 77309411328 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7880 (mod 131072): B = 4648202002 (mod 77309411328), clock 33, endpoint 7764509 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨4648202002, 77309411328⟩, 33, [], 33⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4648202002 77309411328 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 8187 (mod 131072): B = 4829277970 (mod 77309411328), clock 33, endpoint 2688995 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨4829277970, 77309411328⟩, 33, [], 33⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4829277970 77309411328 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 8744 (mod 131072): B = 5157809938 (mod 77309411328), clock 33, endpoint 77541968 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨5157809938, 77309411328⟩, 33, [], 33⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5157809938 77309411328 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 8757 (mod 131072): B = 5165477650 (mod 77309411328), clock 33, endpoint 25885748 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨5165477650, 77309411328⟩, 33, [], 33⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5165477650 77309411328 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 8784 (mod 131072): B = 5181402898 (mod 77309411328), clock 33, endpoint 8655185 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨5181402898, 77309411328⟩, 33, [], 33⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5181402898 77309411328 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 9067 (mod 131072): B = 5348323090 (mod 77309411328), clock 33, endpoint 8934014 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨5348323090, 77309411328⟩, 33, [], 33⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5348323090 77309411328 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 9085 (mod 131072): B = 5358939922 (mod 77309411328), clock 33, endpoint 26855246 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨5358939922, 77309411328⟩, 33, [], 33⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5358939922 77309411328 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 9140 (mod 131072): B = 5391380242 (mod 77309411328), clock 33, endpoint 27017813 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨5391380242, 77309411328⟩, 33, [], 33⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5391380242 77309411328 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 9228 (mod 131072): B = 5443284754 (mod 77309411328), clock 33, endpoint 27277922 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨5443284754, 77309411328⟩, 33, [], 33⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5443284754 77309411328 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 9234 (mod 131072): B = 5446823698 (mod 77309411328), clock 33, endpoint 81886970 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨5446823698, 77309411328⟩, 33, [], 33⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446823698 77309411328 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 9311 (mod 131072): B = 5492240146 (mod 77309411328), clock 33, endpoint 27523253 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨5492240146, 77309411328⟩, 33, [], 33⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5492240146 77309411328 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 9483 (mod 131072): B = 5593689874 (mod 77309411328), clock 33, endpoint 9343883 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨5593689874, 77309411328⟩, 33, [], 33⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5593689874 77309411328 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 9820 (mod 131072): B = 5792460562 (mod 77309411328), clock 33, endpoint 29027747 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨5792460562, 77309411328⟩, 33, [], 33⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5792460562 77309411328 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 10045 (mod 131072): B = 5925170962 (mod 77309411328), clock 33, endpoint 89078393 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨5925170962, 77309411328⟩, 33, [], 33⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5925170962 77309411328 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 10050 (mod 131072): B = 5928120082 (mod 77309411328), clock 33, endpoint 802104545 + 10460353203 z. -/
def route64 : Chain :=
  ⟨⟨5928120082, 77309411328⟩, 33, [], 33⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5928120082 77309411328 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 10443 (mod 131072): B = 6159920914 (mod 77309411328), clock 33, endpoint 30869201 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨6159920914, 77309411328⟩, 33, [], 33⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159920914 77309411328 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 10478 (mod 131072): B = 6180564754 (mod 77309411328), clock 33, endpoint 92917955 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨6180564754, 77309411328⟩, 33, [], 33⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6180564754 77309411328 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 10538 (mod 131072): B = 6215954194 (mod 77309411328), clock 33, endpoint 280349984 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨6215954194, 77309411328⟩, 33, [], 33⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215954194 77309411328 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 10717 (mod 131072): B = 6321532690 (mod 77309411328), clock 33, endpoint 31679084 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨6321532690, 77309411328⟩, 33, [], 33⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6321532690 77309411328 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 10727 (mod 131072): B = 6327430930 (mod 77309411328), clock 33, endpoint 10569548 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨6327430930, 77309411328⟩, 33, [], 33⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6327430930 77309411328 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 10743 (mod 131072): B = 6336868114 (mod 77309411328), clock 33, endpoint 31755935 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨6336868114, 77309411328⟩, 33, [], 33⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6336868114 77309411328 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 10839 (mod 131072): B = 6393491218 (mod 77309411328), clock 33, endpoint 10679897 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨6393491218, 77309411328⟩, 33, [], 33⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6393491218 77309411328 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 11022 (mod 131072): B = 6501429010 (mod 77309411328), clock 33, endpoint 97741793 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨6501429010, 77309411328⟩, 33, [], 33⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6501429010 77309411328 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 11162 (mod 131072): B = 6584004370 (mod 77309411328), clock 33, endpoint 2672546987 + 31381059609 z. -/
def route73 : Chain :=
  ⟨⟨6584004370, 77309411328⟩, 33, [], 33⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6584004370 77309411328 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 11278 (mod 131072): B = 6652423954 (mod 77309411328), clock 33, endpoint 300035504 + 3486784401 z. -/
def route74 : Chain :=
  ⟨⟨6652423954, 77309411328⟩, 33, [], 33⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6652423954 77309411328 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 11364 (mod 131072): B = 6703148818 (mod 77309411328), clock 33, endpoint 33591476 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨6703148818, 77309411328⟩, 33, [], 33⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6703148818 77309411328 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 11467 (mod 131072): B = 6763900690 (mod 77309411328), clock 33, endpoint 3766214 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨6763900690, 77309411328⟩, 33, [], 33⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6763900690 77309411328 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 11471 (mod 131072): B = 6766259986 (mod 77309411328), clock 33, endpoint 33907745 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨6766259986, 77309411328⟩, 33, [], 33⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766259986 77309411328 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 11799 (mod 131072): B = 6959722258 (mod 77309411328), clock 33, endpoint 34877243 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨6959722258, 77309411328⟩, 33, [], 33⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6959722258 77309411328 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 11980 (mod 131072): B = 7066480402 (mod 77309411328), clock 33, endpoint 35412239 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨7066480402, 77309411328⟩, 33, [], 33⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7066480402 77309411328 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 12024 (mod 131072): B = 7092432658 (mod 77309411328), clock 33, endpoint 106626881 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨7092432658, 77309411328⟩, 33, [], 33⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7092432658 77309411328 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 12742 (mod 131072): B = 7515926290 (mod 77309411328), clock 33, endpoint 12554849 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨7515926290, 77309411328⟩, 33, [], 33⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7515926290 77309411328 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 13026 (mod 131072): B = 7683436306 (mod 77309411328), clock 33, endpoint 346535894 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨7683436306, 77309411328⟩, 33, [], 33⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7683436306 77309411328 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 13146 (mod 131072): B = 7754215186 (mod 77309411328), clock 33, endpoint 349728140 + 3486784401 z. -/
def route83 : Chain :=
  ⟨⟨7754215186, 77309411328⟩, 33, [], 33⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7754215186 77309411328 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 13215 (mod 131072): B = 7794913042 (mod 77309411328), clock 33, endpoint 13020878 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨7794913042, 77309411328⟩, 33, [], 33⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7794913042 77309411328 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 13362 (mod 131072): B = 7881617170 (mod 77309411328), clock 33, endpoint 39497132 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨7881617170, 77309411328⟩, 33, [], 33⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7881617170 77309411328 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 13550 (mod 131072): B = 7992504082 (mod 77309411328), clock 33, endpoint 360475373 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨7992504082, 77309411328⟩, 33, [], 33⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7992504082 77309411328 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 13591 (mod 131072): B = 8016686866 (mod 77309411328), clock 33, endpoint 13391336 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨8016686866, 77309411328⟩, 33, [], 33⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8016686866 77309411328 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 13695 (mod 131072): B = 8078028562 (mod 77309411328), clock 33, endpoint 40481408 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨8078028562, 77309411328⟩, 33, [], 33⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8078028562 77309411328 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 13733 (mod 131072): B = 8100441874 (mod 77309411328), clock 33, endpoint 40593728 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨8100441874, 77309411328⟩, 33, [], 33⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8100441874 77309411328 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 14090 (mod 131072): B = 8311009042 (mod 77309411328), clock 33, endpoint 374840480 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨8311009042, 77309411328⟩, 33, [], 33⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311009042 77309411328 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 14173 (mod 131072): B = 8359964434 (mod 77309411328), clock 33, endpoint 41894273 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨8359964434, 77309411328⟩, 33, [], 33⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359964434 77309411328 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 14343 (mod 131072): B = 8460234514 (mod 77309411328), clock 33, endpoint 127190270 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨8460234514, 77309411328⟩, 33, [], 33⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8460234514 77309411328 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 14927 (mod 131072): B = 8804691730 (mod 77309411328), clock 33, endpoint 44122934 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨8804691730, 77309411328⟩, 33, [], 33⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8804691730 77309411328 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 14938 (mod 131072): B = 8811179794 (mod 77309411328), clock 33, endpoint 1192197062 + 10460353203 z. -/
def route94 : Chain :=
  ⟨⟨8811179794, 77309411328⟩, 33, [], 33⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811179794 77309411328 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 15004 (mod 131072): B = 8850108178 (mod 77309411328), clock 33, endpoint 14783510 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨8850108178, 77309411328⟩, 33, [], 33⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8850108178 77309411328 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 15114 (mod 131072): B = 8914988818 (mod 77309411328), clock 33, endpoint 1206242948 + 10460353203 z. -/
def route96 : Chain :=
  ⟨⟨8914988818, 77309411328⟩, 33, [], 33⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8914988818 77309411328 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 15230 (mod 131072): B = 8983408402 (mod 77309411328), clock 33, endpoint 15006179 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨8983408402, 77309411328⟩, 33, [], 33⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983408402 77309411328 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 15436 (mod 131072): B = 9104912146 (mod 77309411328), clock 33, endpoint 45627428 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨9104912146, 77309411328⟩, 33, [], 33⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9104912146 77309411328 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 15448 (mod 131072): B = 9111990034 (mod 77309411328), clock 33, endpoint 45662897 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨9111990034, 77309411328⟩, 33, [], 33⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9111990034 77309411328 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 15662 (mod 131072): B = 9238212370 (mod 77309411328), clock 33, endpoint 46295435 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨9238212370, 77309411328⟩, 33, [], 33⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9238212370 77309411328 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 15738 (mod 131072): B = 9283038994 (mod 77309411328), clock 33, endpoint 1256041991 + 10460353203 z. -/
def route101 : Chain :=
  ⟨⟨9283038994, 77309411328⟩, 33, [], 33⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9283038994 77309411328 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 15837 (mod 131072): B = 9341431570 (mod 77309411328), clock 33, endpoint 140438090 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨9341431570, 77309411328⟩, 33, [], 33⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9341431570 77309411328 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 15982 (mod 131072): B = 9426956050 (mod 77309411328), clock 33, endpoint 141723857 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨9426956050, 77309411328⟩, 33, [], 33⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9426956050 77309411328 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 16082 (mod 131072): B = 9485938450 (mod 77309411328), clock 33, endpoint 142610591 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨9485938450, 77309411328⟩, 33, [], 33⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485938450 77309411328 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 16114 (mod 131072): B = 9504812818 (mod 77309411328), clock 33, endpoint 47631449 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨9504812818, 77309411328⟩, 33, [], 33⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9504812818 77309411328 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 16171 (mod 131072): B = 9538432786 (mod 77309411328), clock 33, endpoint 47799929 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨9538432786, 77309411328⟩, 33, [], 33⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9538432786 77309411328 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 16248 (mod 131072): B = 9583849234 (mod 77309411328), clock 33, endpoint 16009175 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨9583849234, 77309411328⟩, 33, [], 33⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9583849234 77309411328 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 16308 (mod 131072): B = 9619238674 (mod 77309411328), clock 33, endpoint 144614612 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨9619238674, 77309411328⟩, 33, [], 33⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9619238674 77309411328 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 16434 (mod 131072): B = 9693556498 (mod 77309411328), clock 33, endpoint 145731899 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨9693556498, 77309411328⟩, 33, [], 33⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9693556498 77309411328 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 16447 (mod 131072): B = 9701224210 (mod 77309411328), clock 33, endpoint 48615725 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨9701224210, 77309411328⟩, 33, [], 33⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9701224210 77309411328 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 16578 (mod 131072): B = 9778491154 (mod 77309411328), clock 33, endpoint 441026390 + 3486784401 z. -/
def route111 : Chain :=
  ⟨⟨9778491154, 77309411328⟩, 33, [], 33⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9778491154 77309411328 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 16711 (mod 131072): B = 9856937746 (mod 77309411328), clock 33, endpoint 49396052 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨9856937746, 77309411328⟩, 33, [], 33⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9856937746 77309411328 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 16730 (mod 131072): B = 9868144402 (mod 77309411328), clock 33, endpoint 445069901 + 3486784401 z. -/
def route113 : Chain :=
  ⟨⟨9868144402, 77309411328⟩, 33, [], 33⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9868144402 77309411328 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 17000 (mod 131072): B = 10027396882 (mod 77309411328), clock 33, endpoint 150750821 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨10027396882, 77309411328⟩, 33, [], 33⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10027396882 77309411328 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 17066 (mod 131072): B = 10066325266 (mod 77309411328), clock 33, endpoint 151336064 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨10066325266, 77309411328⟩, 33, [], 33⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10066325266 77309411328 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 17189 (mod 131072): B = 10138873618 (mod 77309411328), clock 33, endpoint 50808917 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨10138873618, 77309411328⟩, 33, [], 33⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10138873618 77309411328 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 17228 (mod 131072): B = 10161876754 (mod 77309411328), clock 33, endpoint 16974731 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨10161876754, 77309411328⟩, 33, [], 33⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10161876754 77309411328 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 17565 (mod 131072): B = 10360647442 (mod 77309411328), clock 33, endpoint 467282621 + 3486784401 z. -/
def route118 : Chain :=
  ⟨⟨10360647442, 77309411328⟩, 33, [], 33⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10360647442 77309411328 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 17602 (mod 131072): B = 10382470930 (mod 77309411328), clock 33, endpoint 1404800678 + 10460353203 z. -/
def route119 : Chain :=
  ⟨⟨10382470930, 77309411328⟩, 33, [], 33⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10382470930 77309411328 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 17735 (mod 131072): B = 10460917522 (mod 77309411328), clock 33, endpoint 157268324 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨10460917522, 77309411328⟩, 33, [], 33⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10460917522 77309411328 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 17780 (mod 131072): B = 10487459602 (mod 77309411328), clock 33, endpoint 473002058 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨10487459602, 77309411328⟩, 33, [], 33⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10487459602 77309411328 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 17904 (mod 131072): B = 10560597778 (mod 77309411328), clock 33, endpoint 1428902147 + 10460353203 z. -/
def route122 : Chain :=
  ⟨⟨10560597778, 77309411328⟩, 33, [], 33⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10560597778 77309411328 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 18301 (mod 131072): B = 10794757906 (mod 77309411328), clock 33, endpoint 162287246 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨10794757906, 77309411328⟩, 33, [], 33⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10794757906 77309411328 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 18528 (mod 131072): B = 10928647954 (mod 77309411328), clock 33, endpoint 54766712 + 387420489 z. -/
def route124 : Chain :=
  ⟨⟨10928647954, 77309411328⟩, 33, [], 33⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10928647954 77309411328 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 18671 (mod 131072): B = 11012992786 (mod 77309411328), clock 33, endpoint 55189388 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨11012992786, 77309411328⟩, 33, [], 33⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11012992786 77309411328 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 18736 (mod 131072): B = 11051331346 (mod 77309411328), clock 33, endpoint 18460505 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨11051331346, 77309411328⟩, 33, [], 33⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11051331346 77309411328 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 18828 (mod 131072): B = 11105595154 (mod 77309411328), clock 33, endpoint 55653446 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨11105595154, 77309411328⟩, 33, [], 33⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11105595154 77309411328 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 18884 (mod 131072): B = 11138625298 (mod 77309411328), clock 33, endpoint 167456909 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨11138625298, 77309411328⟩, 33, [], 33⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11138625298 77309411328 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 18981 (mod 131072): B = 11195838226 (mod 77309411328), clock 33, endpoint 18701894 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨11195838226, 77309411328⟩, 33, [], 33⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11195838226 77309411328 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 19168 (mod 131072): B = 11306135314 (mod 77309411328), clock 33, endpoint 56658413 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨11306135314, 77309411328⟩, 33, [], 33⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11306135314 77309411328 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 19386 (mod 131072): B = 11434716946 (mod 77309411328), clock 33, endpoint 515724956 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨11434716946, 77309411328⟩, 33, [], 33⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11434716946 77309411328 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 19554 (mod 131072): B = 11533807378 (mod 77309411328), clock 33, endpoint 173398034 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨11533807378, 77309411328⟩, 33, [], 33⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11533807378 77309411328 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 20412 (mod 131072): B = 12039876370 (mod 77309411328), clock 33, endpoint 60335408 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨12039876370, 77309411328⟩, 33, [], 33⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12039876370 77309411328 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 20508 (mod 131072): B = 12096499474 (mod 77309411328), clock 33, endpoint 20206388 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨12096499474, 77309411328⟩, 33, [], 33⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12096499474 77309411328 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 20630 (mod 131072): B = 12168458002 (mod 77309411328), clock 33, endpoint 548817911 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨12168458002, 77309411328⟩, 33, [], 33⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12168458002 77309411328 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 20655 (mod 131072): B = 12183203602 (mod 77309411328), clock 33, endpoint 183160988 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨12183203602, 77309411328⟩, 33, [], 33⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12183203602 77309411328 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 20679 (mod 131072): B = 12197359378 (mod 77309411328), clock 33, endpoint 20374868 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨12197359378, 77309411328⟩, 33, [], 33⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12197359378 77309411328 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 20695 (mod 131072): B = 12206796562 (mod 77309411328), clock 33, endpoint 61171895 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨12206796562, 77309411328⟩, 33, [], 33⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12206796562 77309411328 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 20844 (mod 131072): B = 12294680338 (mod 77309411328), clock 33, endpoint 1663532255 + 10460353203 z. -/
def route139 : Chain :=
  ⟨⟨12294680338, 77309411328⟩, 33, [], 33⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12294680338 77309411328 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 20960 (mod 131072): B = 12363099922 (mod 77309411328), clock 33, endpoint 20651726 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨12363099922, 77309411328⟩, 33, [], 33⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12363099922 77309411328 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 21016 (mod 131072): B = 12396130066 (mod 77309411328), clock 33, endpoint 62120702 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨12396130066, 77309411328⟩, 33, [], 33⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12396130066 77309411328 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 21471 (mod 131072): B = 12664499986 (mod 77309411328), clock 33, endpoint 21155195 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨12664499986, 77309411328⟩, 33, [], 33⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12664499986 77309411328 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 21639 (mod 131072): B = 12763590418 (mod 77309411328), clock 33, endpoint 63962156 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨12763590418, 77309411328⟩, 33, [], 33⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12763590418 77309411328 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 22090 (mod 131072): B = 13029601042 (mod 77309411328), clock 33, endpoint 587656910 + 3486784401 z. -/
def route144 : Chain :=
  ⟨⟨13029601042, 77309411328⟩, 33, [], 33⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13029601042 77309411328 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 22487 (mod 131072): B = 13263761170 (mod 77309411328), clock 33, endpoint 22156220 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨13263761170, 77309411328⟩, 33, [], 33⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13263761170 77309411328 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 22663 (mod 131072): B = 13367570194 (mod 77309411328), clock 33, endpoint 7443209 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨13367570194, 77309411328⟩, 33, [], 33⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13367570194 77309411328 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 22708 (mod 131072): B = 13394112274 (mod 77309411328), clock 33, endpoint 201365660 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨13394112274, 77309411328⟩, 33, [], 33⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13394112274 77309411328 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 23203 (mod 131072): B = 13686075154 (mod 77309411328), clock 33, endpoint 22861667 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨13686075154, 77309411328⟩, 33, [], 33⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13686075154 77309411328 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 23286 (mod 131072): B = 13735030546 (mod 77309411328), clock 33, endpoint 206490989 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨13735030546, 77309411328⟩, 33, [], 33⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13735030546 77309411328 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 23370 (mod 131072): B = 13784575762 (mod 77309411328), clock 33, endpoint 207235847 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨13784575762, 77309411328⟩, 33, [], 33⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13784575762 77309411328 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 23402 (mod 131072): B = 13803450130 (mod 77309411328), clock 33, endpoint 69173201 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨13803450130, 77309411328⟩, 33, [], 33⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13803450130 77309411328 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 23486 (mod 131072): B = 13852995346 (mod 77309411328), clock 33, endpoint 23140496 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨13852995346, 77309411328⟩, 33, [], 33⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13852995346 77309411328 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 23543 (mod 131072): B = 13886615314 (mod 77309411328), clock 33, endpoint 23196656 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨13886615314, 77309411328⟩, 33, [], 33⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13886615314 77309411328 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 23860 (mod 131072): B = 14073589522 (mod 77309411328), clock 33, endpoint 211580849 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨14073589522, 77309411328⟩, 33, [], 33⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14073589522 77309411328 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 23995 (mod 131072): B = 14153215762 (mod 77309411328), clock 33, endpoint 23641994 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨14153215762, 77309411328⟩, 33, [], 33⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14153215762 77309411328 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 24144 (mod 131072): B = 14241099538 (mod 77309411328), clock 33, endpoint 71366393 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨14241099538, 77309411328⟩, 33, [], 33⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14241099538 77309411328 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 24214 (mod 131072): B = 14282387218 (mod 77309411328), clock 33, endpoint 644159672 + 3486784401 z. -/
def route157 : Chain :=
  ⟨⟨14282387218, 77309411328⟩, 33, [], 33⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14282387218 77309411328 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 24221 (mod 131072): B = 14286515986 (mod 77309411328), clock 33, endpoint 23864663 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨14286515986, 77309411328⟩, 33, [], 33⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14286515986 77309411328 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 24362 (mod 131072): B = 14369681170 (mod 77309411328), clock 33, endpoint 648096776 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨14369681170, 77309411328⟩, 33, [], 33⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14369681170 77309411328 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 24370 (mod 131072): B = 14374399762 (mod 77309411328), clock 33, endpoint 72034400 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨14374399762, 77309411328⟩, 33, [], 33⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14374399762 77309411328 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 24382 (mod 131072): B = 14381477650 (mod 77309411328), clock 33, endpoint 72069869 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨14381477650, 77309411328⟩, 33, [], 33⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14381477650 77309411328 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 24439 (mod 131072): B = 14415097618 (mod 77309411328), clock 33, endpoint 72238349 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨14415097618, 77309411328⟩, 33, [], 33⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14415097618 77309411328 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 24532 (mod 131072): B = 14469951250 (mod 77309411328), clock 33, endpoint 652619126 + 3486784401 z. -/
def route163 : Chain :=
  ⟨⟨14469951250, 77309411328⟩, 33, [], 33⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14469951250 77309411328 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 24578 (mod 131072): B = 14497083154 (mod 77309411328), clock 33, endpoint 653842820 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨14497083154, 77309411328⟩, 33, [], 33⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14497083154 77309411328 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 24618 (mod 131072): B = 14520676114 (mod 77309411328), clock 33, endpoint 218302301 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨14520676114, 77309411328⟩, 33, [], 33⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14520676114 77309411328 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 25029 (mod 131072): B = 14763093778 (mod 77309411328), clock 33, endpoint 665840351 + 3486784401 z. -/
def route166 : Chain :=
  ⟨⟨14763093778, 77309411328⟩, 33, [], 33⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14763093778 77309411328 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 25196 (mod 131072): B = 14861594386 (mod 77309411328), clock 33, endpoint 223427630 + 1162261467 z. -/
def route167 : Chain :=
  ⟨⟨14861594386, 77309411328⟩, 33, [], 33⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14861594386 77309411328 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 25306 (mod 131072): B = 14926475026 (mod 77309411328), clock 33, endpoint 2019627344 + 10460353203 z. -/
def route168 : Chain :=
  ⟨⟨14926475026, 77309411328⟩, 33, [], 33⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14926475026 77309411328 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 25603 (mod 131072): B = 15101652754 (mod 77309411328), clock 33, endpoint 8408765 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨15101652754, 77309411328⟩, 33, [], 33⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15101652754 77309411328 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 25858 (mod 131072): B = 15252057874 (mod 77309411328), clock 33, endpoint 229297817 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨15252057874, 77309411328⟩, 33, [], 33⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15252057874 77309411328 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 25890 (mod 131072): B = 15270932242 (mod 77309411328), clock 33, endpoint 76527191 + 387420489 z. -/
def route171 : Chain :=
  ⟨⟨15270932242, 77309411328⟩, 33, [], 33⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15270932242 77309411328 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 26123 (mod 131072): B = 15408361234 (mod 77309411328), clock 33, endpoint 77215889 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨15408361234, 77309411328⟩, 33, [], 33⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15408361234 77309411328 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 26141 (mod 131072): B = 15418978066 (mod 77309411328), clock 33, endpoint 231807278 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨15418978066, 77309411328⟩, 33, [], 33⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15418978066 77309411328 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 26200 (mod 131072): B = 15453777682 (mod 77309411328), clock 33, endpoint 25814495 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨15453777682, 77309411328⟩, 33, [], 33⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15453777682 77309411328 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 26348 (mod 131072): B = 15541071634 (mod 77309411328), clock 33, endpoint 233642819 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨15541071634, 77309411328⟩, 33, [], 33⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15541071634 77309411328 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 26639 (mod 131072): B = 15712710418 (mod 77309411328), clock 33, endpoint 236223218 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨15712710418, 77309411328⟩, 33, [], 33⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15712710418 77309411328 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 26644 (mod 131072): B = 15715659538 (mod 77309411328), clock 33, endpoint 78755852 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨15715659538, 77309411328⟩, 33, [], 33⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15715659538 77309411328 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 26792 (mod 131072): B = 15802953490 (mod 77309411328), clock 33, endpoint 237579923 + 1162261467 z. -/
def route178 : Chain :=
  ⟨⟨15802953490, 77309411328⟩, 33, [], 33⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15802953490 77309411328 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 26850 (mod 131072): B = 15837163282 (mod 77309411328), clock 33, endpoint 714282686 + 3486784401 z. -/
def route179 : Chain :=
  ⟨⟨15837163282, 77309411328⟩, 33, [], 33⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15837163282 77309411328 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 26908 (mod 131072): B = 15871373074 (mod 77309411328), clock 33, endpoint 79536179 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨15871373074, 77309411328⟩, 33, [], 33⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15871373074 77309411328 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 26952 (mod 131072): B = 15897325330 (mod 77309411328), clock 33, endpoint 238998701 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨15897325330, 77309411328⟩, 33, [], 33⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15897325330 77309411328 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 26992 (mod 131072): B = 15920918290 (mod 77309411328), clock 33, endpoint 26594822 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨15920918290, 77309411328⟩, 33, [], 33⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15920918290 77309411328 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 27106 (mod 131072): B = 15988158226 (mod 77309411328), clock 33, endpoint 240364271 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨15988158226, 77309411328⟩, 33, [], 33⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15988158226 77309411328 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 27122 (mod 131072): B = 15997595410 (mod 77309411328), clock 33, endpoint 80168717 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨15997595410, 77309411328⟩, 33, [], 33⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15997595410 77309411328 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 27732 (mod 131072): B = 16357388050 (mod 77309411328), clock 33, endpoint 737745698 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨16357388050, 77309411328⟩, 33, [], 33⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16357388050 77309411328 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 27744 (mod 131072): B = 16364465938 (mod 77309411328), clock 33, endpoint 246021644 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨16364465938, 77309411328⟩, 33, [], 33⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16364465938 77309411328 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 27979 (mod 131072): B = 16503074578 (mod 77309411328), clock 33, endpoint 9189092 + 43046721 z. -/
def route187 : Chain :=
  ⟨⟨16503074578, 77309411328⟩, 33, [], 33⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16503074578 77309411328 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 28282 (mod 131072): B = 16681791250 (mod 77309411328), clock 33, endpoint 752376827 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨16681791250, 77309411328⟩, 33, [], 33⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16681791250 77309411328 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 28308 (mod 131072): B = 16697126674 (mod 77309411328), clock 33, endpoint 2259205445 + 10460353203 z. -/
def route189 : Chain :=
  ⟨⟨16697126674, 77309411328⟩, 33, [], 33⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16697126674 77309411328 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 28874 (mod 131072): B = 17030967058 (mod 77309411328), clock 33, endpoint 256041749 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨17030967058, 77309411328⟩, 33, [], 33⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17030967058 77309411328 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 28933 (mod 131072): B = 17065766674 (mod 77309411328), clock 33, endpoint 28507214 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨17065766674, 77309411328⟩, 33, [], 33⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17065766674 77309411328 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 29387 (mod 131072): B = 17333546770 (mod 77309411328), clock 33, endpoint 28954523 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨17333546770, 77309411328⟩, 33, [], 33⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17333546770 77309411328 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 29423 (mod 131072): B = 17354780434 (mod 77309411328), clock 33, endpoint 28989992 + 129140163 z. -/
def route193 : Chain :=
  ⟨⟨17354780434, 77309411328⟩, 33, [], 33⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17354780434 77309411328 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 29466 (mod 131072): B = 17380142866 (mod 77309411328), clock 33, endpoint 783873659 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨17380142866, 77309411328⟩, 33, [], 33⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17380142866 77309411328 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 29642 (mod 131072): B = 17483951890 (mod 77309411328), clock 33, endpoint 788555621 + 3486784401 z. -/
def route195 : Chain :=
  ⟨⟨17483951890, 77309411328⟩, 33, [], 33⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17483951890 77309411328 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 29778 (mod 131072): B = 17564167954 (mod 77309411328), clock 33, endpoint 21388684493 + 94143178827 z. -/
def route196 : Chain :=
  ⟨⟨17564167954, 77309411328⟩, 33, [], 33⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17564167954 77309411328 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 29855 (mod 131072): B = 17609584402 (mod 77309411328), clock 33, endpoint 88246874 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨17609584402, 77309411328⟩, 33, [], 33⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17609584402 77309411328 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 29867 (mod 131072): B = 17616662290 (mod 77309411328), clock 33, endpoint 88282343 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨17616662290, 77309411328⟩, 33, [], 33⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17616662290 77309411328 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 29896 (mod 131072): B = 17633767186 (mod 77309411328), clock 33, endpoint 29456021 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨17633767186, 77309411328⟩, 33, [], 33⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17633767186 77309411328 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 30364 (mod 131072): B = 17909804818 (mod 77309411328), clock 33, endpoint 89751368 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨17909804818, 77309411328⟩, 33, [], 33⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17909804818 77309411328 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 31362 (mod 131072): B = 18498449170 (mod 77309411328), clock 33, endpoint 278103719 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨18498449170, 77309411328⟩, 33, [], 33⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18498449170 77309411328 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 31608 (mod 131072): B = 18643545874 (mod 77309411328), clock 33, endpoint 93428363 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨18643545874, 77309411328⟩, 33, [], 33⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18643545874 77309411328 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 31685 (mod 131072): B = 18688962322 (mod 77309411328), clock 33, endpoint 31218653 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨18688962322, 77309411328⟩, 33, [], 33⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18688962322 77309411328 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 31703 (mod 131072): B = 18699579154 (mod 77309411328), clock 33, endpoint 93709163 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨18699579154, 77309411328⟩, 33, [], 33⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18699579154 77309411328 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 31704 (mod 131072): B = 18700168978 (mod 77309411328), clock 33, endpoint 31237373 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨18700168978, 77309411328⟩, 33, [], 33⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18700168978 77309411328 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 32130 (mod 131072): B = 18951434002 (mod 77309411328), clock 33, endpoint 854741531 + 3486784401 z. -/
def route206 : Chain :=
  ⟨⟨18951434002, 77309411328⟩, 33, [], 33⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18951434002 77309411328 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 32156 (mod 131072): B = 18966769426 (mod 77309411328), clock 33, endpoint 31682711 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨18966769426, 77309411328⟩, 33, [], 33⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18966769426 77309411328 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 32703 (mod 131072): B = 19289403154 (mod 77309411328), clock 33, endpoint 32221649 + 129140163 z. -/
def route208 : Chain :=
  ⟨⟨19289403154, 77309411328⟩, 33, [], 33⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19289403154 77309411328 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 32955 (mod 131072): B = 19438038802 (mod 77309411328), clock 33, endpoint 10823312 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨19438038802, 77309411328⟩, 33, [], 33⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19438038802 77309411328 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 33128 (mod 131072): B = 19540078354 (mod 77309411328), clock 33, endpoint 97921154 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨19540078354, 77309411328⟩, 33, [], 33⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19540078354 77309411328 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 33197 (mod 131072): B = 19580776210 (mod 77309411328), clock 33, endpoint 98125103 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨19580776210, 77309411328⟩, 33, [], 33⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19580776210 77309411328 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 33456 (mod 131072): B = 19733540626 (mod 77309411328), clock 33, endpoint 98890652 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨19733540626, 77309411328⟩, 33, [], 33⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19733540626 77309411328 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 33599 (mod 131072): B = 19817885458 (mod 77309411328), clock 33, endpoint 99313328 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨19817885458, 77309411328⟩, 33, [], 33⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19817885458 77309411328 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 33605 (mod 131072): B = 19821424402 (mod 77309411328), clock 33, endpoint 297993188 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨19821424402, 77309411328⟩, 33, [], 33⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19821424402 77309411328 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 33743 (mod 131072): B = 19902820114 (mod 77309411328), clock 33, endpoint 299216882 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨19902820114, 77309411328⟩, 33, [], 33⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19902820114 77309411328 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 34077 (mod 131072): B = 20099821330 (mod 77309411328), clock 33, endpoint 100726193 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨20099821330, 77309411328⟩, 33, [], 33⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20099821330 77309411328 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 34416 (mod 131072): B = 20299771666 (mod 77309411328), clock 33, endpoint 305184611 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨20299771666, 77309411328⟩, 33, [], 33⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20299771666 77309411328 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 34442 (mod 131072): B = 20315107090 (mod 77309411328), clock 33, endpoint 916245479 + 3486784401 z. -/
def route218 : Chain :=
  ⟨⟨20315107090, 77309411328⟩, 33, [], 33⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20315107090 77309411328 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 34478 (mod 131072): B = 20336340754 (mod 77309411328), clock 33, endpoint 305734385 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨20336340754, 77309411328⟩, 33, [], 33⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20336340754 77309411328 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 34484 (mod 131072): B = 20339879698 (mod 77309411328), clock 33, endpoint 917362766 + 3486784401 z. -/
def route220 : Chain :=
  ⟨⟨20339879698, 77309411328⟩, 33, [], 33⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20339879698 77309411328 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 34570 (mod 131072): B = 20390604562 (mod 77309411328), clock 33, endpoint 306550181 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨20390604562, 77309411328⟩, 33, [], 33⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20390604562 77309411328 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 34660 (mod 131072): B = 20443688722 (mod 77309411328), clock 33, endpoint 922044728 + 3486784401 z. -/
def route222 : Chain :=
  ⟨⟨20443688722, 77309411328⟩, 33, [], 33⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20443688722 77309411328 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 35088 (mod 131072): B = 20696133394 (mod 77309411328), clock 33, endpoint 103714490 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨20696133394, 77309411328⟩, 33, [], 33⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20696133394 77309411328 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 35316 (mod 131072): B = 20830613266 (mod 77309411328), clock 33, endpoint 939495674 + 3486784401 z. -/
def route224 : Chain :=
  ⟨⟨20830613266, 77309411328⟩, 33, [], 33⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20830613266 77309411328 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 35508 (mod 131072): B = 20943859474 (mod 77309411328), clock 33, endpoint 2833809806 + 10460353203 z. -/
def route225 : Chain :=
  ⟨⟨20943859474, 77309411328⟩, 33, [], 33⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20943859474 77309411328 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 35566 (mod 131072): B = 20978069266 (mod 77309411328), clock 33, endpoint 105127355 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨20978069266, 77309411328⟩, 33, [], 33⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20978069266 77309411328 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 35583 (mod 131072): B = 20988096274 (mod 77309411328), clock 33, endpoint 315532808 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨20988096274, 77309411328⟩, 33, [], 33⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20988096274 77309411328 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 35607 (mod 131072): B = 21002252050 (mod 77309411328), clock 33, endpoint 35082848 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨21002252050, 77309411328⟩, 33, [], 33⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21002252050 77309411328 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 35643 (mod 131072): B = 21023485714 (mod 77309411328), clock 33, endpoint 35118317 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨21023485714, 77309411328⟩, 33, [], 33⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21023485714 77309411328 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 35861 (mod 131072): B = 21152067346 (mod 77309411328), clock 33, endpoint 105999311 + 387420489 z. -/
def route230 : Chain :=
  ⟨⟨21152067346, 77309411328⟩, 33, [], 33⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21152067346 77309411328 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 36244 (mod 131072): B = 21377969938 (mod 77309411328), clock 33, endpoint 107131376 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨21377969938, 77309411328⟩, 33, [], 33⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21377969938 77309411328 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 36351 (mod 131072): B = 21441081106 (mod 77309411328), clock 33, endpoint 107447645 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨21441081106, 77309411328⟩, 33, [], 33⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21441081106 77309411328 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 36395 (mod 131072): B = 21467033362 (mod 77309411328), clock 33, endpoint 322733099 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨21467033362, 77309411328⟩, 33, [], 33⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21467033362 77309411328 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 36397 (mod 131072): B = 21468213010 (mod 77309411328), clock 33, endpoint 35861204 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨21468213010, 77309411328⟩, 33, [], 33⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21468213010 77309411328 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 36661 (mod 131072): B = 21623926546 (mod 77309411328), clock 33, endpoint 36121313 + 129140163 z. -/
def route235 : Chain :=
  ⟨⟨21623926546, 77309411328⟩, 33, [], 33⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21623926546 77309411328 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 36930 (mod 131072): B = 21782589202 (mod 77309411328), clock 33, endpoint 982431389 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨21782589202, 77309411328⟩, 33, [], 33⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21782589202 77309411328 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 36972 (mod 131072): B = 21807361810 (mod 77309411328), clock 33, endpoint 983548676 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨21807361810, 77309411328⟩, 33, [], 33⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21807361810 77309411328 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 37058 (mod 131072): B = 21858086674 (mod 77309411328), clock 33, endpoint 328612151 + 1162261467 z. -/
def route238 : Chain :=
  ⟨⟨21858086674, 77309411328⟩, 33, [], 33⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21858086674 77309411328 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 37093 (mod 131072): B = 21878730514 (mod 77309411328), clock 33, endpoint 109640837 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨21878730514, 77309411328⟩, 33, [], 33⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21878730514 77309411328 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 37319 (mod 131072): B = 22012030738 (mod 77309411328), clock 33, endpoint 110308844 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨22012030738, 77309411328⟩, 33, [], 33⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22012030738 77309411328 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 37326 (mod 131072): B = 22016159506 (mod 77309411328), clock 33, endpoint 330988601 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨22016159506, 77309411328⟩, 33, [], 33⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22016159506 77309411328 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 37391 (mod 131072): B = 22054498066 (mod 77309411328), clock 33, endpoint 331564979 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨22054498066, 77309411328⟩, 33, [], 33⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22054498066 77309411328 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 37462 (mod 131072): B = 22096375570 (mod 77309411328), clock 33, endpoint 996583682 + 3486784401 z. -/
def route243 : Chain :=
  ⟨⟨22096375570, 77309411328⟩, 33, [], 33⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22096375570 77309411328 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 38066 (mod 131072): B = 22452629266 (mod 77309411328), clock 33, endpoint 112516814 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨22452629266, 77309411328⟩, 33, [], 33⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22452629266 77309411328 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 38104 (mod 131072): B = 22475042578 (mod 77309411328), clock 33, endpoint 112629134 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨22475042578, 77309411328⟩, 33, [], 33⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22475042578 77309411328 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 38149 (mod 131072): B = 22501584658 (mod 77309411328), clock 33, endpoint 112762145 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨22501584658, 77309411328⟩, 33, [], 33⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22501584658 77309411328 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 38204 (mod 131072): B = 22534024978 (mod 77309411328), clock 33, endpoint 1016322410 + 3486784401 z. -/
def route247 : Chain :=
  ⟨⟨22534024978, 77309411328⟩, 33, [], 33⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22534024978 77309411328 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 38415 (mod 131072): B = 22658477842 (mod 77309411328), clock 33, endpoint 1021935440 + 3486784401 z. -/
def route248 : Chain :=
  ⟨⟨22658477842, 77309411328⟩, 33, [], 33⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22658477842 77309411328 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 38544 (mod 131072): B = 22734565138 (mod 77309411328), clock 33, endpoint 113929679 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨22734565138, 77309411328⟩, 33, [], 33⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22734565138 77309411328 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 38700 (mod 131072): B = 22826577682 (mod 77309411328), clock 33, endpoint 343172342 + 1162261467 z. -/
def route250 : Chain :=
  ⟨⟨22826577682, 77309411328⟩, 33, [], 33⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22826577682 77309411328 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 38887 (mod 131072): B = 22936874770 (mod 77309411328), clock 33, endpoint 38314505 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨22936874770, 77309411328⟩, 33, [], 33⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22936874770 77309411328 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 38923 (mod 131072): B = 22958108434 (mod 77309411328), clock 33, endpoint 38349974 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨22958108434, 77309411328⟩, 33, [], 33⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22958108434 77309411328 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 39134 (mod 131072): B = 23082561298 (mod 77309411328), clock 33, endpoint 115673591 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨23082561298, 77309411328⟩, 33, [], 33⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23082561298 77309411328 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 39175 (mod 131072): B = 23106744082 (mod 77309411328), clock 33, endpoint 12866087 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨23106744082, 77309411328⟩, 33, [], 33⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23106744082 77309411328 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 39310 (mod 131072): B = 23186370322 (mod 77309411328), clock 33, endpoint 116193809 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨23186370322, 77309411328⟩, 33, [], 33⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23186370322 77309411328 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 39316 (mod 131072): B = 23189909266 (mod 77309411328), clock 33, endpoint 348634631 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨23189909266, 77309411328⟩, 33, [], 33⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23189909266 77309411328 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 39581 (mod 131072): B = 23346212626 (mod 77309411328), clock 33, endpoint 116994827 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨23346212626, 77309411328⟩, 33, [], 33⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23346212626 77309411328 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 39636 (mod 131072): B = 23378652946 (mod 77309411328), clock 33, endpoint 1054416548 + 3486784401 z. -/
def route258 : Chain :=
  ⟨⟨23378652946, 77309411328⟩, 33, [], 33⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23378652946 77309411328 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 40127 (mod 131072): B = 23668256530 (mod 77309411328), clock 33, endpoint 355826054 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨23668256530, 77309411328⟩, 33, [], 33⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23668256530 77309411328 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 40167 (mod 131072): B = 23691849490 (mod 77309411328), clock 33, endpoint 39575639 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨23691849490, 77309411328⟩, 33, [], 33⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23691849490 77309411328 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 40208 (mod 131072): B = 23716032274 (mod 77309411328), clock 33, endpoint 356544308 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨23716032274, 77309411328⟩, 33, [], 33⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23716032274 77309411328 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 40554 (mod 131072): B = 23920111378 (mod 77309411328), clock 33, endpoint 119870804 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨23920111378, 77309411328⟩, 33, [], 33⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23920111378 77309411328 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 40583 (mod 131072): B = 23937216274 (mod 77309411328), clock 33, endpoint 39985508 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨23937216274, 77309411328⟩, 33, [], 33⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23937216274 77309411328 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 40662 (mod 131072): B = 23983812370 (mod 77309411328), clock 33, endpoint 1081710254 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨23983812370, 77309411328⟩, 33, [], 33⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23983812370 77309411328 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 40786 (mod 131072): B = 24056950546 (mod 77309411328), clock 33, endpoint 361669637 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨24056950546, 77309411328⟩, 33, [], 33⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24056950546 77309411328 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 40818 (mod 131072): B = 24075824914 (mod 77309411328), clock 33, endpoint 120651131 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨24075824914, 77309411328⟩, 33, [], 33⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24075824914 77309411328 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 41188 (mod 131072): B = 24294059794 (mod 77309411328), clock 33, endpoint 365234312 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨24294059794, 77309411328⟩, 33, [], 33⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24294059794 77309411328 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 41194 (mod 131072): B = 24297598738 (mod 77309411328), clock 33, endpoint 1095862547 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨24297598738, 77309411328⟩, 33, [], 33⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24297598738 77309411328 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 41373 (mod 131072): B = 24403177234 (mod 77309411328), clock 33, endpoint 40763864 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨24403177234, 77309411328⟩, 33, [], 33⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24403177234 77309411328 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 41541 (mod 131072): B = 24502267666 (mod 77309411328), clock 33, endpoint 122788163 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨24502267666, 77309411328⟩, 33, [], 33⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24502267666 77309411328 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 41560 (mod 131072): B = 24513474322 (mod 77309411328), clock 33, endpoint 122844323 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨24513474322, 77309411328⟩, 33, [], 33⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24513474322 77309411328 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 41936 (mod 131072): B = 24735248146 (mod 77309411328), clock 33, endpoint 1115601275 + 3486784401 z. -/
def route272 : Chain :=
  ⟨⟨24735248146, 77309411328⟩, 33, [], 33⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24735248146 77309411328 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 42108 (mod 131072): B = 24836697874 (mod 77309411328), clock 33, endpoint 41488031 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨24836697874, 77309411328⟩, 33, [], 33⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24836697874 77309411328 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 42124 (mod 131072): B = 24846135058 (mod 77309411328), clock 33, endpoint 1120602458 + 3486784401 z. -/
def route274 : Chain :=
  ⟨⟨24846135058, 77309411328⟩, 33, [], 33⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24846135058 77309411328 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 42167 (mod 131072): B = 24871497490 (mod 77309411328), clock 33, endpoint 41546162 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨24871497490, 77309411328⟩, 33, [], 33⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24871497490 77309411328 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 42429 (mod 131072): B = 25026031378 (mod 77309411328), clock 33, endpoint 41804300 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨25026031378, 77309411328⟩, 33, [], 33⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25026031378 77309411328 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 42436 (mod 131072): B = 25030160146 (mod 77309411328), clock 33, endpoint 376300766 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨25030160146, 77309411328⟩, 33, [], 33⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25030160146 77309411328 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 42655 (mod 131072): B = 25159331602 (mod 77309411328), clock 33, endpoint 42026969 + 129140163 z. -/
def route278 : Chain :=
  ⟨⟨25159331602, 77309411328⟩, 33, [], 33⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25159331602 77309411328 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 42672 (mod 131072): B = 25169358610 (mod 77309411328), clock 33, endpoint 378393464 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨25169358610, 77309411328⟩, 33, [], 33⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25169358610 77309411328 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 43042 (mod 131072): B = 25387593490 (mod 77309411328), clock 33, endpoint 127224794 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨25387593490, 77309411328⟩, 33, [], 33⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25387593490 77309411328 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 43352 (mod 131072): B = 25570438930 (mod 77309411328), clock 33, endpoint 42713696 + 129140163 z. -/
def route281 : Chain :=
  ⟨⟨25570438930, 77309411328⟩, 33, [], 33⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25570438930 77309411328 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 43447 (mod 131072): B = 25626472210 (mod 77309411328), clock 33, endpoint 42807296 + 129140163 z. -/
def route282 : Chain :=
  ⟨⟨25626472210, 77309411328⟩, 33, [], 33⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25626472210 77309411328 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 43682 (mod 131072): B = 25765080850 (mod 77309411328), clock 33, endpoint 1162048457 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨25765080850, 77309411328⟩, 33, [], 33⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25765080850 77309411328 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 43863 (mod 131072): B = 25871838994 (mod 77309411328), clock 33, endpoint 43217165 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨25871838994, 77309411328⟩, 33, [], 33⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25871838994 77309411328 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 44351 (mod 131072): B = 26159673106 (mod 77309411328), clock 33, endpoint 43697972 + 129140163 z. -/
def route285 : Chain :=
  ⟨⟨26159673106, 77309411328⟩, 33, [], 33⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26159673106 77309411328 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 44430 (mod 131072): B = 26206269202 (mod 77309411328), clock 33, endpoint 393982265 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨26206269202, 77309411328⟩, 33, [], 33⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26206269202 77309411328 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 44541 (mod 131072): B = 26271739666 (mod 77309411328), clock 33, endpoint 43885172 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨26271739666, 77309411328⟩, 33, [], 33⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26271739666 77309411328 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 44783 (mod 131072): B = 26414477074 (mod 77309411328), clock 33, endpoint 132370814 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨26414477074, 77309411328⟩, 33, [], 33⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26414477074 77309411328 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 44860 (mod 131072): B = 26459893522 (mod 77309411328), clock 33, endpoint 44199470 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨26459893522, 77309411328⟩, 33, [], 33⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26459893522 77309411328 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 44879 (mod 131072): B = 26471100178 (mod 77309411328), clock 33, endpoint 44218190 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨26471100178, 77309411328⟩, 33, [], 33⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26471100178 77309411328 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 45012 (mod 131072): B = 26549546770 (mod 77309411328), clock 33, endpoint 399143063 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨26549546770, 77309411328⟩, 33, [], 33⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26549546770 77309411328 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 45613 (mod 131072): B = 26904030994 (mod 77309411328), clock 33, endpoint 134824115 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨26904030994, 77309411328⟩, 33, [], 33⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26904030994 77309411328 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 45674 (mod 131072): B = 26940010258 (mod 77309411328), clock 33, endpoint 405013250 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨26940010258, 77309411328⟩, 33, [], 33⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26940010258 77309411328 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 45813 (mod 131072): B = 27021995794 (mod 77309411328), clock 33, endpoint 135415271 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨27021995794, 77309411328⟩, 33, [], 33⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27021995794 77309411328 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 46045 (mod 131072): B = 27158834962 (mod 77309411328), clock 33, endpoint 408303038 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨27158834962, 77309411328⟩, 33, [], 33⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27158834962 77309411328 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 46290 (mod 131072): B = 27303341842 (mod 77309411328), clock 33, endpoint 410475539 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨27303341842, 77309411328⟩, 33, [], 33⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27303341842 77309411328 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 46613 (mod 131072): B = 27493854994 (mod 77309411328), clock 33, endpoint 45926633 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨27493854994, 77309411328⟩, 33, [], 33⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27493854994 77309411328 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 46780 (mod 131072): B = 27592355602 (mod 77309411328), clock 33, endpoint 414820541 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨27592355602, 77309411328⟩, 33, [], 33⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27592355602 77309411328 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 46922 (mod 131072): B = 27676110610 (mod 77309411328), clock 33, endpoint 416079704 + 1162261467 z. -/
def route299 : Chain :=
  ⟨⟨27676110610, 77309411328⟩, 33, [], 33⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27676110610 77309411328 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 47045 (mod 131072): B = 27748658962 (mod 77309411328), clock 33, endpoint 139056797 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨27748658962, 77309411328⟩, 33, [], 33⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27748658962 77309411328 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 47179 (mod 131072): B = 27827695378 (mod 77309411328), clock 33, endpoint 46484291 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨27827695378, 77309411328⟩, 33, [], 33⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27827695378 77309411328 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 47278 (mod 131072): B = 27886087954 (mod 77309411328), clock 33, endpoint 419236481 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨27886087954, 77309411328⟩, 33, [], 33⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27886087954 77309411328 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 47405 (mod 131072): B = 27960995602 (mod 77309411328), clock 33, endpoint 46706960 + 129140163 z. -/
def route303 : Chain :=
  ⟨⟨27960995602, 77309411328⟩, 33, [], 33⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27960995602 77309411328 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 47412 (mod 131072): B = 27965124370 (mod 77309411328), clock 33, endpoint 420424706 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨27965124370, 77309411328⟩, 33, [], 33⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27965124370 77309411328 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 47421 (mod 131072): B = 27970432786 (mod 77309411328), clock 33, endpoint 1261513541 + 3486784401 z. -/
def route305 : Chain :=
  ⟨⟨27970432786, 77309411328⟩, 33, [], 33⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27970432786 77309411328 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 47546 (mod 131072): B = 28044160786 (mod 77309411328), clock 33, endpoint 421612931 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨28044160786, 77309411328⟩, 33, [], 33⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28044160786 77309411328 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 48162 (mod 131072): B = 28407492370 (mod 77309411328), clock 33, endpoint 427075220 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨28407492370, 77309411328⟩, 33, [], 33⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28407492370 77309411328 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 48527 (mod 131072): B = 28622778130 (mod 77309411328), clock 33, endpoint 143437268 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨28622778130, 77309411328⟩, 33, [], 33⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28622778130 77309411328 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 48592 (mod 131072): B = 28661116690 (mod 77309411328), clock 33, endpoint 47876465 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨28661116690, 77309411328⟩, 33, [], 33⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28661116690 77309411328 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 48652 (mod 131072): B = 28696506130 (mod 77309411328), clock 33, endpoint 431420222 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨28696506130, 77309411328⟩, 33, [], 33⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28696506130 77309411328 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 48837 (mod 131072): B = 28805623570 (mod 77309411328), clock 33, endpoint 48117854 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨28805623570, 77309411328⟩, 33, [], 33⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28805623570 77309411328 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 49117 (mod 131072): B = 28970774290 (mod 77309411328), clock 33, endpoint 1306630622 + 3486784401 z. -/
def route312 : Chain :=
  ⟨⟨28970774290, 77309411328⟩, 33, [], 33⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28970774290 77309411328 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 49262 (mod 131072): B = 29056298770 (mod 77309411328), clock 33, endpoint 145609769 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨29056298770, 77309411328⟩, 33, [], 33⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29056298770 77309411328 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 49400 (mod 131072): B = 29137694482 (mod 77309411328), clock 33, endpoint 1314159005 + 3486784401 z. -/
def route314 : Chain :=
  ⟨⟨29137694482, 77309411328⟩, 33, [], 33⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29137694482 77309411328 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 49410 (mod 131072): B = 29143592722 (mod 77309411328), clock 33, endpoint 438141674 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨29143592722, 77309411328⟩, 33, [], 33⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29143592722 77309411328 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 49740 (mod 131072): B = 29338234642 (mod 77309411328), clock 33, endpoint 147022634 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨29338234642, 77309411328⟩, 33, [], 33⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29338234642 77309411328 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 49893 (mod 131072): B = 29428477714 (mod 77309411328), clock 33, endpoint 49158290 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨29428477714, 77309411328⟩, 33, [], 33⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29428477714 77309411328 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 49900 (mod 131072): B = 29432606482 (mod 77309411328), clock 33, endpoint 442486676 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨29432606482, 77309411328⟩, 33, [], 33⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29432606482 77309411328 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 50119 (mod 131072): B = 29561777938 (mod 77309411328), clock 33, endpoint 49380959 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨29561777938, 77309411328⟩, 33, [], 33⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29561777938 77309411328 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 50268 (mod 131072): B = 29649661714 (mod 77309411328), clock 33, endpoint 148583288 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨29649661714, 77309411328⟩, 33, [], 33⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29649661714 77309411328 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 50512 (mod 131072): B = 29793578770 (mod 77309411328), clock 33, endpoint 447913496 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨29793578770, 77309411328⟩, 33, [], 33⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29793578770 77309411328 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 50586 (mod 131072): B = 29837225746 (mod 77309411328), clock 33, endpoint 1345709036 + 3486784401 z. -/
def route322 : Chain :=
  ⟨⟨29837225746, 77309411328⟩, 33, [], 33⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29837225746 77309411328 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 50589 (mod 131072): B = 29838995218 (mod 77309411328), clock 33, endpoint 149532095 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨29838995218, 77309411328⟩, 33, [], 33⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29838995218 77309411328 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 50789 (mod 131072): B = 29956960018 (mod 77309411328), clock 33, endpoint 150123251 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨29956960018, 77309411328⟩, 33, [], 33⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29956960018 77309411328 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 50895 (mod 131072): B = 30019481362 (mod 77309411328), clock 33, endpoint 451309691 + 1162261467 z. -/
def route325 : Chain :=
  ⟨⟨30019481362, 77309411328⟩, 33, [], 33⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30019481362 77309411328 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 50996 (mod 131072): B = 30079053586 (mod 77309411328), clock 33, endpoint 150735098 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨30079053586, 77309411328⟩, 33, [], 33⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30079053586 77309411328 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 51060 (mod 131072): B = 30116802322 (mod 77309411328), clock 33, endpoint 4074955229 + 10460353203 z. -/
def route327 : Chain :=
  ⟨⟨30116802322, 77309411328⟩, 33, [], 33⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30116802322 77309411328 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 51279 (mod 131072): B = 30245973778 (mod 77309411328), clock 33, endpoint 151571585 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨30245973778, 77309411328⟩, 33, [], 33⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30245973778 77309411328 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 51324 (mod 131072): B = 30272515858 (mod 77309411328), clock 33, endpoint 151704596 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨30272515858, 77309411328⟩, 33, [], 33⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30272515858 77309411328 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 51325 (mod 131072): B = 30273105682 (mod 77309411328), clock 33, endpoint 50569184 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨30273105682, 77309411328⟩, 33, [], 33⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30273105682 77309411328 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 51493 (mod 131072): B = 30372196114 (mod 77309411328), clock 33, endpoint 152204123 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨30372196114, 77309411328⟩, 33, [], 33⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30372196114 77309411328 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 51831 (mod 131072): B = 30571556626 (mod 77309411328), clock 33, endpoint 12409457357 + 31381059609 z. -/
def route332 : Chain :=
  ⟨⟨30571556626, 77309411328⟩, 33, [], 33⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30571556626 77309411328 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 52014 (mod 131072): B = 30679494418 (mod 77309411328), clock 33, endpoint 153744086 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨30679494418, 77309411328⟩, 33, [], 33⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30679494418 77309411328 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 52021 (mod 131072): B = 30683623186 (mod 77309411328), clock 33, endpoint 153764777 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨30683623186, 77309411328⟩, 33, [], 33⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30683623186 77309411328 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 52076 (mod 131072): B = 30716063506 (mod 77309411328), clock 33, endpoint 1385346098 + 3486784401 z. -/
def route335 : Chain :=
  ⟨⟨30716063506, 77309411328⟩, 33, [], 33⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30716063506 77309411328 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 52247 (mod 131072): B = 30816923410 (mod 77309411328), clock 33, endpoint 154432784 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨30816923410, 77309411328⟩, 33, [], 33⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30816923410 77309411328 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 52522 (mod 131072): B = 30979125010 (mod 77309411328), clock 33, endpoint 465736871 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨30979125010, 77309411328⟩, 33, [], 33⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30979125010 77309411328 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 52523 (mod 131072): B = 30979714834 (mod 77309411328), clock 33, endpoint 155248580 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨30979714834, 77309411328⟩, 33, [], 33⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30979714834 77309411328 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 52566 (mod 131072): B = 31005077266 (mod 77309411328), clock 33, endpoint 1398381104 + 3486784401 z. -/
def route339 : Chain :=
  ⟨⟨31005077266, 77309411328⟩, 33, [], 33⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31005077266 77309411328 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 53304 (mod 131072): B = 31440367378 (mod 77309411328), clock 33, endpoint 52519016 + 129140163 z. -/
def route340 : Chain :=
  ⟨⟨31440367378, 77309411328⟩, 33, [], 33⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31440367378 77309411328 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 53471 (mod 131072): B = 31538867986 (mod 77309411328), clock 33, endpoint 4267367894 + 10460353203 z. -/
def route341 : Chain :=
  ⟨⟨31538867986, 77309411328⟩, 33, [], 33⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31538867986 77309411328 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 54036 (mod 131072): B = 31872118546 (mod 77309411328), clock 33, endpoint 12937375100 + 31381059609 z. -/
def route342 : Chain :=
  ⟨⟨31872118546, 77309411328⟩, 33, [], 33⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31872118546 77309411328 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 54077 (mod 131072): B = 31896301330 (mod 77309411328), clock 33, endpoint 53280623 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨31896301330, 77309411328⟩, 33, [], 33⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31896301330 77309411328 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 54212 (mod 131072): B = 31975927570 (mod 77309411328), clock 33, endpoint 1442168084 + 3486784401 z. -/
def route344 : Chain :=
  ⟨⟨31975927570, 77309411328⟩, 33, [], 33⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31975927570 77309411328 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 54244 (mod 131072): B = 31994801938 (mod 77309411328), clock 33, endpoint 481006451 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨31994801938, 77309411328⟩, 33, [], 33⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31994801938 77309411328 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 54303 (mod 131072): B = 32029601554 (mod 77309411328), clock 33, endpoint 53503292 + 129140163 z. -/
def route346 : Chain :=
  ⟨⟨32029601554, 77309411328⟩, 33, [], 33⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32029601554 77309411328 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 54546 (mod 131072): B = 32172928786 (mod 77309411328), clock 33, endpoint 483684392 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨32172928786, 77309411328⟩, 33, [], 33⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32172928786 77309411328 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 54716 (mod 131072): B = 32273198866 (mod 77309411328), clock 33, endpoint 161730614 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨32273198866, 77309411328⟩, 33, [], 33⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32273198866 77309411328 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 54964 (mod 131072): B = 32419475218 (mod 77309411328), clock 33, endpoint 487390943 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨32419475218, 77309411328⟩, 33, [], 33⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32419475218 77309411328 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 55010 (mod 131072): B = 32446607122 (mod 77309411328), clock 33, endpoint 487798841 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨32446607122, 77309411328⟩, 33, [], 33⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32446607122 77309411328 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 56056 (mod 131072): B = 33063563026 (mod 77309411328), clock 33, endpoint 55230455 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨33063563026, 77309411328⟩, 33, [], 33⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33063563026 77309411328 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 56116 (mod 131072): B = 33098952466 (mod 77309411328), clock 33, endpoint 497606132 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨33098952466, 77309411328⟩, 33, [], 33⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33098952466 77309411328 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 56148 (mod 131072): B = 33117826834 (mod 77309411328), clock 33, endpoint 165963296 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨33117826834, 77309411328⟩, 33, [], 33⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33117826834 77309411328 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 56298 (mod 131072): B = 33206300434 (mod 77309411328), clock 33, endpoint 1497659969 + 3486784401 z. -/
def route354 : Chain :=
  ⟨⟨33206300434, 77309411328⟩, 33, [], 33⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33206300434 77309411328 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 57295 (mod 131072): B = 33794354962 (mod 77309411328), clock 33, endpoint 508060739 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨33794354962, 77309411328⟩, 33, [], 33⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33794354962 77309411328 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 57316 (mod 131072): B = 33806741266 (mod 77309411328), clock 33, endpoint 1524740861 + 3486784401 z. -/
def route356 : Chain :=
  ⟨⟨33806741266, 77309411328⟩, 33, [], 33⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33806741266 77309411328 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 57452 (mod 131072): B = 33886957330 (mod 77309411328), clock 33, endpoint 509452913 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨33886957330, 77309411328⟩, 33, [], 33⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33886957330 77309411328 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 57547 (mod 131072): B = 33942990610 (mod 77309411328), clock 33, endpoint 56699480 + 129140163 z. -/
def route358 : Chain :=
  ⟨⟨33942990610, 77309411328⟩, 33, [], 33⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33942990610 77309411328 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 57568 (mod 131072): B = 33955376914 (mod 77309411328), clock 33, endpoint 170160509 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨33955376914, 77309411328⟩, 33, [], 33⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33955376914 77309411328 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 57942 (mod 131072): B = 34175971090 (mod 77309411328), clock 33, endpoint 513797915 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨34175971090, 77309411328⟩, 33, [], 33⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34175971090 77309411328 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 57970 (mod 131072): B = 34192486162 (mod 77309411328), clock 33, endpoint 171348734 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨34192486162, 77309411328⟩, 33, [], 33⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34192486162 77309411328 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 57976 (mod 131072): B = 34196025106 (mod 77309411328), clock 33, endpoint 514099406 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨34196025106, 77309411328⟩, 33, [], 33⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34196025106 77309411328 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 58030 (mod 131072): B = 34227875602 (mod 77309411328), clock 33, endpoint 514578242 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨34227875602, 77309411328⟩, 33, [], 33⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34227875602 77309411328 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 58053 (mod 131072): B = 34241441554 (mod 77309411328), clock 33, endpoint 171594065 + 387420489 z. -/
def route364 : Chain :=
  ⟨⟨34241441554, 77309411328⟩, 33, [], 33⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34241441554 77309411328 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 58375 (mod 131072): B = 34431364882 (mod 77309411328), clock 33, endpoint 57515276 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨34431364882, 77309411328⟩, 33, [], 33⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34431364882 77309411328 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 58448 (mod 131072): B = 34474422034 (mod 77309411328), clock 33, endpoint 172761599 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨34474422034, 77309411328⟩, 33, [], 33⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34474422034 77309411328 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 58786 (mod 131072): B = 34673782546 (mod 77309411328), clock 33, endpoint 1563845879 + 3486784401 z. -/
def route367 : Chain :=
  ⟨⟨34673782546, 77309411328⟩, 33, [], 33⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34673782546 77309411328 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 59214 (mod 131072): B = 34926227218 (mod 77309411328), clock 33, endpoint 175025729 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨34926227218, 77309411328⟩, 33, [], 33⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34926227218 77309411328 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 59540 (mod 131072): B = 35118509842 (mod 77309411328), clock 33, endpoint 1583903828 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨35118509842, 77309411328⟩, 33, [], 33⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35118509842 77309411328 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 59581 (mod 131072): B = 35142692626 (mod 77309411328), clock 33, endpoint 58703501 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨35142692626, 77309411328⟩, 33, [], 33⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35142692626 77309411328 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 59711 (mod 131072): B = 35219369746 (mod 77309411328), clock 33, endpoint 176494754 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨35219369746, 77309411328⟩, 33, [], 33⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35219369746 77309411328 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 59764 (mod 131072): B = 35250630418 (mod 77309411328), clock 33, endpoint 529954229 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨35250630418, 77309411328⟩, 33, [], 33⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35250630418 77309411328 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 59798 (mod 131072): B = 35270684434 (mod 77309411328), clock 33, endpoint 1590767156 + 3486784401 z. -/
def route373 : Chain :=
  ⟨⟨35270684434, 77309411328⟩, 33, [], 33⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35270684434 77309411328 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 59898 (mod 131072): B = 35329666834 (mod 77309411328), clock 33, endpoint 531142454 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨35329666834, 77309411328⟩, 33, [], 33⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35329666834 77309411328 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 60014 (mod 131072): B = 35398086418 (mod 77309411328), clock 33, endpoint 59130119 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨35398086418, 77309411328⟩, 33, [], 33⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35398086418 77309411328 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 60125 (mod 131072): B = 35463556882 (mod 77309411328), clock 33, endpoint 177718448 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨35463556882, 77309411328⟩, 33, [], 33⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35463556882 77309411328 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 60220 (mod 131072): B = 35519590162 (mod 77309411328), clock 33, endpoint 177999248 + 387420489 z. -/
def route377 : Chain :=
  ⟨⟨35519590162, 77309411328⟩, 33, [], 33⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35519590162 77309411328 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 60232 (mod 131072): B = 35526668050 (mod 77309411328), clock 33, endpoint 178034717 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨35526668050, 77309411328⟩, 33, [], 33⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35526668050 77309411328 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 60541 (mod 131072): B = 35708923666 (mod 77309411328), clock 33, endpoint 178948055 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨35708923666, 77309411328⟩, 33, [], 33⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35708923666 77309411328 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 60722 (mod 131072): B = 35815681810 (mod 77309411328), clock 33, endpoint 179483051 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨35815681810, 77309411328⟩, 33, [], 33⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35815681810 77309411328 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 60762 (mod 131072): B = 35839274770 (mod 77309411328), clock 33, endpoint 4849234607 + 10460353203 z. -/
def route381 : Chain :=
  ⟨⟨35839274770, 77309411328⟩, 33, [], 33⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35839274770 77309411328 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 60768 (mod 131072): B = 35842813714 (mod 77309411328), clock 33, endpoint 59873006 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨35842813714, 77309411328⟩, 33, [], 33⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35842813714 77309411328 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 61032 (mod 131072): B = 35998527250 (mod 77309411328), clock 33, endpoint 60133115 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨35998527250, 77309411328⟩, 33, [], 33⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35998527250 77309411328 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 61333 (mod 131072): B = 36176064274 (mod 77309411328), clock 33, endpoint 181289036 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨36176064274, 77309411328⟩, 33, [], 33⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36176064274 77309411328 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 61464 (mod 131072): B = 36253331218 (mod 77309411328), clock 33, endpoint 181676243 + 387420489 z. -/
def route385 : Chain :=
  ⟨⟨36253331218, 77309411328⟩, 33, [], 33⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36253331218 77309411328 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 61582 (mod 131072): B = 36322930450 (mod 77309411328), clock 33, endpoint 546075074 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨36322930450, 77309411328⟩, 33, [], 33⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36322930450 77309411328 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 61674 (mod 131072): B = 36377194258 (mod 77309411328), clock 33, endpoint 546890870 + 1162261467 z. -/
def route387 : Chain :=
  ⟨⟨36377194258, 77309411328⟩, 33, [], 33⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36377194258 77309411328 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 61676 (mod 131072): B = 36378373906 (mod 77309411328), clock 33, endpoint 1640725814 + 3486784401 z. -/
def route388 : Chain :=
  ⟨⟨36378373906, 77309411328⟩, 33, [], 33⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36378373906 77309411328 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 61708 (mod 131072): B = 36397248274 (mod 77309411328), clock 33, endpoint 547192361 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨36397248274, 77309411328⟩, 33, [], 33⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36397248274 77309411328 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 61942 (mod 131072): B = 36535267090 (mod 77309411328), clock 33, endpoint 549267320 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨36535267090, 77309411328⟩, 33, [], 33⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36535267090 77309411328 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 61973 (mod 131072): B = 36553551634 (mod 77309411328), clock 33, endpoint 183180737 + 387420489 z. -/
def route391 : Chain :=
  ⟨⟨36553551634, 77309411328⟩, 33, [], 33⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36553551634 77309411328 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 62012 (mod 131072): B = 36576554770 (mod 77309411328), clock 33, endpoint 61098671 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨36576554770, 77309411328⟩, 33, [], 33⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36576554770 77309411328 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 62333 (mod 131072): B = 36765888274 (mod 77309411328), clock 33, endpoint 61414940 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨36765888274, 77309411328⟩, 33, [], 33⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36765888274 77309411328 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 62520 (mod 131072): B = 36876185362 (mod 77309411328), clock 33, endpoint 184797551 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨36876185362, 77309411328⟩, 33, [], 33⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36876185362 77309411328 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 62559 (mod 131072): B = 36899188498 (mod 77309411328), clock 33, endpoint 61637609 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨36899188498, 77309411328⟩, 33, [], 33⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36899188498 77309411328 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 62581 (mod 131072): B = 36912164626 (mod 77309411328), clock 33, endpoint 554933558 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨36912164626, 77309411328⟩, 33, [], 33⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36912164626 77309411328 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 62923 (mod 131072): B = 37113884434 (mod 77309411328), clock 33, endpoint 20665415 + 43046721 z. -/
def route397 : Chain :=
  ⟨⟨37113884434, 77309411328⟩, 33, [], 33⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37113884434 77309411328 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 63068 (mod 131072): B = 37199408914 (mod 77309411328), clock 33, endpoint 62139107 + 129140163 z. -/
def route398 : Chain :=
  ⟨⟨37199408914, 77309411328⟩, 33, [], 33⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37199408914 77309411328 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 63090 (mod 131072): B = 37212385042 (mod 77309411328), clock 33, endpoint 559447040 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨37212385042, 77309411328⟩, 33, [], 33⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37212385042 77309411328 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 63316 (mod 131072): B = 37345685266 (mod 77309411328), clock 33, endpoint 561451061 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨37345685266, 77309411328⟩, 33, [], 33⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37345685266 77309411328 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 63765 (mod 131072): B = 37610516242 (mod 77309411328), clock 33, endpoint 62825834 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨37610516242, 77309411328⟩, 33, [], 33⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37610516242 77309411328 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 63952 (mod 131072): B = 37720813330 (mod 77309411328), clock 33, endpoint 189030233 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨37720813330, 77309411328⟩, 33, [], 33⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37720813330 77309411328 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 63964 (mod 131072): B = 37727891218 (mod 77309411328), clock 33, endpoint 189065702 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨37727891218, 77309411328⟩, 33, [], 33⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37727891218 77309411328 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 64162 (mod 131072): B = 37844676370 (mod 77309411328), clock 33, endpoint 568952840 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨37844676370, 77309411328⟩, 33, [], 33⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37844676370 77309411328 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 64190 (mod 131072): B = 37861191442 (mod 77309411328), clock 33, endpoint 189733709 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨37861191442, 77309411328⟩, 33, [], 33⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37861191442 77309411328 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 64338 (mod 131072): B = 37948485394 (mod 77309411328), clock 33, endpoint 570513494 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨37948485394, 77309411328⟩, 33, [], 33⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37948485394 77309411328 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 64668 (mod 131072): B = 38143127314 (mod 77309411328), clock 33, endpoint 191146574 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨38143127314, 77309411328⟩, 33, [], 33⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38143127314 77309411328 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 64780 (mod 131072): B = 38209187602 (mod 77309411328), clock 33, endpoint 1723298591 + 3486784401 z. -/
def route408 : Chain :=
  ⟨⟨38209187602, 77309411328⟩, 33, [], 33⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38209187602 77309411328 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 65047 (mod 131072): B = 38366670610 (mod 77309411328), clock 33, endpoint 64088939 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨38366670610, 77309411328⟩, 33, [], 33⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38366670610 77309411328 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 65195 (mod 131072): B = 38453964562 (mod 77309411328), clock 33, endpoint 578112815 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨38453964562, 77309411328⟩, 33, [], 33⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38453964562 77309411328 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 65245 (mod 131072): B = 38483455762 (mod 77309411328), clock 33, endpoint 578556182 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨38483455762, 77309411328⟩, 33, [], 33⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38483455762 77309411328 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 65291 (mod 131072): B = 38510587666 (mod 77309411328), clock 33, endpoint 192988028 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨38510587666, 77309411328⟩, 33, [], 33⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38510587666 77309411328 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 65453 (mod 131072): B = 38606139154 (mod 77309411328), clock 33, endpoint 193466864 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨38606139154, 77309411328⟩, 33, [], 33⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38606139154 77309411328 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 65518 (mod 131072): B = 38644477714 (mod 77309411328), clock 33, endpoint 64552997 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨38644477714, 77309411328⟩, 33, [], 33⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38644477714 77309411328 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 65744 (mod 131072): B = 38777777938 (mod 77309411328), clock 33, endpoint 64775666 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨38777777938, 77309411328⟩, 33, [], 33⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38777777938 77309411328 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 65836 (mod 131072): B = 38832041746 (mod 77309411328), clock 33, endpoint 194598929 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨38832041746, 77309411328⟩, 33, [], 33⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38832041746 77309411328 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 65912 (mod 131072): B = 38876868370 (mod 77309411328), clock 33, endpoint 194823569 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨38876868370, 77309411328⟩, 33, [], 33⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38876868370 77309411328 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 65931 (mod 131072): B = 38888075026 (mod 77309411328), clock 33, endpoint 194879729 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨38888075026, 77309411328⟩, 33, [], 33⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38888075026 77309411328 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 66477 (mod 131072): B = 39210118930 (mod 77309411328), clock 33, endpoint 589480760 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨39210118930, 77309411328⟩, 33, [], 33⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39210118930 77309411328 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 66800 (mod 131072): B = 39400632082 (mod 77309411328), clock 33, endpoint 65816102 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨39400632082, 77309411328⟩, 33, [], 33⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39400632082 77309411328 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 67060 (mod 131072): B = 39553986322 (mod 77309411328), clock 33, endpoint 1783951271 + 3486784401 z. -/
def route421 : Chain :=
  ⟨⟨39553986322, 77309411328⟩, 33, [], 33⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39553986322 77309411328 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 67723 (mod 131072): B = 39945039634 (mod 77309411328), clock 33, endpoint 66725498 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨39945039634, 77309411328⟩, 33, [], 33⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39945039634 77309411328 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 68324 (mod 131072): B = 40299523858 (mod 77309411328), clock 33, endpoint 201952919 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨40299523858, 77309411328⟩, 33, [], 33⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40299523858 77309411328 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 68743 (mod 131072): B = 40546660114 (mod 77309411328), clock 33, endpoint 67730465 + 129140163 z. -/
def route424 : Chain :=
  ⟨⟨40546660114, 77309411328⟩, 33, [], 33⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40546660114 77309411328 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 68908 (mod 131072): B = 40643981074 (mod 77309411328), clock 33, endpoint 611037290 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨40643981074, 77309411328⟩, 33, [], 33⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40643981074 77309411328 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 68912 (mod 131072): B = 40646340370 (mod 77309411328), clock 33, endpoint 67896974 + 129140163 z. -/
def route426 : Chain :=
  ⟨⟨40646340370, 77309411328⟩, 33, [], 33⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40646340370 77309411328 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 69023 (mod 131072): B = 40711810834 (mod 77309411328), clock 33, endpoint 204019013 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨40711810834, 77309411328⟩, 33, [], 33⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40711810834 77309411328 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 69078 (mod 131072): B = 40744251154 (mod 77309411328), clock 33, endpoint 204181580 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨40744251154, 77309411328⟩, 33, [], 33⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40744251154 77309411328 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 69166 (mod 131072): B = 40796155666 (mod 77309411328), clock 33, endpoint 204441689 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨40796155666, 77309411328⟩, 33, [], 33⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40796155666 77309411328 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 69195 (mod 131072): B = 40813260562 (mod 77309411328), clock 33, endpoint 68175803 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨40813260562, 77309411328⟩, 33, [], 33⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40813260562 77309411328 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 69421 (mod 131072): B = 40946560786 (mod 77309411328), clock 33, endpoint 68398472 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨40946560786, 77309411328⟩, 33, [], 33⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40946560786 77309411328 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 69437 (mod 131072): B = 40955997970 (mod 77309411328), clock 33, endpoint 205242707 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨40955997970, 77309411328⟩, 33, [], 33⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40955997970 77309411328 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 69716 (mod 131072): B = 41120558866 (mod 77309411328), clock 33, endpoint 618202109 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨41120558866, 77309411328⟩, 33, [], 33⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41120558866 77309411328 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 69983 (mod 131072): B = 41278041874 (mod 77309411328), clock 33, endpoint 620569694 + 1162261467 z. -/
def route434 : Chain :=
  ⟨⟨41278041874, 77309411328⟩, 33, [], 33⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41278041874 77309411328 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 69984 (mod 131072): B = 41278631698 (mod 77309411328), clock 33, endpoint 206859521 + 387420489 z. -/
def route435 : Chain :=
  ⟨⟨41278631698, 77309411328⟩, 33, [], 33⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41278631698 77309411328 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 70184 (mod 131072): B = 41396596498 (mod 77309411328), clock 33, endpoint 207450677 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨41396596498, 77309411328⟩, 33, [], 33⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41396596498 77309411328 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 70416 (mod 131072): B = 41533435666 (mod 77309411328), clock 33, endpoint 624409256 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨41533435666, 77309411328⟩, 33, [], 33⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41533435666 77309411328 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 70549 (mod 131072): B = 41611882258 (mod 77309411328), clock 33, endpoint 625588616 + 1162261467 z. -/
def route438 : Chain :=
  ⟨⟨41611882258, 77309411328⟩, 33, [], 33⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41611882258 77309411328 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 70604 (mod 131072): B = 41644322578 (mod 77309411328), clock 33, endpoint 5634686855 + 10460353203 z. -/
def route439 : Chain :=
  ⟨⟨41644322578, 77309411328⟩, 33, [], 33⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41644322578 77309411328 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 70655 (mod 131072): B = 41674403602 (mod 77309411328), clock 33, endpoint 208842851 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨41674403602, 77309411328⟩, 33, [], 33⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41674403602 77309411328 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 70674 (mod 131072): B = 41685610258 (mod 77309411328), clock 33, endpoint 208899011 + 387420489 z. -/
def route441 : Chain :=
  ⟨⟨41685610258, 77309411328⟩, 33, [], 33⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41685610258 77309411328 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 70799 (mod 131072): B = 41759338258 (mod 77309411328), clock 33, endpoint 627805451 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨41759338258, 77309411328⟩, 33, [], 33⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41759338258 77309411328 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 70868 (mod 131072): B = 41800036114 (mod 77309411328), clock 33, endpoint 628417298 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨41800036114, 77309411328⟩, 33, [], 33⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41800036114 77309411328 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 70984 (mod 131072): B = 41868455698 (mod 77309411328), clock 33, endpoint 69938435 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨41868455698, 77309411328⟩, 33, [], 33⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41868455698 77309411328 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 71151 (mod 131072): B = 41966956306 (mod 77309411328), clock 33, endpoint 630926759 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨41966956306, 77309411328⟩, 33, [], 33⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41966956306 77309411328 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 71228 (mod 131072): B = 42012372754 (mod 77309411328), clock 33, endpoint 210536516 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨42012372754, 77309411328⟩, 33, [], 33⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42012372754 77309411328 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 71229 (mod 131072): B = 42012962578 (mod 77309411328), clock 33, endpoint 70179824 + 129140163 z. -/
def route447 : Chain :=
  ⟨⟨42012962578, 77309411328⟩, 33, [], 33⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42012962578 77309411328 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 71396 (mod 131072): B = 42111463186 (mod 77309411328), clock 33, endpoint 633099260 + 1162261467 z. -/
def route448 : Chain :=
  ⟨⟨42111463186, 77309411328⟩, 33, [], 33⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42111463186 77309411328 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 71416 (mod 131072): B = 42123259666 (mod 77309411328), clock 33, endpoint 211092203 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨42123259666, 77309411328⟩, 33, [], 33⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42123259666 77309411328 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 71453 (mod 131072): B = 42145083154 (mod 77309411328), clock 33, endpoint 633604700 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨42145083154, 77309411328⟩, 33, [], 33⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42145083154 77309411328 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 71776 (mod 131072): B = 42335596306 (mod 77309411328), clock 33, endpoint 70718762 + 129140163 z. -/
def route451 : Chain :=
  ⟨⟨42335596306, 77309411328⟩, 33, [], 33⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42335596306 77309411328 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 71792 (mod 131072): B = 42345033490 (mod 77309411328), clock 33, endpoint 1909832195 + 3486784401 z. -/
def route452 : Chain :=
  ⟨⟨42345033490, 77309411328⟩, 33, [], 33⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42345033490 77309411328 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 71918 (mod 131072): B = 42419351314 (mod 77309411328), clock 33, endpoint 212576006 + 387420489 z. -/
def route453 : Chain :=
  ⟨⟨42419351314, 77309411328⟩, 33, [], 33⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42419351314 77309411328 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 72314 (mod 131072): B = 42652921618 (mod 77309411328), clock 33, endpoint 5771155385 + 10460353203 z. -/
def route454 : Chain :=
  ⟨⟨42652921618, 77309411328⟩, 33, [], 33⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42652921618 77309411328 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 72357 (mod 131072): B = 42678284050 (mod 77309411328), clock 33, endpoint 5774587058 + 10460353203 z. -/
def route455 : Chain :=
  ⟨⟨42678284050, 77309411328⟩, 33, [], 33⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42678284050 77309411328 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 72463 (mod 131072): B = 42740805394 (mod 77309411328), clock 33, endpoint 642560723 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨42740805394, 77309411328⟩, 33, [], 33⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42740805394 77309411328 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 73208 (mod 131072): B = 43180224274 (mod 77309411328), clock 33, endpoint 72129656 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨43180224274, 77309411328⟩, 33, [], 33⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43180224274 77309411328 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 73379 (mod 131072): B = 43281084178 (mod 77309411328), clock 33, endpoint 72298136 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨43281084178, 77309411328⟩, 33, [], 33⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43281084178 77309411328 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 73488 (mod 131072): B = 43345374994 (mod 77309411328), clock 33, endpoint 1954949276 + 3486784401 z. -/
def route459 : Chain :=
  ⟨⟨43345374994, 77309411328⟩, 33, [], 33⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43345374994 77309411328 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 73771 (mod 131072): B = 43512295186 (mod 77309411328), clock 33, endpoint 1962477659 + 3486784401 z. -/
def route460 : Chain :=
  ⟨⟨43512295186, 77309411328⟩, 33, [], 33⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43512295186 77309411328 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 73847 (mod 131072): B = 43557121810 (mod 77309411328), clock 33, endpoint 218277713 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨43557121810, 77309411328⟩, 33, [], 33⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43557121810 77309411328 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 74111 (mod 131072): B = 43712835346 (mod 77309411328), clock 33, endpoint 219058040 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨43712835346, 77309411328⟩, 33, [], 33⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43712835346 77309411328 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 74119 (mod 131072): B = 43717553938 (mod 77309411328), clock 33, endpoint 24342410 + 43046721 z. -/
def route463 : Chain :=
  ⟨⟨43717553938, 77309411328⟩, 33, [], 33⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43717553938 77309411328 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 74264 (mod 131072): B = 43803078418 (mod 77309411328), clock 33, endpoint 73170092 + 129140163 z. -/
def route464 : Chain :=
  ⟨⟨43803078418, 77309411328⟩, 33, [], 33⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43803078418 77309411328 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 74475 (mod 131072): B = 43927531282 (mod 77309411328), clock 33, endpoint 220133945 + 387420489 z. -/
def route465 : Chain :=
  ⟨⟨43927531282, 77309411328⟩, 33, [], 33⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43927531282 77309411328 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 74507 (mod 131072): B = 43946405650 (mod 77309411328), clock 33, endpoint 660685592 + 1162261467 z. -/
def route466 : Chain :=
  ⟨⟨43946405650, 77309411328⟩, 33, [], 33⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43946405650 77309411328 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 74692 (mod 131072): B = 44055523090 (mod 77309411328), clock 33, endpoint 662326049 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨44055523090, 77309411328⟩, 33, [], 33⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44055523090 77309411328 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 74948 (mod 131072): B = 44206518034 (mod 77309411328), clock 33, endpoint 1993788272 + 3486784401 z. -/
def route468 : Chain :=
  ⟨⟨44206518034, 77309411328⟩, 33, [], 33⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44206518034 77309411328 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 74960 (mod 131072): B = 44213595922 (mod 77309411328), clock 33, endpoint 221567501 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨44213595922, 77309411328⟩, 33, [], 33⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44213595922 77309411328 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 75160 (mod 131072): B = 44331560722 (mod 77309411328), clock 33, endpoint 222158657 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨44331560722, 77309411328⟩, 33, [], 33⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44331560722 77309411328 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 75290 (mod 131072): B = 44408237842 (mod 77309411328), clock 33, endpoint 2002886174 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨44408237842, 77309411328⟩, 33, [], 33⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44408237842 77309411328 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 75317 (mod 131072): B = 44424163090 (mod 77309411328), clock 33, endpoint 222622715 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨44424163090, 77309411328⟩, 33, [], 33⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44424163090 77309411328 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 75374 (mod 131072): B = 44457783058 (mod 77309411328), clock 33, endpoint 222791195 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨44457783058, 77309411328⟩, 33, [], 33⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44457783058 77309411328 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 75696 (mod 131072): B = 44647706386 (mod 77309411328), clock 33, endpoint 74580986 + 129140163 z. -/
def route474 : Chain :=
  ⟨⟨44647706386, 77309411328⟩, 33, [], 33⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44647706386 77309411328 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 75775 (mod 131072): B = 44694302482 (mod 77309411328), clock 33, endpoint 671929391 + 1162261467 z. -/
def route475 : Chain :=
  ⟨⟨44694302482, 77309411328⟩, 33, [], 33⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44694302482 77309411328 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 75788 (mod 131072): B = 44701970194 (mod 77309411328), clock 33, endpoint 224014889 + 387420489 z. -/
def route476 : Chain :=
  ⟨⟨44701970194, 77309411328⟩, 33, [], 33⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44701970194 77309411328 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 75863 (mod 131072): B = 44746206994 (mod 77309411328), clock 33, endpoint 6054387464 + 10460353203 z. -/
def route477 : Chain :=
  ⟨⟨44746206994, 77309411328⟩, 33, [], 33⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44746206994 77309411328 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 75864 (mod 131072): B = 44746796818 (mod 77309411328), clock 33, endpoint 224239529 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨44746796818, 77309411328⟩, 33, [], 33⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44746796818 77309411328 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 76052 (mod 131072): B = 44857683730 (mod 77309411328), clock 33, endpoint 224795216 + 387420489 z. -/
def route479 : Chain :=
  ⟨⟨44857683730, 77309411328⟩, 33, [], 33⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44857683730 77309411328 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 76246 (mod 131072): B = 44972109586 (mod 77309411328), clock 33, endpoint 676105913 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨44972109586, 77309411328⟩, 33, [], 33⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44972109586 77309411328 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 76392 (mod 131072): B = 45058223890 (mod 77309411328), clock 33, endpoint 225800183 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨45058223890, 77309411328⟩, 33, [], 33⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45058223890 77309411328 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 76487 (mod 131072): B = 45114257170 (mod 77309411328), clock 33, endpoint 226080983 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨45114257170, 77309411328⟩, 33, [], 33⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45114257170 77309411328 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 76695 (mod 131072): B = 45236940562 (mod 77309411328), clock 33, endpoint 75565262 + 129140163 z. -/
def route483 : Chain :=
  ⟨⟨45236940562, 77309411328⟩, 33, [], 33⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45236940562 77309411328 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 76762 (mod 131072): B = 45276458770 (mod 77309411328), clock 33, endpoint 2042044397 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨45276458770, 77309411328⟩, 33, [], 33⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45276458770 77309411328 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 77127 (mod 131072): B = 45491744530 (mod 77309411328), clock 33, endpoint 227972684 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨45491744530, 77309411328⟩, 33, [], 33⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45491744530 77309411328 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 77166 (mod 131072): B = 45514747666 (mod 77309411328), clock 33, endpoint 76029320 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨45514747666, 77309411328⟩, 33, [], 33⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45514747666 77309411328 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 77503 (mod 131072): B = 45713518354 (mod 77309411328), clock 33, endpoint 2061756524 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨45713518354, 77309411328⟩, 33, [], 33⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45713518354 77309411328 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 77675 (mod 131072): B = 45814968082 (mod 77309411328), clock 33, endpoint 76530818 + 129140163 z. -/
def route488 : Chain :=
  ⟨⟨45814968082, 77309411328⟩, 33, [], 33⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45814968082 77309411328 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 77718 (mod 131072): B = 45840330514 (mod 77309411328), clock 33, endpoint 2067475961 + 3486784401 z. -/
def route489 : Chain :=
  ⟨⟨45840330514, 77309411328⟩, 33, [], 33⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45840330514 77309411328 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 77874 (mod 131072): B = 45932343058 (mod 77309411328), clock 33, endpoint 230180654 + 387420489 z. -/
def route490 : Chain :=
  ⟨⟨45932343058, 77309411328⟩, 33, [], 33⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45932343058 77309411328 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 77940 (mod 131072): B = 45971271442 (mod 77309411328), clock 33, endpoint 2073381617 + 3486784401 z. -/
def route491 : Chain :=
  ⟨⟨45971271442, 77309411328⟩, 33, [], 33⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45971271442 77309411328 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 78031 (mod 131072): B = 46024945426 (mod 77309411328), clock 33, endpoint 230644712 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨46024945426, 77309411328⟩, 33, [], 33⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46024945426 77309411328 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 78181 (mod 131072): B = 46113419026 (mod 77309411328), clock 33, endpoint 18718134419 + 31381059609 z. -/
def route493 : Chain :=
  ⟨⟨46113419026, 77309411328⟩, 33, [], 33⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46113419026 77309411328 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 78239 (mod 131072): B = 46147628818 (mod 77309411328), clock 33, endpoint 693778547 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨46147628818, 77309411328⟩, 33, [], 33⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46147628818 77309411328 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 78389 (mod 131072): B = 46236102418 (mod 77309411328), clock 33, endpoint 695108648 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨46236102418, 77309411328⟩, 33, [], 33⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46236102418 77309411328 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 78448 (mod 131072): B = 46270902034 (mod 77309411328), clock 33, endpoint 77292425 + 129140163 z. -/
def route496 : Chain :=
  ⟨⟨46270902034, 77309411328⟩, 33, [], 33⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46270902034 77309411328 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 78597 (mod 131072): B = 46358785810 (mod 77309411328), clock 33, endpoint 232317686 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨46358785810, 77309411328⟩, 33, [], 33⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46358785810 77309411328 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 78766 (mod 131072): B = 46458466066 (mod 77309411328), clock 33, endpoint 232817213 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨46458466066, 77309411328⟩, 33, [], 33⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46458466066 77309411328 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 78860 (mod 131072): B = 46513909522 (mod 77309411328), clock 33, endpoint 699285170 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨46513909522, 77309411328⟩, 33, [], 33⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46513909522 77309411328 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 78917 (mod 131072): B = 46547529490 (mod 77309411328), clock 33, endpoint 699790610 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨46547529490, 77309411328⟩, 33, [], 33⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46547529490 77309411328 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 78919 (mod 131072): B = 46548709138 (mod 77309411328), clock 33, endpoint 77756483 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨46548709138, 77309411328⟩, 33, [], 33⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46548709138 77309411328 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 79087 (mod 131072): B = 46647799570 (mod 77309411328), clock 33, endpoint 233766020 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨46647799570, 77309411328⟩, 33, [], 33⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46647799570 77309411328 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 79332 (mod 131072): B = 46792306450 (mod 77309411328), clock 33, endpoint 234490187 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨46792306450, 77309411328⟩, 33, [], 33⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46792306450 77309411328 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 79899 (mod 131072): B = 47126736658 (mod 77309411328), clock 33, endpoint 78722039 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨47126736658, 77309411328⟩, 33, [], 33⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47126736658 77309411328 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 80266 (mod 131072): B = 47343202066 (mod 77309411328), clock 33, endpoint 2135257994 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨47343202066, 77309411328⟩, 33, [], 33⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47343202066 77309411328 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 80346 (mod 131072): B = 47390387986 (mod 77309411328), clock 33, endpoint 2137386158 + 3486784401 z. -/
def route506 : Chain :=
  ⟨⟨47390387986, 77309411328⟩, 33, [], 33⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47390387986 77309411328 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 80391 (mod 131072): B = 47416930066 (mod 77309411328), clock 33, endpoint 79206788 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨47416930066, 77309411328⟩, 33, [], 33⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47416930066 77309411328 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 80427 (mod 131072): B = 47438163730 (mod 77309411328), clock 33, endpoint 79242257 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨47438163730, 77309411328⟩, 33, [], 33⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47438163730 77309411328 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 80445 (mod 131072): B = 47448780562 (mod 77309411328), clock 33, endpoint 237779975 + 387420489 z. -/
def route509 : Chain :=
  ⟨⟨47448780562, 77309411328⟩, 33, [], 33⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47448780562 77309411328 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 80782 (mod 131072): B = 47647551250 (mod 77309411328), clock 33, endpoint 6446953964 + 10460353203 z. -/
def route510 : Chain :=
  ⟨⟨47647551250, 77309411328⟩, 33, [], 33⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47647551250 77309411328 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 81103 (mod 131072): B = 47836884754 (mod 77309411328), clock 33, endpoint 719174639 + 1162261467 z. -/
def route511 : Chain :=
  ⟨⟨47836884754, 77309411328⟩, 33, [], 33⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47836884754 77309411328 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 81450 (mod 131072): B = 48041553682 (mod 77309411328), clock 33, endpoint 2166754826 + 3486784401 z. -/
def route512 : Chain :=
  ⟨⟨48041553682, 77309411328⟩, 33, [], 33⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48041553682 77309411328 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 81492 (mod 131072): B = 48066326290 (mod 77309411328), clock 33, endpoint 2167872113 + 3486784401 z. -/
def route513 : Chain :=
  ⟨⟨48066326290, 77309411328⟩, 33, [], 33⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48066326290 77309411328 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 81612 (mod 131072): B = 48137105170 (mod 77309411328), clock 33, endpoint 723688121 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨48137105170, 77309411328⟩, 33, [], 33⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48137105170 77309411328 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 82026 (mod 131072): B = 48381292306 (mod 77309411328), clock 33, endpoint 6546232829 + 10460353203 z. -/
def route515 : Chain :=
  ⟨⟨48381292306, 77309411328⟩, 33, [], 33⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48381292306 77309411328 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 82156 (mod 131072): B = 48457969426 (mod 77309411328), clock 33, endpoint 728511959 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨48457969426, 77309411328⟩, 33, [], 33⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48457969426 77309411328 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 82202 (mod 131072): B = 48485101330 (mod 77309411328), clock 33, endpoint 728919857 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨48485101330, 77309411328⟩, 33, [], 33⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48485101330 77309411328 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 82412 (mod 131072): B = 48608964370 (mod 77309411328), clock 33, endpoint 2192346002 + 3486784401 z. -/
def route518 : Chain :=
  ⟨⟨48608964370, 77309411328⟩, 33, [], 33⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48608964370 77309411328 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 82424 (mod 131072): B = 48616042258 (mod 77309411328), clock 33, endpoint 243629471 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨48616042258, 77309411328⟩, 33, [], 33⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48616042258 77309411328 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 82516 (mod 131072): B = 48670306066 (mod 77309411328), clock 33, endpoint 6585337847 + 10460353203 z. -/
def route520 : Chain :=
  ⟨⟨48670306066, 77309411328⟩, 33, [], 33⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48670306066 77309411328 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 82646 (mod 131072): B = 48746983186 (mod 77309411328), clock 33, endpoint 732856961 + 1162261467 z. -/
def route521 : Chain :=
  ⟨⟨48746983186, 77309411328⟩, 33, [], 33⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48746983186 77309411328 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 82754 (mod 131072): B = 48810684178 (mod 77309411328), clock 33, endpoint 2201443904 + 3486784401 z. -/
def route522 : Chain :=
  ⟨⟨48810684178, 77309411328⟩, 33, [], 33⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48810684178 77309411328 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 83053 (mod 131072): B = 48987041554 (mod 77309411328), clock 33, endpoint 27276518 + 43046721 z. -/
def route523 : Chain :=
  ⟨⟨48987041554, 77309411328⟩, 33, [], 33⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48987041554 77309411328 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 83226 (mod 131072): B = 49089081106 (mod 77309411328), clock 33, endpoint 2214000074 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨49089081106, 77309411328⟩, 33, [], 33⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49089081106 77309411328 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 83365 (mod 131072): B = 49171066642 (mod 77309411328), clock 33, endpoint 739232588 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨49171066642, 77309411328⟩, 33, [], 33⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49171066642 77309411328 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 83402 (mod 131072): B = 49192890130 (mod 77309411328), clock 33, endpoint 2218682036 + 3486784401 z. -/
def route526 : Chain :=
  ⟨⟨49192890130, 77309411328⟩, 33, [], 33⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49192890130 77309411328 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 83798 (mod 131072): B = 49426460434 (mod 77309411328), clock 33, endpoint 743072150 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨49426460434, 77309411328⟩, 33, [], 33⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49426460434 77309411328 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 83876 (mod 131072): B = 49472466706 (mod 77309411328), clock 33, endpoint 82640423 + 129140163 z. -/
def route528 : Chain :=
  ⟨⟨49472466706, 77309411328⟩, 33, [], 33⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49472466706 77309411328 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 83938 (mod 131072): B = 49509035794 (mod 77309411328), clock 33, endpoint 2232940736 + 3486784401 z. -/
def route529 : Chain :=
  ⟨⟨49509035794, 77309411328⟩, 33, [], 33⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49509035794 77309411328 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 83952 (mod 131072): B = 49517293330 (mod 77309411328), clock 33, endpoint 82715303 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨49517293330, 77309411328⟩, 33, [], 33⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49517293330 77309411328 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 84159 (mod 131072): B = 49639386898 (mod 77309411328), clock 33, endpoint 82919252 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨49639386898, 77309411328⟩, 33, [], 33⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49639386898 77309411328 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 84349 (mod 131072): B = 49751453458 (mod 77309411328), clock 33, endpoint 83106452 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨49751453458, 77309411328⟩, 33, [], 33⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49751453458 77309411328 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 84496 (mod 131072): B = 49838157586 (mod 77309411328), clock 33, endpoint 249753854 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨49838157586, 77309411328⟩, 33, [], 33⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49838157586 77309411328 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 84514 (mod 131072): B = 49848774418 (mod 77309411328), clock 33, endpoint 6744790559 + 10460353203 z. -/
def route534 : Chain :=
  ⟨⟨49848774418, 77309411328⟩, 33, [], 33⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49848774418 77309411328 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 84684 (mod 131072): B = 49949044498 (mod 77309411328), clock 33, endpoint 2252785871 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨49949044498, 77309411328⟩, 33, [], 33⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49949044498 77309411328 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 84798 (mod 131072): B = 50016284434 (mod 77309411328), clock 33, endpoint 250646501 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨50016284434, 77309411328⟩, 33, [], 33⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50016284434 77309411328 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 84829 (mod 131072): B = 50034568978 (mod 77309411328), clock 33, endpoint 250738130 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨50034568978, 77309411328⟩, 33, [], 33⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50034568978 77309411328 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 84855 (mod 131072): B = 50049904402 (mod 77309411328), clock 33, endpoint 250814981 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨50049904402, 77309411328⟩, 33, [], 33⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50049904402 77309411328 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 84912 (mod 131072): B = 50083524370 (mod 77309411328), clock 33, endpoint 250983461 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨50083524370, 77309411328⟩, 33, [], 33⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50083524370 77309411328 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 84951 (mod 131072): B = 50106527506 (mod 77309411328), clock 33, endpoint 83699579 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨50106527506, 77309411328⟩, 33, [], 33⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50106527506 77309411328 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 85134 (mod 131072): B = 50214465298 (mod 77309411328), clock 33, endpoint 754918931 + 1162261467 z. -/
def route541 : Chain :=
  ⟨⟨50214465298, 77309411328⟩, 33, [], 33⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50214465298 77309411328 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 85237 (mod 131072): B = 50275217170 (mod 77309411328), clock 33, endpoint 755832269 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨50275217170, 77309411328⟩, 33, [], 33⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50275217170 77309411328 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 85532 (mod 131072): B = 50449215250 (mod 77309411328), clock 33, endpoint 6826033235 + 10460353203 z. -/
def route543 : Chain :=
  ⟨⟨50449215250, 77309411328⟩, 33, [], 33⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50449215250 77309411328 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 85703 (mod 131072): B = 50550075154 (mod 77309411328), clock 33, endpoint 759964457 + 1162261467 z. -/
def route544 : Chain :=
  ⟨⟨50550075154, 77309411328⟩, 33, [], 33⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50550075154 77309411328 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 85704 (mod 131072): B = 50550664978 (mod 77309411328), clock 33, endpoint 253324442 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨50550664978, 77309411328⟩, 33, [], 33⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50550664978 77309411328 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 85819 (mod 131072): B = 50618494738 (mod 77309411328), clock 33, endpoint 84554786 + 129140163 z. -/
def route546 : Chain :=
  ⟨⟨50618494738, 77309411328⟩, 33, [], 33⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50618494738 77309411328 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 85890 (mod 131072): B = 50660372242 (mod 77309411328), clock 33, endpoint 2284867946 + 3486784401 z. -/
def route547 : Chain :=
  ⟨⟨50660372242, 77309411328⟩, 33, [], 33⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50660372242 77309411328 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 86061 (mod 131072): B = 50761232146 (mod 77309411328), clock 33, endpoint 254379656 + 387420489 z. -/
def route548 : Chain :=
  ⟨⟨50761232146, 77309411328⟩, 33, [], 33⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50761232146 77309411328 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 86079 (mod 131072): B = 50771848978 (mod 77309411328), clock 33, endpoint 763298579 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨50771848978, 77309411328⟩, 33, [], 33⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50771848978 77309411328 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 86286 (mod 131072): B = 50893942546 (mod 77309411328), clock 33, endpoint 765134120 + 1162261467 z. -/
def route550 : Chain :=
  ⟨⟨50893942546, 77309411328⟩, 33, [], 33⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50893942546 77309411328 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 86344 (mod 131072): B = 50928152338 (mod 77309411328), clock 33, endpoint 255216143 + 387420489 z. -/
def route551 : Chain :=
  ⟨⟨50928152338, 77309411328⟩, 33, [], 33⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50928152338 77309411328 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 86437 (mod 131072): B = 50983005970 (mod 77309411328), clock 33, endpoint 2299419272 + 3486784401 z. -/
def route552 : Chain :=
  ⟨⟨50983005970, 77309411328⟩, 33, [], 33⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50983005970 77309411328 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 86704 (mod 131072): B = 51140488978 (mod 77309411328), clock 33, endpoint 85426742 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨51140488978, 77309411328⟩, 33, [], 33⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51140488978 77309411328 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 86796 (mod 131072): B = 51194752786 (mod 77309411328), clock 33, endpoint 256552157 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨51194752786, 77309411328⟩, 33, [], 33⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51194752786 77309411328 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 86827 (mod 131072): B = 51213037330 (mod 77309411328), clock 33, endpoint 256643786 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨51213037330, 77309411328⟩, 33, [], 33⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51213037330 77309411328 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 86891 (mod 131072): B = 51250786066 (mod 77309411328), clock 33, endpoint 256832957 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨51250786066, 77309411328⟩, 33, [], 33⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51250786066 77309411328 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 86952 (mod 131072): B = 51286765330 (mod 77309411328), clock 33, endpoint 771039776 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨51286765330, 77309411328⟩, 33, [], 33⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51286765330 77309411328 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 87060 (mod 131072): B = 51350466322 (mod 77309411328), clock 33, endpoint 257332484 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨51350466322, 77309411328⟩, 33, [], 33⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51350466322 77309411328 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 87116 (mod 131072): B = 51383496466 (mod 77309411328), clock 33, endpoint 772494023 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨51383496466, 77309411328⟩, 33, [], 33⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51383496466 77309411328 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 87178 (mod 131072): B = 51420065554 (mod 77309411328), clock 33, endpoint 773043797 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨51420065554, 77309411328⟩, 33, [], 33⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51420065554 77309411328 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 87450 (mod 131072): B = 51580497682 (mod 77309411328), clock 33, endpoint 6979101446 + 10460353203 z. -/
def route561 : Chain :=
  ⟨⟨51580497682, 77309411328⟩, 33, [], 33⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51580497682 77309411328 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 87530 (mod 131072): B = 51627683602 (mod 77309411328), clock 33, endpoint 776165105 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨51627683602, 77309411328⟩, 33, [], 33⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51627683602 77309411328 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 87581 (mod 131072): B = 51657764626 (mod 77309411328), clock 33, endpoint 258872447 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨51657764626, 77309411328⟩, 33, [], 33⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51657764626 77309411328 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 87642 (mod 131072): B = 51693743890 (mod 77309411328), clock 33, endpoint 2331474743 + 3486784401 z. -/
def route564 : Chain :=
  ⟨⟨51693743890, 77309411328⟩, 33, [], 33⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51693743890 77309411328 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 87951 (mod 131072): B = 51875999506 (mod 77309411328), clock 33, endpoint 779898260 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨51875999506, 77309411328⟩, 33, [], 33⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51875999506 77309411328 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 88136 (mod 131072): B = 51985116946 (mod 77309411328), clock 33, endpoint 86837636 + 129140163 z. -/
def route566 : Chain :=
  ⟨⟨51985116946, 77309411328⟩, 33, [], 33⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51985116946 77309411328 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 88202 (mod 131072): B = 52024045330 (mod 77309411328), clock 33, endpoint 2346371894 + 3486784401 z. -/
def route567 : Chain :=
  ⟨⟨52024045330, 77309411328⟩, 33, [], 33⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52024045330 77309411328 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 88826 (mod 131072): B = 52392095506 (mod 77309411328), clock 33, endpoint 2362971575 + 3486784401 z. -/
def route568 : Chain :=
  ⟨⟨52392095506, 77309411328⟩, 33, [], 33⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52392095506 77309411328 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 88869 (mod 131072): B = 52417457938 (mod 77309411328), clock 33, endpoint 788038490 + 1162261467 z. -/
def route569 : Chain :=
  ⟨⟨52417457938, 77309411328⟩, 33, [], 33⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52417457938 77309411328 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 89418 (mod 131072): B = 52741271314 (mod 77309411328), clock 33, endpoint 2378719991 + 3486784401 z. -/
def route570 : Chain :=
  ⟨⟨52741271314, 77309411328⟩, 33, [], 33⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52741271314 77309411328 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 89616 (mod 131072): B = 52858056466 (mod 77309411328), clock 33, endpoint 794662400 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨52858056466, 77309411328⟩, 33, [], 33⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52858056466 77309411328 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 89666 (mod 131072): B = 52887547666 (mod 77309411328), clock 33, endpoint 795105767 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨52887547666, 77309411328⟩, 33, [], 33⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52887547666 77309411328 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 89754 (mod 131072): B = 52939452178 (mod 77309411328), clock 33, endpoint 795886094 + 1162261467 z. -/
def route573 : Chain :=
  ⟨⟨52939452178, 77309411328⟩, 33, [], 33⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52939452178 77309411328 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 89824 (mod 131072): B = 52980739858 (mod 77309411328), clock 33, endpoint 265502270 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨52980739858, 77309411328⟩, 33, [], 33⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52980739858 77309411328 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 89962 (mod 131072): B = 53062135570 (mod 77309411328), clock 33, endpoint 265910168 + 387420489 z. -/
def route575 : Chain :=
  ⟨⟨53062135570, 77309411328⟩, 33, [], 33⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53062135570 77309411328 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 90018 (mod 131072): B = 53095165714 (mod 77309411328), clock 33, endpoint 798227075 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨53095165714, 77309411328⟩, 33, [], 33⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53095165714 77309411328 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 90283 (mod 131072): B = 53251469074 (mod 77309411328), clock 33, endpoint 266858975 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨53251469074, 77309411328⟩, 33, [], 33⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53251469074 77309411328 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 90314 (mod 131072): B = 53269753618 (mod 77309411328), clock 33, endpoint 266950604 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨53269753618, 77309411328⟩, 33, [], 33⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53269753618 77309411328 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 90690 (mod 131072): B = 53491527442 (mod 77309411328), clock 33, endpoint 2412557804 + 3486784401 z. -/
def route579 : Chain :=
  ⟨⟨53491527442, 77309411328⟩, 33, [], 33⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53491527442 77309411328 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 90848 (mod 131072): B = 53584719634 (mod 77309411328), clock 33, endpoint 805586978 + 1162261467 z. -/
def route580 : Chain :=
  ⟨⟨53584719634, 77309411328⟩, 33, [], 33⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53584719634 77309411328 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 91356 (mod 131072): B = 53884350226 (mod 77309411328), clock 33, endpoint 21872472950 + 31381059609 z. -/
def route581 : Chain :=
  ⟨⟨53884350226, 77309411328⟩, 33, [], 33⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53884350226 77309411328 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 91397 (mod 131072): B = 53908533010 (mod 77309411328), clock 33, endpoint 90050573 + 129140163 z. -/
def route582 : Chain :=
  ⟨⟨53908533010, 77309411328⟩, 33, [], 33⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53908533010 77309411328 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 91415 (mod 131072): B = 53919149842 (mod 77309411328), clock 33, endpoint 270204923 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨53919149842, 77309411328⟩, 33, [], 33⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53919149842 77309411328 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 91623 (mod 131072): B = 54041833234 (mod 77309411328), clock 33, endpoint 90273242 + 129140163 z. -/
def route584 : Chain :=
  ⟨⟨54041833234, 77309411328⟩, 33, [], 33⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54041833234 77309411328 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 91764 (mod 131072): B = 54124998418 (mod 77309411328), clock 33, endpoint 2441128409 + 3486784401 z. -/
def route585 : Chain :=
  ⟨⟨54124998418, 77309411328⟩, 33, [], 33⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54124998418 77309411328 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 91772 (mod 131072): B = 54129717010 (mod 77309411328), clock 33, endpoint 271260137 + 387420489 z. -/
def route586 : Chain :=
  ⟨⟨54129717010, 77309411328⟩, 33, [], 33⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54129717010 77309411328 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 91906 (mod 131072): B = 54208753426 (mod 77309411328), clock 33, endpoint 2444905901 + 3486784401 z. -/
def route587 : Chain :=
  ⟨⟨54208753426, 77309411328⟩, 33, [], 33⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54208753426 77309411328 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 91979 (mod 131072): B = 54251810578 (mod 77309411328), clock 33, endpoint 2446847858 + 3486784401 z. -/
def route588 : Chain :=
  ⟨⟨54251810578, 77309411328⟩, 33, [], 33⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54251810578 77309411328 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 92092 (mod 131072): B = 54318460690 (mod 77309411328), clock 33, endpoint 816617963 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨54318460690, 77309411328⟩, 33, [], 33⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54318460690 77309411328 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 92094 (mod 131072): B = 54319640338 (mod 77309411328), clock 33, endpoint 90737300 + 129140163 z. -/
def route590 : Chain :=
  ⟨⟨54319640338, 77309411328⟩, 33, [], 33⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54319640338 77309411328 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 92375 (mod 131072): B = 54485380882 (mod 77309411328), clock 33, endpoint 819127424 + 1162261467 z. -/
def route591 : Chain :=
  ⟨⟨54485380882, 77309411328⟩, 33, [], 33⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54485380882 77309411328 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 92450 (mod 131072): B = 54529617682 (mod 77309411328), clock 33, endpoint 273264158 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨54529617682, 77309411328⟩, 33, [], 33⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54529617682 77309411328 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 92605 (mod 131072): B = 54621040402 (mod 77309411328), clock 33, endpoint 91240769 + 129140163 z. -/
def route593 : Chain :=
  ⟨⟨54621040402, 77309411328⟩, 33, [], 33⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54621040402 77309411328 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 92802 (mod 131072): B = 54737235730 (mod 77309411328), clock 33, endpoint 274304594 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨54737235730, 77309411328⟩, 33, [], 33⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54737235730 77309411328 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 93034 (mod 131072): B = 54874074898 (mod 77309411328), clock 33, endpoint 824971007 + 1162261467 z. -/
def route595 : Chain :=
  ⟨⟨54874074898, 77309411328⟩, 33, [], 33⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54874074898 77309411328 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 93792 (mod 131072): B = 55321161490 (mod 77309411328), clock 33, endpoint 92410274 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨55321161490, 77309411328⟩, 33, [], 33⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55321161490 77309411328 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 93808 (mod 131072): B = 55330598674 (mod 77309411328), clock 33, endpoint 277278113 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨55330598674, 77309411328⟩, 33, [], 33⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55330598674 77309411328 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 94015 (mod 131072): B = 55452692242 (mod 77309411328), clock 33, endpoint 277889960 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨55452692242, 77309411328⟩, 33, [], 33⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55452692242 77309411328 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 94351 (mod 131072): B = 55650873106 (mod 77309411328), clock 33, endpoint 836649308 + 1162261467 z. -/
def route599 : Chain :=
  ⟨⟨55650873106, 77309411328⟩, 33, [], 33⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55650873106 77309411328 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 94420 (mod 131072): B = 55691570962 (mod 77309411328), clock 33, endpoint 837261155 + 1162261467 z. -/
def route600 : Chain :=
  ⟨⟨55691570962, 77309411328⟩, 33, [], 33⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55691570962 77309411328 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 94422 (mod 131072): B = 55692750610 (mod 77309411328), clock 33, endpoint 2511836669 + 3486784401 z. -/
def route601 : Chain :=
  ⟨⟨55692750610, 77309411328⟩, 33, [], 33⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55692750610 77309411328 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 94920 (mod 131072): B = 55986482962 (mod 77309411328), clock 33, endpoint 841694834 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨55986482962, 77309411328⟩, 33, [], 33⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55986482962 77309411328 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 95045 (mod 131072): B = 56060210962 (mod 77309411328), clock 33, endpoint 280934417 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨56060210962, 77309411328⟩, 33, [], 33⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56060210962 77309411328 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 95254 (mod 131072): B = 56183484178 (mod 77309411328), clock 33, endpoint 2533969577 + 3486784401 z. -/
def route604 : Chain :=
  ⟨⟨56183484178, 77309411328⟩, 33, [], 33⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56183484178 77309411328 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 95348 (mod 131072): B = 56238927634 (mod 77309411328), clock 33, endpoint 2536470170 + 3486784401 z. -/
def route605 : Chain :=
  ⟨⟨56238927634, 77309411328⟩, 33, [], 33⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56238927634 77309411328 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 95446 (mod 131072): B = 56296730386 (mod 77309411328), clock 33, endpoint 7617231515 + 10460353203 z. -/
def route606 : Chain :=
  ⟨⟨56296730386, 77309411328⟩, 33, [], 33⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56296730386 77309411328 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 95522 (mod 131072): B = 56341557010 (mod 77309411328), clock 33, endpoint 847032977 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨56341557010, 77309411328⟩, 33, [], 33⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56341557010 77309411328 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 95600 (mod 131072): B = 56387563282 (mod 77309411328), clock 33, endpoint 94191626 + 129140163 z. -/
def route608 : Chain :=
  ⟨⟨56387563282, 77309411328⟩, 33, [], 33⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56387563282 77309411328 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 95610 (mod 131072): B = 56393461522 (mod 77309411328), clock 33, endpoint 2543439908 + 3486784401 z. -/
def route609 : Chain :=
  ⟨⟨56393461522, 77309411328⟩, 33, [], 33⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56393461522 77309411328 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 95787 (mod 131072): B = 56497860370 (mod 77309411328), clock 33, endpoint 283127609 + 387420489 z. -/
def route610 : Chain :=
  ⟨⟨56497860370, 77309411328⟩, 33, [], 33⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56497860370 77309411328 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 95824 (mod 131072): B = 56519683858 (mod 77309411328), clock 33, endpoint 849710918 + 1162261467 z. -/
def route611 : Chain :=
  ⟨⟨56519683858, 77309411328⟩, 33, [], 33⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56519683858 77309411328 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 96006 (mod 131072): B = 56627031826 (mod 77309411328), clock 33, endpoint 283774925 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨56627031826, 77309411328⟩, 33, [], 33⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56627031826 77309411328 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 96277 (mod 131072): B = 56786874130 (mod 77309411328), clock 33, endpoint 284575943 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨56786874130, 77309411328⟩, 33, [], 33⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56786874130 77309411328 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 96540 (mod 131072): B = 56941997842 (mod 77309411328), clock 33, endpoint 856059941 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨56941997842, 77309411328⟩, 33, [], 33⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56941997842 77309411328 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 96728 (mod 131072): B = 57052884754 (mod 77309411328), clock 33, endpoint 7719543020 + 10460353203 z. -/
def route615 : Chain :=
  ⟨⟨57052884754, 77309411328⟩, 33, [], 33⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57052884754 77309411328 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 96910 (mod 131072): B = 57160232722 (mod 77309411328), clock 33, endpoint 2578022579 + 3486784401 z. -/
def route616 : Chain :=
  ⟨⟨57160232722, 77309411328⟩, 33, [], 33⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57160232722 77309411328 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 97778 (mod 131072): B = 57672199954 (mod 77309411328), clock 33, endpoint 289012574 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨57672199954, 77309411328⟩, 33, [], 33⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57672199954 77309411328 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 97802 (mod 131072): B = 57686355730 (mod 77309411328), clock 33, endpoint 23415764492 + 31381059609 z. -/
def route618 : Chain :=
  ⟨⟨57686355730, 77309411328⟩, 33, [], 33⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57686355730 77309411328 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 98004 (mod 131072): B = 57805500178 (mod 77309411328), clock 33, endpoint 289680581 + 387420489 z. -/
def route619 : Chain :=
  ⟨⟨57805500178, 77309411328⟩, 33, [], 33⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57805500178 77309411328 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 98148 (mod 131072): B = 57890434834 (mod 77309411328), clock 33, endpoint 870318641 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨57890434834, 77309411328⟩, 33, [], 33⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57890434834 77309411328 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 98482 (mod 131072): B = 58087436050 (mod 77309411328), clock 33, endpoint 291093446 + 387420489 z. -/
def route621 : Chain :=
  ⟨⟨58087436050, 77309411328⟩, 33, [], 33⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58087436050 77309411328 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 98578 (mod 131072): B = 58144059154 (mod 77309411328), clock 33, endpoint 97125734 + 129140163 z. -/
def route622 : Chain :=
  ⟨⟨58144059154, 77309411328⟩, 33, [], 33⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58144059154 77309411328 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 98638 (mod 131072): B = 58179448594 (mod 77309411328), clock 33, endpoint 874663643 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨58179448594, 77309411328⟩, 33, [], 33⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58179448594 77309411328 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 98861 (mod 131072): B = 58310979346 (mod 77309411328), clock 33, endpoint 97404563 + 129140163 z. -/
def route624 : Chain :=
  ⟨⟨58310979346, 77309411328⟩, 33, [], 33⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58310979346 77309411328 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 98933 (mod 131072): B = 58353446674 (mod 77309411328), clock 33, endpoint 71059640411 + 94143178827 z. -/
def route625 : Chain :=
  ⟨⟨58353446674, 77309411328⟩, 33, [], 33⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58353446674 77309411328 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 99442 (mod 131072): B = 58653667090 (mod 77309411328), clock 33, endpoint 7936136939 + 10460353203 z. -/
def route626 : Chain :=
  ⟨⟨58653667090, 77309411328⟩, 33, [], 33⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58653667090 77309411328 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 99519 (mod 131072): B = 58699083538 (mod 77309411328), clock 33, endpoint 294158594 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨58699083538, 77309411328⟩, 33, [], 33⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58699083538 77309411328 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 99612 (mod 131072): B = 58753937170 (mod 77309411328), clock 33, endpoint 2649901331 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨58753937170, 77309411328⟩, 33, [], 33⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58753937170 77309411328 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 99688 (mod 131072): B = 58798763794 (mod 77309411328), clock 33, endpoint 294658121 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨58798763794, 77309411328⟩, 33, [], 33⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58798763794 77309411328 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 100197 (mod 131072): B = 59098984210 (mod 77309411328), clock 33, endpoint 296162615 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨59098984210, 77309411328⟩, 33, [], 33⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59098984210 77309411328 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 100290 (mod 131072): B = 59153837842 (mod 77309411328), clock 33, endpoint 24011437682 + 31381059609 z. -/
def route631 : Chain :=
  ⟨⟨59153837842, 77309411328⟩, 33, [], 33⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59153837842 77309411328 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 100631 (mod 131072): B = 59354967826 (mod 77309411328), clock 33, endpoint 892336277 + 1162261467 z. -/
def route632 : Chain :=
  ⟨⟨59354967826, 77309411328⟩, 33, [], 33⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59354967826 77309411328 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 100756 (mod 131072): B = 59428695826 (mod 77309411328), clock 33, endpoint 297814898 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨59428695826, 77309411328⟩, 33, [], 33⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59428695826 77309411328 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 100989 (mod 131072): B = 59566124818 (mod 77309411328), clock 33, endpoint 298503596 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨59566124818, 77309411328⟩, 33, [], 33⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59566124818 77309411328 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 101310 (mod 131072): B = 59755458322 (mod 77309411328), clock 33, endpoint 299452403 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨59755458322, 77309411328⟩, 33, [], 33⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59755458322 77309411328 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 101311 (mod 131072): B = 59756048146 (mod 77309411328), clock 33, endpoint 99818453 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨59756048146, 77309411328⟩, 33, [], 33⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59756048146 77309411328 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 101327 (mod 131072): B = 59765485330 (mod 77309411328), clock 33, endpoint 2695523852 + 3486784401 z. -/
def route637 : Chain :=
  ⟨⟨59765485330, 77309411328⟩, 33, [], 33⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59765485330 77309411328 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 101367 (mod 131072): B = 59789078290 (mod 77309411328), clock 33, endpoint 299620883 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨59789078290, 77309411328⟩, 33, [], 33⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59789078290 77309411328 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 101972 (mod 131072): B = 60145921810 (mod 77309411328), clock 33, endpoint 904227392 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨60145921810, 77309411328⟩, 33, [], 33⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60145921810 77309411328 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 102044 (mod 131072): B = 60188389138 (mod 77309411328), clock 33, endpoint 904865843 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨60188389138, 77309411328⟩, 33, [], 33⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60188389138 77309411328 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 102062 (mod 131072): B = 60199005970 (mod 77309411328), clock 33, endpoint 2715076361 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨60199005970, 77309411328⟩, 33, [], 33⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60199005970 77309411328 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 102367 (mod 131072): B = 60378902290 (mod 77309411328), clock 33, endpoint 100858889 + 129140163 z. -/
def route642 : Chain :=
  ⟨⟨60378902290, 77309411328⟩, 33, [], 33⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60378902290 77309411328 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 102552 (mod 131072): B = 60488019730 (mod 77309411328), clock 33, endpoint 24553002305 + 31381059609 z. -/
def route643 : Chain :=
  ⟨⟨60488019730, 77309411328⟩, 33, [], 33⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60488019730 77309411328 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 102760 (mod 131072): B = 60610703122 (mod 77309411328), clock 33, endpoint 911214866 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨60610703122, 77309411328⟩, 33, [], 33⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60610703122 77309411328 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 102968 (mod 131072): B = 60733386514 (mod 77309411328), clock 33, endpoint 304353092 + 387420489 z. -/
def route645 : Chain :=
  ⟨⟨60733386514, 77309411328⟩, 33, [], 33⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60733386514 77309411328 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 103124 (mod 131072): B = 60825399058 (mod 77309411328), clock 33, endpoint 914442581 + 1162261467 z. -/
def route646 : Chain :=
  ⟨⟨60825399058, 77309411328⟩, 33, [], 33⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60825399058 77309411328 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 103175 (mod 131072): B = 60855480082 (mod 77309411328), clock 33, endpoint 2744684453 + 3486784401 z. -/
def route647 : Chain :=
  ⟨⟨60855480082, 77309411328⟩, 33, [], 33⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60855480082 77309411328 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 103288 (mod 131072): B = 60922130194 (mod 77309411328), clock 33, endpoint 915896828 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨60922130194, 77309411328⟩, 33, [], 33⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60922130194 77309411328 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 103706 (mod 131072): B = 61168676626 (mod 77309411328), clock 33, endpoint 919603379 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨61168676626, 77309411328⟩, 33, [], 33⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61168676626 77309411328 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 103837 (mod 131072): B = 61245943570 (mod 77309411328), clock 33, endpoint 102307223 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨61245943570, 77309411328⟩, 33, [], 33⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61245943570 77309411328 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 103882 (mod 131072): B = 61272485650 (mod 77309411328), clock 33, endpoint 921164033 + 1162261467 z. -/
def route651 : Chain :=
  ⟨⟨61272485650, 77309411328⟩, 33, [], 33⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61272485650 77309411328 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 104331 (mod 131072): B = 61537316626 (mod 77309411328), clock 33, endpoint 308381825 + 387420489 z. -/
def route652 : Chain :=
  ⟨⟨61537316626, 77309411328⟩, 33, [], 33⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61537316626 77309411328 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 104479 (mod 131072): B = 61624610578 (mod 77309411328), clock 33, endpoint 102939761 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨61624610578, 77309411328⟩, 33, [], 33⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61624610578 77309411328 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 104572 (mod 131072): B = 61679464210 (mod 77309411328), clock 33, endpoint 103031390 + 129140163 z. -/
def route654 : Chain :=
  ⟨⟨61679464210, 77309411328⟩, 33, [], 33⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61679464210 77309411328 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 104733 (mod 131072): B = 61774425874 (mod 77309411328), clock 33, endpoint 309570050 + 387420489 z. -/
def route655 : Chain :=
  ⟨⟨61774425874, 77309411328⟩, 33, [], 33⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61774425874 77309411328 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 104816 (mod 131072): B = 61823381266 (mod 77309411328), clock 33, endpoint 309815381 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨61823381266, 77309411328⟩, 33, [], 33⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61823381266 77309411328 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 105135 (mod 131072): B = 62011535122 (mod 77309411328), clock 33, endpoint 310758275 + 387420489 z. -/
def route657 : Chain :=
  ⟨⟨62011535122, 77309411328⟩, 33, [], 33⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62011535122 77309411328 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 105612 (mod 131072): B = 62292881170 (mod 77309411328), clock 33, endpoint 936504551 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨62292881170, 77309411328⟩, 33, [], 33⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62292881170 77309411328 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 105983 (mod 131072): B = 62511705874 (mod 77309411328), clock 33, endpoint 939794339 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨62511705874, 77309411328⟩, 33, [], 33⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62511705874 77309411328 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 106370 (mod 131072): B = 62739967762 (mod 77309411328), clock 33, endpoint 943226003 + 1162261467 z. -/
def route660 : Chain :=
  ⟨⟨62739967762, 77309411328⟩, 33, [], 33⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62739967762 77309411328 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 106700 (mod 131072): B = 62934609682 (mod 77309411328), clock 33, endpoint 315384077 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨62934609682, 77309411328⟩, 33, [], 33⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62934609682 77309411328 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 106717 (mod 131072): B = 62944636690 (mod 77309411328), clock 33, endpoint 946302974 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨62944636690, 77309411328⟩, 33, [], 33⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62944636690 77309411328 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 107082 (mod 131072): B = 63159922450 (mod 77309411328), clock 33, endpoint 949539557 + 1162261467 z. -/
def route663 : Chain :=
  ⟨⟨63159922450, 77309411328⟩, 33, [], 33⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63159922450 77309411328 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 107350 (mod 131072): B = 63317995282 (mod 77309411328), clock 33, endpoint 951916007 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨63317995282, 77309411328⟩, 33, [], 33⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63317995282 77309411328 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 107359 (mod 131072): B = 63323303698 (mod 77309411328), clock 33, endpoint 2855987444 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨63323303698, 77309411328⟩, 33, [], 33⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63323303698 77309411328 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 107378 (mod 131072): B = 63334510354 (mod 77309411328), clock 33, endpoint 317388098 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨63334510354, 77309411328⟩, 33, [], 33⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63334510354 77309411328 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 107424 (mod 131072): B = 63361642258 (mod 77309411328), clock 33, endpoint 35280452 + 43046721 z. -/
def route667 : Chain :=
  ⟨⟨63361642258, 77309411328⟩, 33, [], 33⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63361642258 77309411328 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 107485 (mod 131072): B = 63397621522 (mod 77309411328), clock 33, endpoint 317704367 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨63397621522, 77309411328⟩, 33, [], 33⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63397621522 77309411328 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 107531 (mod 131072): B = 63424753426 (mod 77309411328), clock 33, endpoint 105946778 + 129140163 z. -/
def route669 : Chain :=
  ⟨⟨63424753426, 77309411328⟩, 33, [], 33⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63424753426 77309411328 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 107707 (mod 131072): B = 63528562450 (mod 77309411328), clock 33, endpoint 35373395 + 43046721 z. -/
def route670 : Chain :=
  ⟨⟨63528562450, 77309411328⟩, 33, [], 33⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63528562450 77309411328 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 107730 (mod 131072): B = 63542128402 (mod 77309411328), clock 33, endpoint 318428534 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨63542128402, 77309411328⟩, 33, [], 33⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63542128402 77309411328 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 107736 (mod 131072): B = 63545667346 (mod 77309411328), clock 33, endpoint 955338806 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨63545667346, 77309411328⟩, 33, [], 33⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63545667346 77309411328 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 108220 (mod 131072): B = 63831142162 (mod 77309411328), clock 33, endpoint 319876868 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨63831142162, 77309411328⟩, 33, [], 33⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63831142162 77309411328 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 108453 (mod 131072): B = 63968571154 (mod 77309411328), clock 33, endpoint 320565566 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨63968571154, 77309411328⟩, 33, [], 33⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63968571154 77309411328 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 108460 (mod 131072): B = 63972699922 (mod 77309411328), clock 33, endpoint 961758767 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨63972699922, 77309411328⟩, 33, [], 33⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63972699922 77309411328 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 108590 (mod 131072): B = 64049377042 (mod 77309411328), clock 33, endpoint 962911523 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨64049377042, 77309411328⟩, 33, [], 33⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64049377042 77309411328 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 108596 (mod 131072): B = 64052915986 (mod 77309411328), clock 33, endpoint 2888894180 + 3486784401 z. -/
def route677 : Chain :=
  ⟨⟨64052915986, 77309411328⟩, 33, [], 33⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64052915986 77309411328 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 108682 (mod 131072): B = 64103640850 (mod 77309411328), clock 33, endpoint 963727319 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨64103640850, 77309411328⟩, 33, [], 33⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64103640850 77309411328 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 108720 (mod 131072): B = 64126054162 (mod 77309411328), clock 33, endpoint 107118254 + 129140163 z. -/
def route679 : Chain :=
  ⟨⟨64126054162, 77309411328⟩, 33, [], 33⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64126054162 77309411328 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 109055 (mod 131072): B = 64323645202 (mod 77309411328), clock 33, endpoint 2901104525 + 3486784401 z. -/
def route680 : Chain :=
  ⟨⟨64323645202, 77309411328⟩, 33, [], 33⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64323645202 77309411328 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 109200 (mod 131072): B = 64409169682 (mod 77309411328), clock 33, endpoint 322773536 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨64409169682, 77309411328⟩, 33, [], 33⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64409169682 77309411328 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 109570 (mod 131072): B = 64627404562 (mod 77309411328), clock 33, endpoint 971601527 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨64627404562, 77309411328⟩, 33, [], 33⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64627404562 77309411328 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 109608 (mod 131072): B = 64649817874 (mod 77309411328), clock 33, endpoint 971938487 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨64649817874, 77309411328⟩, 33, [], 33⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64649817874 77309411328 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 109678 (mod 131072): B = 64691105554 (mod 77309411328), clock 33, endpoint 324186401 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨64691105554, 77309411328⟩, 33, [], 33⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64691105554 77309411328 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 109834 (mod 131072): B = 64783118098 (mod 77309411328), clock 33, endpoint 973942508 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨64783118098, 77309411328⟩, 33, [], 33⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64783118098 77309411328 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 109838 (mod 131072): B = 64785477394 (mod 77309411328), clock 33, endpoint 973977977 + 1162261467 z. -/
def route686 : Chain :=
  ⟨⟨64785477394, 77309411328⟩, 33, [], 33⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64785477394 77309411328 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 109903 (mod 131072): B = 64823815954 (mod 77309411328), clock 33, endpoint 8770989197 + 10460353203 z. -/
def route687 : Chain :=
  ⟨⟨64823815954, 77309411328⟩, 33, [], 33⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64823815954 77309411328 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 109941 (mod 131072): B = 64846229266 (mod 77309411328), clock 33, endpoint 974891315 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨64846229266, 77309411328⟩, 33, [], 33⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64846229266 77309411328 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 110255 (mod 131072): B = 65031434002 (mod 77309411328), clock 33, endpoint 977675663 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨65031434002, 77309411328⟩, 33, [], 33⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65031434002 77309411328 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 110283 (mod 131072): B = 65047949074 (mod 77309411328), clock 33, endpoint 108658217 + 129140163 z. -/
def route690 : Chain :=
  ⟨⟨65047949074, 77309411328⟩, 33, [], 33⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65047949074 77309411328 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 110432 (mod 131072): B = 65135832850 (mod 77309411328), clock 33, endpoint 326415062 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨65135832850, 77309411328⟩, 33, [], 33⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65135832850 77309411328 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 110444 (mod 131072): B = 65142910738 (mod 77309411328), clock 33, endpoint 326450531 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨65142910738, 77309411328⟩, 33, [], 33⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65142910738 77309411328 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 110450 (mod 131072): B = 65146449682 (mod 77309411328), clock 33, endpoint 979404797 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨65146449682, 77309411328⟩, 33, [], 33⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65146449682 77309411328 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 110527 (mod 131072): B = 65191866130 (mod 77309411328), clock 33, endpoint 326695862 + 387420489 z. -/
def route694 : Chain :=
  ⟨⟨65191866130, 77309411328⟩, 33, [], 33⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65191866130 77309411328 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 110808 (mod 131072): B = 65357606674 (mod 77309411328), clock 33, endpoint 2947737926 + 3486784401 z. -/
def route695 : Chain :=
  ⟨⟨65357606674, 77309411328⟩, 33, [], 33⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65357606674 77309411328 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 110934 (mod 131072): B = 65431924498 (mod 77309411328), clock 33, endpoint 327898865 + 387420489 z. -/
def route696 : Chain :=
  ⟨⟨65431924498, 77309411328⟩, 33, [], 33⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65431924498 77309411328 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 110948 (mod 131072): B = 65440182034 (mod 77309411328), clock 33, endpoint 983820737 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨65440182034, 77309411328⟩, 33, [], 33⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65440182034 77309411328 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 110998 (mod 131072): B = 65469673234 (mod 77309411328), clock 33, endpoint 8858376938 + 10460353203 z. -/
def route698 : Chain :=
  ⟨⟨65469673234, 77309411328⟩, 33, [], 33⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65469673234 77309411328 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 111082 (mod 131072): B = 65519218450 (mod 77309411328), clock 33, endpoint 985008962 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨65519218450, 77309411328⟩, 33, [], 33⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65519218450 77309411328 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 111130 (mod 131072): B = 65547530002 (mod 77309411328), clock 33, endpoint 2956303784 + 3486784401 z. -/
def route700 : Chain :=
  ⟨⟨65547530002, 77309411328⟩, 33, [], 33⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65547530002 77309411328 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 111170 (mod 131072): B = 65571122962 (mod 77309411328), clock 33, endpoint 985789289 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨65571122962, 77309411328⟩, 33, [], 33⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65571122962 77309411328 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 111205 (mod 131072): B = 65591766802 (mod 77309411328), clock 33, endpoint 328699883 + 387420489 z. -/
def route702 : Chain :=
  ⟨⟨65591766802, 77309411328⟩, 33, [], 33⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65591766802 77309411328 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 111261 (mod 131072): B = 65624796946 (mod 77309411328), clock 33, endpoint 986596220 + 1162261467 z. -/
def route703 : Chain :=
  ⟨⟨65624796946, 77309411328⟩, 33, [], 33⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65624796946 77309411328 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 111263 (mod 131072): B = 65625976594 (mod 77309411328), clock 33, endpoint 109623773 + 129140163 z. -/
def route704 : Chain :=
  ⟨⟨65625976594, 77309411328⟩, 33, [], 33⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65625976594 77309411328 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 111301 (mod 131072): B = 65648389906 (mod 77309411328), clock 33, endpoint 109661213 + 129140163 z. -/
def route705 : Chain :=
  ⟨⟨65648389906, 77309411328⟩, 33, [], 33⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65648389906 77309411328 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 111796 (mod 131072): B = 65940352786 (mod 77309411328), clock 33, endpoint 2974020752 + 3486784401 z. -/
def route706 : Chain :=
  ⟨⟨65940352786, 77309411328⟩, 33, [], 33⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65940352786 77309411328 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 111952 (mod 131072): B = 66032365330 (mod 77309411328), clock 33, endpoint 330907853 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨66032365330, 77309411328⟩, 33, [], 33⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66032365330 77309411328 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 112014 (mod 131072): B = 66068934418 (mod 77309411328), clock 33, endpoint 2979820001 + 3486784401 z. -/
def route708 : Chain :=
  ⟨⟨66068934418, 77309411328⟩, 33, [], 33⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66068934418 77309411328 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 112055 (mod 131072): B = 66093117202 (mod 77309411328), clock 33, endpoint 110404100 + 129140163 z. -/
def route709 : Chain :=
  ⟨⟨66093117202, 77309411328⟩, 33, [], 33⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66093117202 77309411328 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 112197 (mod 131072): B = 66176872210 (mod 77309411328), clock 33, endpoint 331632020 + 387420489 z. -/
def route710 : Chain :=
  ⟨⟨66176872210, 77309411328⟩, 33, [], 33⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66176872210 77309411328 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 112322 (mod 131072): B = 66250600210 (mod 77309411328), clock 33, endpoint 996004478 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨66250600210, 77309411328⟩, 33, [], 33⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66250600210 77309411328 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 113240 (mod 131072): B = 66792058642 (mod 77309411328), clock 33, endpoint 1004144708 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨66792058642, 77309411328⟩, 33, [], 33⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66792058642 77309411328 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 113258 (mod 131072): B = 66802675474 (mod 77309411328), clock 33, endpoint 3012912956 + 3486784401 z. -/
def route713 : Chain :=
  ⟨⟨66802675474, 77309411328⟩, 33, [], 33⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66802675474 77309411328 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 113334 (mod 131072): B = 66847502098 (mod 77309411328), clock 33, endpoint 334992746 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨66847502098, 77309411328⟩, 33, [], 33⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66847502098 77309411328 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 113372 (mod 131072): B = 66869915410 (mod 77309411328), clock 33, endpoint 335105066 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨66869915410, 77309411328⟩, 33, [], 33⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66869915410 77309411328 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 113530 (mod 131072): B = 66963107602 (mod 77309411328), clock 33, endpoint 3020148713 + 3486784401 z. -/
def route716 : Chain :=
  ⟨⟨66963107602, 77309411328⟩, 33, [], 33⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66963107602 77309411328 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 113570 (mod 131072): B = 66986700562 (mod 77309411328), clock 33, endpoint 1007070932 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨66986700562, 77309411328⟩, 33, [], 33⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66986700562 77309411328 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 113789 (mod 131072): B = 67115872018 (mod 77309411328), clock 33, endpoint 112112543 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨67115872018, 77309411328⟩, 33, [], 33⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67115872018 77309411328 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 113938 (mod 131072): B = 67203755794 (mod 77309411328), clock 33, endpoint 336778040 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨67203755794, 77309411328⟩, 33, [], 33⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67203755794 77309411328 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 114015 (mod 131072): B = 67249172242 (mod 77309411328), clock 33, endpoint 112335212 + 129140163 z. -/
def route720 : Chain :=
  ⟨⟨67249172242, 77309411328⟩, 33, [], 33⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67249172242 77309411328 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 114581 (mod 131072): B = 67583012626 (mod 77309411328), clock 33, endpoint 112892870 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨67583012626, 77309411328⟩, 33, [], 33⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67583012626 77309411328 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 114666 (mod 131072): B = 67633147666 (mod 77309411328), clock 33, endpoint 338929850 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨67633147666, 77309411328⟩, 33, [], 33⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67633147666 77309411328 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 114902 (mod 131072): B = 67772346130 (mod 77309411328), clock 33, endpoint 1018882244 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨67772346130, 77309411328⟩, 33, [], 33⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67772346130 77309411328 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 115087 (mod 131072): B = 67881463570 (mod 77309411328), clock 33, endpoint 340174235 + 387420489 z. -/
def route724 : Chain :=
  ⟨⟨67881463570, 77309411328⟩, 33, [], 33⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67881463570 77309411328 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 115445 (mod 131072): B = 68092620562 (mod 77309411328), clock 33, endpoint 1023697217 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨68092620562, 77309411328⟩, 33, [], 33⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68092620562 77309411328 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 115485 (mod 131072): B = 68116213522 (mod 77309411328), clock 33, endpoint 113783546 + 129140163 z. -/
def route726 : Chain :=
  ⟨⟨68116213522, 77309411328⟩, 33, [], 33⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68116213522 77309411328 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 115527 (mod 131072): B = 68140986130 (mod 77309411328), clock 33, endpoint 341474780 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨68140986130, 77309411328⟩, 33, [], 33⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68140986130 77309411328 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 115564 (mod 131072): B = 68162809618 (mod 77309411328), clock 33, endpoint 1024752431 + 1162261467 z. -/
def route728 : Chain :=
  ⟨⟨68162809618, 77309411328⟩, 33, [], 33⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68162809618 77309411328 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 115684 (mod 131072): B = 68233588498 (mod 77309411328), clock 33, endpoint 341938838 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨68233588498, 77309411328⟩, 33, [], 33⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68233588498 77309411328 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 115746 (mod 131072): B = 68270157586 (mod 77309411328), clock 33, endpoint 3079098866 + 3486784401 z. -/
def route730 : Chain :=
  ⟨⟨68270157586, 77309411328⟩, 33, [], 33⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68270157586 77309411328 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 115768 (mod 131072): B = 68283133714 (mod 77309411328), clock 33, endpoint 114062375 + 129140163 z. -/
def route731 : Chain :=
  ⟨⟨68283133714, 77309411328⟩, 33, [], 33⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68283133714 77309411328 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 116054 (mod 131072): B = 68451823378 (mod 77309411328), clock 33, endpoint 1029097433 + 1162261467 z. -/
def route732 : Chain :=
  ⟨⟨68451823378, 77309411328⟩, 33, [], 33⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68451823378 77309411328 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 116106 (mod 131072): B = 68482494226 (mod 77309411328), clock 33, endpoint 3088675604 + 3486784401 z. -/
def route733 : Chain :=
  ⟨⟨68482494226, 77309411328⟩, 33, [], 33⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68482494226 77309411328 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 116463 (mod 131072): B = 68693061394 (mod 77309411328), clock 33, endpoint 1032724181 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨68693061394, 77309411328⟩, 33, [], 33⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68693061394 77309411328 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 116747 (mod 131072): B = 68860571410 (mod 77309411328), clock 33, endpoint 345080837 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨68860571410, 77309411328⟩, 33, [], 33⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68860571410 77309411328 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 116976 (mod 131072): B = 68995641106 (mod 77309411328), clock 33, endpoint 115252571 + 129140163 z. -/
def route736 : Chain :=
  ⟨⟨68995641106, 77309411328⟩, 33, [], 33⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68995641106 77309411328 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 117154 (mod 131072): B = 69100629778 (mod 77309411328), clock 33, endpoint 346283840 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨69100629778, 77309411328⟩, 33, [], 33⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69100629778 77309411328 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 117298 (mod 131072): B = 69185564434 (mod 77309411328), clock 33, endpoint 1040128418 + 1162261467 z. -/
def route738 : Chain :=
  ⟨⟨69185564434, 77309411328⟩, 33, [], 33⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69185564434 77309411328 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 117390 (mod 131072): B = 69239828242 (mod 77309411328), clock 33, endpoint 1040944214 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨69239828242, 77309411328⟩, 33, [], 33⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69239828242 77309411328 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 117908 (mod 131072): B = 69545357074 (mod 77309411328), clock 33, endpoint 348512501 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨69545357074, 77309411328⟩, 33, [], 33⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69545357074 77309411328 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 117991 (mod 131072): B = 69594312466 (mod 77309411328), clock 33, endpoint 348757832 + 387420489 z. -/
def route741 : Chain :=
  ⟨⟨69594312466, 77309411328⟩, 33, [], 33⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69594312466 77309411328 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 118159 (mod 131072): B = 69693402898 (mod 77309411328), clock 33, endpoint 1047763208 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨69693402898, 77309411328⟩, 33, [], 33⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69693402898 77309411328 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 118412 (mod 131072): B = 69842628370 (mod 77309411328), clock 33, endpoint 1050006647 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨69842628370, 77309411328⟩, 33, [], 33⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69842628370 77309411328 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 118490 (mod 131072): B = 69888634642 (mod 77309411328), clock 33, endpoint 9456284699 + 10460353203 z. -/
def route744 : Chain :=
  ⟨⟨69888634642, 77309411328⟩, 33, [], 33⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69888634642 77309411328 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 118539 (mod 131072): B = 69917536018 (mod 77309411328), clock 33, endpoint 116792534 + 129140163 z. -/
def route745 : Chain :=
  ⟨⟨69917536018, 77309411328⟩, 33, [], 33⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69917536018 77309411328 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 118594 (mod 131072): B = 69949976338 (mod 77309411328), clock 33, endpoint 3154861514 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨69949976338, 77309411328⟩, 33, [], 33⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69949976338 77309411328 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 118725 (mod 131072): B = 70027243282 (mod 77309411328), clock 33, endpoint 1052782130 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨70027243282, 77309411328⟩, 33, [], 33⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70027243282 77309411328 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 118727 (mod 131072): B = 70028422930 (mod 77309411328), clock 33, endpoint 116977763 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨70028422930, 77309411328⟩, 33, [], 33⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70028422930 77309411328 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 119416 (mod 131072): B = 70434811666 (mod 77309411328), clock 33, endpoint 352969823 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨70434811666, 77309411328⟩, 33, [], 33⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70434811666 77309411328 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 119519 (mod 131072): B = 70495563538 (mod 77309411328), clock 33, endpoint 117758090 + 129140163 z. -/
def route750 : Chain :=
  ⟨⟨70495563538, 77309411328⟩, 33, [], 33⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70495563538 77309411328 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 119702 (mod 131072): B = 70603501330 (mod 77309411328), clock 33, endpoint 1061445530 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨70603501330, 77309411328⟩, 33, [], 33⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70603501330 77309411328 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 119786 (mod 131072): B = 70653046546 (mod 77309411328), clock 33, endpoint 1062190388 + 1162261467 z. -/
def route752 : Chain :=
  ⟨⟨70653046546, 77309411328⟩, 33, [], 33⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70653046546 77309411328 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 119818 (mod 131072): B = 70671920914 (mod 77309411328), clock 33, endpoint 354158048 + 387420489 z. -/
def route753 : Chain :=
  ⟨⟨70671920914, 77309411328⟩, 33, [], 33⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70671920914 77309411328 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 120063 (mod 131072): B = 70816427794 (mod 77309411328), clock 33, endpoint 354882215 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨70816427794, 77309411328⟩, 33, [], 33⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70816427794 77309411328 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 120396 (mod 131072): B = 71012839186 (mod 77309411328), clock 33, endpoint 355866491 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨71012839186, 77309411328⟩, 33, [], 33⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71012839186 77309411328 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 120479 (mod 131072): B = 71061794578 (mod 77309411328), clock 33, endpoint 356111822 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨71061794578, 77309411328⟩, 33, [], 33⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71061794578 77309411328 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 120648 (mod 131072): B = 71161474834 (mod 77309411328), clock 33, endpoint 356611349 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨71161474834, 77309411328⟩, 33, [], 33⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71161474834 77309411328 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 120911 (mod 131072): B = 71316598546 (mod 77309411328), clock 33, endpoint 1072166159 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨71316598546, 77309411328⟩, 33, [], 33⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71316598546 77309411328 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 121271 (mod 131072): B = 71528935186 (mod 77309411328), clock 33, endpoint 358452803 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨71528935186, 77309411328⟩, 33, [], 33⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71528935186 77309411328 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 121479 (mod 131072): B = 71651618578 (mod 77309411328), clock 33, endpoint 119689202 + 129140163 z. -/
def route760 : Chain :=
  ⟨⟨71651618578, 77309411328⟩, 33, [], 33⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71651618578 77309411328 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 121614 (mod 131072): B = 71731244818 (mod 77309411328), clock 33, endpoint 3235199717 + 3486784401 z. -/
def route761 : Chain :=
  ⟨⟨71731244818, 77309411328⟩, 33, [], 33⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71731244818 77309411328 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 121628 (mod 131072): B = 71739502354 (mod 77309411328), clock 33, endpoint 359508017 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨71739502354, 77309411328⟩, 33, [], 33⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71739502354 77309411328 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 121646 (mod 131072): B = 71750119186 (mod 77309411328), clock 33, endpoint 1078683662 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨71750119186, 77309411328⟩, 33, [], 33⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71750119186 77309411328 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 121700 (mod 131072): B = 71781969682 (mod 77309411328), clock 33, endpoint 1079162498 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨71781969682, 77309411328⟩, 33, [], 33⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71781969682 77309411328 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 122149 (mod 131072): B = 72046800658 (mod 77309411328), clock 33, endpoint 361047980 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨72046800658, 77309411328⟩, 33, [], 33⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72046800658 77309411328 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 122155 (mod 131072): B = 72050339602 (mod 77309411328), clock 33, endpoint 1083197144 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨72050339602, 77309411328⟩, 33, [], 33⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72050339602 77309411328 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 122271 (mod 131072): B = 72118759186 (mod 77309411328), clock 33, endpoint 120469529 + 129140163 z. -/
def route767 : Chain :=
  ⟨⟨72118759186, 77309411328⟩, 33, [], 33⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72118759186 77309411328 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 122274 (mod 131072): B = 72120528658 (mod 77309411328), clock 33, endpoint 1084252358 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨72120528658, 77309411328⟩, 33, [], 33⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72120528658 77309411328 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 122306 (mod 131072): B = 72139403026 (mod 77309411328), clock 33, endpoint 361512038 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨72139403026, 77309411328⟩, 33, [], 33⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72139403026 77309411328 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 122855 (mod 131072): B = 72463216402 (mod 77309411328), clock 33, endpoint 363134765 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨72463216402, 77309411328⟩, 33, [], 33⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72463216402 77309411328 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 122949 (mod 131072): B = 72518659858 (mod 77309411328), clock 33, endpoint 121137536 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨72518659858, 77309411328⟩, 33, [], 33⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72518659858 77309411328 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 123028 (mod 131072): B = 72565255954 (mod 77309411328), clock 33, endpoint 1090938341 + 1162261467 z. -/
def route772 : Chain :=
  ⟨⟨72565255954, 77309411328⟩, 33, [], 33⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72565255954 77309411328 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 123148 (mod 131072): B = 72636034834 (mod 77309411328), clock 33, endpoint 364000808 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨72636034834, 77309411328⟩, 33, [], 33⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72636034834 77309411328 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 123232 (mod 131072): B = 72685580050 (mod 77309411328), clock 33, endpoint 121416365 + 129140163 z. -/
def route774 : Chain :=
  ⟨⟨72685580050, 77309411328⟩, 33, [], 33⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72685580050 77309411328 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 123304 (mod 131072): B = 72728047378 (mod 77309411328), clock 33, endpoint 88564244069 + 94143178827 z. -/
def route775 : Chain :=
  ⟨⟨72728047378, 77309411328⟩, 33, [], 33⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72728047378 77309411328 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 123434 (mod 131072): B = 72804724498 (mod 77309411328), clock 33, endpoint 1094538485 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨72804724498, 77309411328⟩, 33, [], 33⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72804724498 77309411328 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 123482 (mod 131072): B = 72833036050 (mod 77309411328), clock 33, endpoint 3284892353 + 3486784401 z. -/
def route777 : Chain :=
  ⟨⟨72833036050, 77309411328⟩, 33, [], 33⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72833036050 77309411328 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 123700 (mod 131072): B = 72961617682 (mod 77309411328), clock 33, endpoint 3290691602 + 3486784401 z. -/
def route778 : Chain :=
  ⟨⟨72961617682, 77309411328⟩, 33, [], 33⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72961617682 77309411328 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 123701 (mod 131072): B = 72962207506 (mod 77309411328), clock 33, endpoint 1096906070 + 1162261467 z. -/
def route779 : Chain :=
  ⟨⟨72962207506, 77309411328⟩, 33, [], 33⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72962207506 77309411328 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 123879 (mod 131072): B = 73067196178 (mod 77309411328), clock 33, endpoint 40684610 + 43046721 z. -/
def route780 : Chain :=
  ⟨⟨73067196178, 77309411328⟩, 33, [], 33⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73067196178 77309411328 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 123983 (mod 131072): B = 73128537874 (mod 77309411328), clock 33, endpoint 3298219985 + 3486784401 z. -/
def route781 : Chain :=
  ⟨⟨73128537874, 77309411328⟩, 33, [], 33⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73128537874 77309411328 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 124342 (mod 131072): B = 73340284690 (mod 77309411328), clock 33, endpoint 367530014 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨73340284690, 77309411328⟩, 33, [], 33⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73340284690 77309411328 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 124380 (mod 131072): B = 73362698002 (mod 77309411328), clock 33, endpoint 367642334 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨73362698002, 77309411328⟩, 33, [], 33⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73362698002 77309411328 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 124476 (mod 131072): B = 73419321106 (mod 77309411328), clock 33, endpoint 122642030 + 129140163 z. -/
def route784 : Chain :=
  ⟨⟨73419321106, 77309411328⟩, 33, [], 33⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73419321106 77309411328 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 124498 (mod 131072): B = 73432297234 (mod 77309411328), clock 33, endpoint 1103973347 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨73432297234, 77309411328⟩, 33, [], 33⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73432297234 77309411328 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 124568 (mod 131072): B = 73473584914 (mod 77309411328), clock 33, endpoint 368198021 + 387420489 z. -/
def route786 : Chain :=
  ⟨⟨73473584914, 77309411328⟩, 33, [], 33⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73473584914 77309411328 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 124586 (mod 131072): B = 73484201746 (mod 77309411328), clock 33, endpoint 1104753674 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨73484201746, 77309411328⟩, 33, [], 33⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73484201746 77309411328 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 124605 (mod 131072): B = 73495408402 (mod 77309411328), clock 33, endpoint 9944299388 + 10460353203 z. -/
def route788 : Chain :=
  ⟨⟨73495408402, 77309411328⟩, 33, [], 33⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73495408402 77309411328 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 124675 (mod 131072): B = 73536696082 (mod 77309411328), clock 33, endpoint 40946033 + 43046721 z. -/
def route789 : Chain :=
  ⟨⟨73536696082, 77309411328⟩, 33, [], 33⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73536696082 77309411328 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 124718 (mod 131072): B = 73562058514 (mod 77309411328), clock 33, endpoint 3317772494 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨73562058514, 77309411328⟩, 33, [], 33⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73562058514 77309411328 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 124759 (mod 131072): B = 73586241298 (mod 77309411328), clock 33, endpoint 122920859 + 129140163 z. -/
def route791 : Chain :=
  ⟨⟨73586241298, 77309411328⟩, 33, [], 33⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73586241298 77309411328 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 125003 (mod 131072): B = 73730158354 (mod 77309411328), clock 33, endpoint 369483788 + 387420489 z. -/
def route792 : Chain :=
  ⟨⟨73730158354, 77309411328⟩, 33, [], 33⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73730158354 77309411328 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 125170 (mod 131072): B = 73828658962 (mod 77309411328), clock 33, endpoint 29968169582 + 31381059609 z. -/
def route793 : Chain :=
  ⟨⟨73828658962, 77309411328⟩, 33, [], 33⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73828658962 77309411328 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 125183 (mod 131072): B = 73836326674 (mod 77309411328), clock 33, endpoint 1110047483 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨73836326674, 77309411328⟩, 33, [], 33⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73836326674 77309411328 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 125229 (mod 131072): B = 73863458578 (mod 77309411328), clock 33, endpoint 370151795 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨73863458578, 77309411328⟩, 33, [], 33⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73863458578 77309411328 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 125258 (mod 131072): B = 73880563474 (mod 77309411328), clock 33, endpoint 3332137601 + 3486784401 z. -/
def route796 : Chain :=
  ⟨⟨73880563474, 77309411328⟩, 33, [], 33⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73880563474 77309411328 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 125360 (mod 131072): B = 73940725522 (mod 77309411328), clock 33, endpoint 370539002 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨73940725522, 77309411328⟩, 33, [], 33⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73940725522 77309411328 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 125372 (mod 131072): B = 73947803410 (mod 77309411328), clock 33, endpoint 370574471 + 387420489 z. -/
def route798 : Chain :=
  ⟨⟨73947803410, 77309411328⟩, 33, [], 33⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73947803410 77309411328 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 125437 (mod 131072): B = 73986141970 (mod 77309411328), clock 33, endpoint 123588866 + 129140163 z. -/
def route799 : Chain :=
  ⟨⟨73986141970, 77309411328⟩, 33, [], 33⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73986141970 77309411328 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 125774 (mod 131072): B = 74184912658 (mod 77309411328), clock 33, endpoint 371762696 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨74184912658, 77309411328⟩, 33, [], 33⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74184912658 77309411328 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 125869 (mod 131072): B = 74240945938 (mod 77309411328), clock 33, endpoint 372043496 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨74240945938, 77309411328⟩, 33, [], 33⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74240945938 77309411328 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 125922 (mod 131072): B = 74272206610 (mod 77309411328), clock 33, endpoint 1116600455 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨74272206610, 77309411328⟩, 33, [], 33⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74272206610 77309411328 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 126135 (mod 131072): B = 74397839122 (mod 77309411328), clock 33, endpoint 372829736 + 387420489 z. -/
def route803 : Chain :=
  ⟨⟨74397839122, 77309411328⟩, 33, [], 33⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74397839122 77309411328 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 126635 (mod 131072): B = 74692751122 (mod 77309411328), clock 33, endpoint 374307626 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨74692751122, 77309411328⟩, 33, [], 33⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74692751122 77309411328 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 126871 (mod 131072): B = 74831949586 (mod 77309411328), clock 33, endpoint 125001731 + 129140163 z. -/
def route805 : Chain :=
  ⟨⟨74831949586, 77309411328⟩, 33, [], 33⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74831949586 77309411328 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 126998 (mod 131072): B = 74906857234 (mod 77309411328), clock 33, endpoint 3378425174 + 3486784401 z. -/
def route806 : Chain :=
  ⟨⟨74906857234, 77309411328⟩, 33, [], 33⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74906857234 77309411328 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 127074 (mod 131072): B = 74951683858 (mod 77309411328), clock 33, endpoint 1126815644 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨74951683858, 77309411328⟩, 33, [], 33⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74951683858 77309411328 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 127159 (mod 131072): B = 75001818898 (mod 77309411328), clock 33, endpoint 41761829 + 43046721 z. -/
def route808 : Chain :=
  ⟨⟨75001818898, 77309411328⟩, 33, [], 33⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75001818898 77309411328 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 127339 (mod 131072): B = 75107987218 (mod 77309411328), clock 33, endpoint 376388498 + 387420489 z. -/
def route809 : Chain :=
  ⟨⟨75107987218, 77309411328⟩, 33, [], 33⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75107987218 77309411328 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 127354 (mod 131072): B = 75116834578 (mod 77309411328), clock 33, endpoint 3387895505 + 3486784401 z. -/
def route810 : Chain :=
  ⟨⟨75116834578, 77309411328⟩, 33, [], 33⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75116834578 77309411328 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 127403 (mod 131072): B = 75145735954 (mod 77309411328), clock 33, endpoint 1129733003 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨75145735954, 77309411328⟩, 33, [], 33⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75145735954 77309411328 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 127661 (mod 131072): B = 75297910546 (mod 77309411328), clock 33, endpoint 125780087 + 129140163 z. -/
def route812 : Chain :=
  ⟨⟨75297910546, 77309411328⟩, 33, [], 33⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75297910546 77309411328 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 127717 (mod 131072): B = 75330940690 (mod 77309411328), clock 33, endpoint 377505785 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨75330940690, 77309411328⟩, 33, [], 33⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75330940690 77309411328 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 127746 (mod 131072): B = 75348045586 (mod 77309411328), clock 33, endpoint 3398323511 + 3486784401 z. -/
def route814 : Chain :=
  ⟨⟨75348045586, 77309411328⟩, 33, [], 33⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75348045586 77309411328 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 127943 (mod 131072): B = 75464240914 (mod 77309411328), clock 33, endpoint 378173792 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨75464240914, 77309411328⟩, 33, [], 33⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75464240914 77309411328 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 128208 (mod 131072): B = 75620544274 (mod 77309411328), clock 33, endpoint 126319025 + 129140163 z. -/
def route816 : Chain :=
  ⟨⟨75620544274, 77309411328⟩, 33, [], 33⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75620544274 77309411328 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 128846 (mod 131072): B = 75996851986 (mod 77309411328), clock 33, endpoint 1142528591 + 1162261467 z. -/
def route817 : Chain :=
  ⟨⟨75996851986, 77309411328⟩, 33, [], 33⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75996851986 77309411328 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 129076 (mod 131072): B = 76132511506 (mod 77309411328), clock 33, endpoint 1144568081 + 1162261467 z. -/
def route818 : Chain :=
  ⟨⟨76132511506, 77309411328⟩, 33, [], 33⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76132511506 77309411328 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 129104 (mod 131072): B = 76149026578 (mod 77309411328), clock 33, endpoint 381605456 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨76149026578, 77309411328⟩, 33, [], 33⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76149026578 77309411328 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 129164 (mod 131072): B = 76184416018 (mod 77309411328), clock 33, endpoint 1145348408 + 1162261467 z. -/
def route820 : Chain :=
  ⟨⟨76184416018, 77309411328⟩, 33, [], 33⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76184416018 77309411328 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 129375 (mod 131072): B = 76308868882 (mod 77309411328), clock 33, endpoint 382406474 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨76308868882, 77309411328⟩, 33, [], 33⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76308868882 77309411328 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 129735 (mod 131072): B = 76521205522 (mod 77309411328), clock 33, endpoint 127823519 + 129140163 z. -/
def route822 : Chain :=
  ⟨⟨76521205522, 77309411328⟩, 33, [], 33⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76521205522 77309411328 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 129738 (mod 131072): B = 76522974994 (mod 77309411328), clock 33, endpoint 1150438268 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨76522974994, 77309411328⟩, 33, [], 33⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76522974994 77309411328 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 129751 (mod 131072): B = 76530642706 (mod 77309411328), clock 33, endpoint 3451660634 + 3486784401 z. -/
def route824 : Chain :=
  ⟨⟨76530642706, 77309411328⟩, 33, [], 33⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76530642706 77309411328 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 130348 (mod 131072): B = 76882767634 (mod 77309411328), clock 33, endpoint 385282451 + 387420489 z. -/
def route825 : Chain :=
  ⟨⟨76882767634, 77309411328⟩, 33, [], 33⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76882767634 77309411328 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 130354 (mod 131072): B = 76886306578 (mod 77309411328), clock 33, endpoint 1155900557 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨76886306578, 77309411328⟩, 33, [], 33⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76886306578 77309411328 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 130542 (mod 131072): B = 76997193490 (mod 77309411328), clock 33, endpoint 10418108564 + 10460353203 z. -/
def route827 : Chain :=
  ⟨⟨76997193490, 77309411328⟩, 33, [], 33⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76997193490 77309411328 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 130674 (mod 131072): B = 77075050258 (mod 77309411328), clock 33, endpoint 3476214326 + 3486784401 z. -/
def route828 : Chain :=
  ⟨⟨77075050258, 77309411328⟩, 33, [], 33⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77075050258 77309411328 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 130810 (mod 131072): B = 77155266322 (mod 77309411328), clock 33, endpoint 1159944068 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨77155266322, 77309411328⟩, 33, [], 33⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77155266322 77309411328 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 130845 (mod 131072): B = 77175910162 (mod 77309411328), clock 33, endpoint 386751476 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨77175910162, 77309411328⟩, 33, [], 33⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77175910162 77309411328 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 130932 (mod 131072): B = 77227224850 (mod 77309411328), clock 33, endpoint 3483077654 + 3486784401 z. -/
def route831 : Chain :=
  ⟨⟨77227224850, 77309411328⟩, 33, [], 33⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77227224850 77309411328 :=
  path (face J) hinv route831 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Depth17
