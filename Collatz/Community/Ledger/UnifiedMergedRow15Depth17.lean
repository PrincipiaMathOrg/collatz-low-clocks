import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15) depth 17: 549 merged classes

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow15Depth16 n-2281515d92 and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 117, 620, 808, 1309, 1589, 1792, 1813, 2292, 2345, 3421, 3536, 3605, 3797, 3901, 3960, 3965, 4293, 4540, 4765, 4867, 4876, 5041, 5116, 5152, 5256, 5965, 6448, 6565, 7501, 7604, 7793, 8565, 8773, 8848, 8919, 8936, 9089, 9141, 9381, 10393, 10556, 10760, 11852, 12669, 12764, 12852, 12972, 13289, 13451, 13512, 13872, 13912, 14045, 14069, 14096, 14644, 15500, 15888, 15939, 16360, 16577, 16589, 16776, 17132, 17185, 17948, 18509, 18741, 18800, 18825, 18888, 18917, 19605, 19881, 20812, 20867, 20868, 20917, 20961, 21236, 21288, 21404, 21428, 21667, 21717, 21925, 22112, 22296, 22480, 22672, 22848, 23052, 23072, 23189, 23229, 23300, 24396, 24544, 24669, 25003, 25020, 25381, 25421, 25604, 26085, 26272, 26679, 26693, 26848, 26901, 27292, 27329, 27332, 27516, 29431, 29816, 29895, 30300, 30340, 30797, 31240, 31308, 31584, 32217, 32308, 32364, 32772, 32925, 33101, 33108, 33329, 33387, 33552, 33600, 33793, 34016, 34445, 34668, 35477, 35727, 35755, 36069, 36400, 36469, 36684, 37045, 37781, 38888, 39156, 39468, 40065, 40088, 40400, 40481, 40645, 41781, 41816, 41904, 42220, 42400, 42652, 42756, 42840, 43644, 43725, 43785, 44000, 44213, 44392, 44417, 44656, 45309, 45441, 45592, 45829, 46212, 46269, 46396, 46812, 47133, 47144, 47456, 47612, 47621, 48189, 48227, 48421, 48428, 48773, 48861, 49155, 49612, 50021, 50233, 50381, 50657, 51508, 51716, 51820, 52120, 52369, 52417, 52597, 52616, 52733, 52752, 52960, 53368, 53855, 53996, 54077, 54967, 55265, 55284, 55337, 55856, 56024, 56128, 56268, 56528, 56565, 56952, 57345, 57809, 57920, 58283, 58344, 59608, 60075, 60477, 61541, 62044, 62072, 62104, 62949, 63157, 63320, 64193, 64348, 64897, 64940, 64949, 65276, 65501, 65925, 66445, 66503, 66520, 66941, 66973, 67749, 67764, 68395, 68556, 68620, 68675, 68761, 68788, 69008, 69027, 69148, 69360, 69636, 69680, 69699, 70032, 70124, 70173, 70469, 70860, 70880, 71301, 71567, 71848, 71880, 71900, 72168, 72389, 72451, 73093, 73671, 74007, 74229, 74300, 74413, 74804, 74860, 75473, 75529, 75584, 75632, 76048, 76064, 76321, 76497, 76551, 76793, 76824, 77000, 77292, 77721, 77739, 77789, 77833, 78101, 78108, 78120, 78256, 78541, 78797, 79207, 79447, 79984, 80061, 80172, 80189, 80468, 80520, 80744, 81008, 81077, 81093, 81500, 81852, 82472, 82513, 82883, 82909, 83188, 83452, 83496, 83645, 83676, 83756, 83773, 84432, 84980, 85745, 86224, 86245, 87061, 87073, 87081, 87156, 87448, 87489, 88072, 88345, 88400, 88472, 89176, 89264, 89268, 89385, 89588, 89644, 90179, 90512, 90757, 90789, 90832, 90853, 91052, 91752, 91909, 92405, 92576, 92615, 92709, 92801, 92912, 93117, 93637, 93820, 93825, 94204, 94252, 94620, 94784, 94985, 95400, 95448, 95897, 95933, 96044, 96236, 96553, 96692, 96939, 96977, 97111, 97381, 97797, 97936, 98028, 98135, 98189, 98317, 98560, 98597, 98613, 98757, 99804, 100376, 100464, 100780, 101117, 101607, 101773, 102045, 102773, 102909, 102952, 103157, 103293, 103683, 103960, 103965, 104151, 104197, 104540, 104997, 105779, 106157, 106417, 106537, 106972, 107383, 107549, 107808, 107845, 107883, 107928, 108477, 108601, 108757, 108893, 109080, 109601, 109741, 109852, 109955, 109957, 110112, 110427, 110535, 110644, 111393, 111888, 111933, 112816, 113083, 113436, 113493, 114061, 114156, 114305, 114552, 115125, 115304, 115497, 115925, 115941, 116016, 116732, 117021, 117040, 117280, 117664, 117976, 118025, 118080, 118353, 118504, 118615, 118805, 118908, 118916, 118933, 119220, 119324, 119340, 119528, 119837, 120133, 120140, 120152, 120160, 120235, 120464, 120732, 120901, 120992, 121257, 121396, 122029, 122236, 122389, 122612, 122628, 122640, 122667, 122723, 122796, 122996, 123293, 123856, 123872, 123932, 124240, 124333, 124489, 124504, 124581, 124709, 124829, 125285, 125528, 125685, 125724, 125916, 126988, 127235, 127264, 127493, 127708, 127861, 128055, 128165, 128256, 128277, 128293, 128368, 128456, 128684, 129057, 129181, 129392, 129440, 129480, 129533, 129656, 130061, 130108, 130357, 130460, 130684, 130819, 130856 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 38, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 549/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from
mali's largest paid row-15 class `n = 2 (mod 4)` (further
depth-17 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow15Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 117 (mod 131072): B = 2214883090 (mod 2473901162496), clock 38, endpoint 1040573 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨2214883090, 2473901162496⟩, 38, [], 38⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2214883090 2473901162496 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 620 (mod 131072): B = 11708690194 (mod 2473901162496), clock 38, endpoint 49507652 + 10460353203 z. -/
def route1 : Chain :=
  ⟨⟨11708690194, 2473901162496⟩, 38, [], 38⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11708690194 2473901162496 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 808 (mod 131072): B = 15257071378 (mod 2473901162496), clock 38, endpoint 21503738 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨15257071378, 2473901162496⟩, 38, [], 38⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15257071378 2473901162496 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1309 (mod 131072): B = 24713129746 (mod 2473901162496), clock 38, endpoint 104494097 + 10460353203 z. -/
def route3 : Chain :=
  ⟨⟨24713129746, 2473901162496⟩, 38, [], 38⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24713129746 2473901162496 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1589 (mod 131072): B = 29997952786 (mod 2473901162496), clock 38, endpoint 42279941 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨29997952786, 2473901162496⟩, 38, [], 38⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29997952786 2473901162496 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1792 (mod 131072): B = 33829449490 (mod 2473901162496), clock 38, endpoint 143040473 + 10460353203 z. -/
def route5 : Chain :=
  ⟨⟨33829449490, 2473901162496⟩, 38, [], 38⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33829449490 2473901162496 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1813 (mod 131072): B = 34225811218 (mod 2473901162496), clock 38, endpoint 1302447620 + 94143178827 z. -/
def route6 : Chain :=
  ⟨⟨34225811218, 2473901162496⟩, 38, [], 38⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34225811218 2473901162496 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2292 (mod 131072): B = 43266633490 (mod 2473901162496), clock 38, endpoint 60981185 + 3486784401 z. -/
def route7 : Chain :=
  ⟨⟨43266633490, 2473901162496⟩, 38, [], 38⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43266633490 2473901162496 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2345 (mod 131072): B = 44266974994 (mod 2473901162496), clock 38, endpoint 187173281 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨44266974994, 2473901162496⟩, 38, [], 38⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44266974994 2473901162496 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3421 (mod 131072): B = 64575794962 (mod 2473901162496), clock 38, endpoint 819134129 + 31381059609 z. -/
def route9 : Chain :=
  ⟨⟨64575794962, 2473901162496⟩, 38, [], 38⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64575794962 2473901162496 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3536 (mod 131072): B = 66746347282 (mod 2473901162496), clock 38, endpoint 94074140 + 3486784401 z. -/
def route10 : Chain :=
  ⟨⟨66746347282, 2473901162496⟩, 38, [], 38⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66746347282 2473901162496 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3605 (mod 131072): B = 68048678674 (mod 2473901162496), clock 38, endpoint 863187131 + 31381059609 z. -/
def route11 : Chain :=
  ⟨⟨68048678674, 2473901162496⟩, 38, [], 38⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68048678674 2473901162496 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3797 (mod 131072): B = 71672557330 (mod 2473901162496), clock 38, endpoint 303051827 + 10460353203 z. -/
def route12 : Chain :=
  ⟨⟨71672557330, 2473901162496⟩, 38, [], 38⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71672557330 2473901162496 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3901 (mod 131072): B = 73635491602 (mod 2473901162496), clock 38, endpoint 934055003 + 31381059609 z. -/
def route13 : Chain :=
  ⟨⟨73635491602, 2473901162496⟩, 38, [], 38⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73635491602 2473901162496 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3960 (mod 131072): B = 74749079314 (mod 2473901162496), clock 38, endpoint 35117804 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨74749079314, 2473901162496⟩, 38, [], 38⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74749079314 2473901162496 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3965 (mod 131072): B = 74843451154 (mod 2473901162496), clock 38, endpoint 316459262 + 10460353203 z. -/
def route15 : Chain :=
  ⟨⟨74843451154, 2473901162496⟩, 38, [], 38⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74843451154 2473901162496 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4293 (mod 131072): B = 81034243858 (mod 2473901162496), clock 38, endpoint 1027907048 + 31381059609 z. -/
def route16 : Chain :=
  ⟨⟨81034243858, 2473901162496⟩, 38, [], 38⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81034243858 2473901162496 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4540 (mod 131072): B = 85696212754 (mod 2473901162496), clock 38, endpoint 120782603 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨85696212754, 2473901162496⟩, 38, [], 38⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85696212754 2473901162496 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4765 (mod 131072): B = 89942945554 (mod 2473901162496), clock 38, endpoint 380304191 + 10460353203 z. -/
def route18 : Chain :=
  ⟨⟨89942945554, 2473901162496⟩, 38, [], 38⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89942945554 2473901162496 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4867 (mod 131072): B = 91868131090 (mod 2473901162496), clock 38, endpoint 43160492 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨91868131090, 2473901162496⟩, 38, [], 38⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91868131090 2473901162496 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4876 (mod 131072): B = 92038000402 (mod 2473901162496), clock 38, endpoint 389162675 + 10460353203 z. -/
def route20 : Chain :=
  ⟨⟨92038000402, 2473901162496⟩, 38, [], 38⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92038000402 2473901162496 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5041 (mod 131072): B = 95152271122 (mod 2473901162496), clock 38, endpoint 402330692 + 10460353203 z. -/
def route21 : Chain :=
  ⟨⟨95152271122, 2473901162496⟩, 38, [], 38⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95152271122 2473901162496 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5116 (mod 131072): B = 96567848722 (mod 2473901162496), clock 38, endpoint 45368462 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨96567848722, 2473901162496⟩, 38, [], 38⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96567848722 2473901162496 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5152 (mod 131072): B = 97247325970 (mod 2473901162496), clock 38, endpoint 411189176 + 10460353203 z. -/
def route23 : Chain :=
  ⟨⟨97247325970, 2473901162496⟩, 38, [], 38⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97247325970 2473901162496 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5256 (mod 131072): B = 99210260242 (mod 2473901162496), clock 38, endpoint 11326203452 + 282429536481 z. -/
def route24 : Chain :=
  ⟨⟨99210260242, 2473901162496⟩, 38, [], 38⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99210260242 2473901162496 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5965 (mod 131072): B = 112592187154 (mod 2473901162496), clock 38, endpoint 1428214754 + 31381059609 z. -/
def route25 : Chain :=
  ⟨⟨112592187154, 2473901162496⟩, 38, [], 38⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112592187154 2473901162496 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6448 (mod 131072): B = 121708506898 (mod 2473901162496), clock 38, endpoint 57179774 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨121708506898, 2473901162496⟩, 38, [], 38⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121708506898 2473901162496 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6565 (mod 131072): B = 123916807954 (mod 2473901162496), clock 38, endpoint 174651761 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨123916807954, 2473901162496⟩, 38, [], 38⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123916807954 2473901162496 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7501 (mod 131072): B = 141583216402 (mod 2473901162496), clock 38, endpoint 1795961546 + 31381059609 z. -/
def route28 : Chain :=
  ⟨⟨141583216402, 2473901162496⟩, 38, [], 38⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141583216402 2473901162496 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7604 (mod 131072): B = 143527276306 (mod 2473901162496), clock 38, endpoint 67430432 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨143527276306, 2473901162496⟩, 38, [], 38⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143527276306 2473901162496 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7793 (mod 131072): B = 147094531858 (mod 2473901162496), clock 38, endpoint 621957248 + 10460353203 z. -/
def route30 : Chain :=
  ⟨⟨147094531858, 2473901162496⟩, 38, [], 38⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147094531858 2473901162496 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 8565 (mod 131072): B = 161665543954 (mod 2473901162496), clock 38, endpoint 683567606 + 10460353203 z. -/
def route31 : Chain :=
  ⟨⟨161665543954, 2473901162496⟩, 38, [], 38⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161665543954 2473901162496 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 8773 (mod 131072): B = 165591412498 (mod 2473901162496), clock 38, endpoint 700167287 + 10460353203 z. -/
def route32 : Chain :=
  ⟨⟨165591412498, 2473901162496⟩, 38, [], 38⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165591412498 2473901162496 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8848 (mod 131072): B = 167006990098 (mod 2473901162496), clock 38, endpoint 78461417 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨167006990098, 2473901162496⟩, 38, [], 38⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167006990098 2473901162496 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8919 (mod 131072): B = 168347070226 (mod 2473901162496), clock 38, endpoint 237272996 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨168347070226, 2473901162496⟩, 38, [], 38⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168347070226 2473901162496 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8936 (mod 131072): B = 168667934482 (mod 2473901162496), clock 38, endpoint 79241744 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨168667934482, 2473901162496⟩, 38, [], 38⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168667934482 2473901162496 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 9089 (mod 131072): B = 171555712786 (mod 2473901162496), clock 38, endpoint 80598449 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨171555712786, 2473901162496⟩, 38, [], 38⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 171555712786 2473901162496 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9141 (mod 131072): B = 172537179922 (mod 2473901162496), clock 38, endpoint 243178652 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨172537179922, 2473901162496⟩, 38, [], 38⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172537179922 2473901162496 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 9381 (mod 131072): B = 177067028242 (mod 2473901162496), clock 38, endpoint 2246068298 + 31381059609 z. -/
def route38 : Chain :=
  ⟨⟨177067028242, 2473901162496⟩, 38, [], 38⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177067028242 2473901162496 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 10393 (mod 131072): B = 196167888658 (mod 2473901162496), clock 38, endpoint 829453268 + 10460353203 z. -/
def route39 : Chain :=
  ⟨⟨196167888658, 2473901162496⟩, 38, [], 38⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196167888658 2473901162496 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 10556 (mod 131072): B = 199244410642 (mod 2473901162496), clock 38, endpoint 280820558 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨199244410642, 2473901162496⟩, 38, [], 38⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199244410642 2473901162496 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 10760 (mod 131072): B = 203094781714 (mod 2473901162496), clock 38, endpoint 286247378 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨203094781714, 2473901162496⟩, 38, [], 38⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203094781714 2473901162496 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 11852 (mod 131072): B = 223705591570 (mod 2473901162496), clock 38, endpoint 2837671373 + 31381059609 z. -/
def route42 : Chain :=
  ⟨⟨223705591570, 2473901162496⟩, 38, [], 38⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223705591570 2473901162496 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 12669 (mod 131072): B = 239125950226 (mod 2473901162496), clock 38, endpoint 3033276275 + 31381059609 z. -/
def route43 : Chain :=
  ⟨⟨239125950226, 2473901162496⟩, 38, [], 38⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239125950226 2473901162496 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 12764 (mod 131072): B = 240919015186 (mod 2473901162496), clock 38, endpoint 1018673678 + 10460353203 z. -/
def route44 : Chain :=
  ⟨⟨240919015186, 2473901162496⟩, 38, [], 38⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240919015186 2473901162496 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 12852 (mod 131072): B = 242579959570 (mod 2473901162496), clock 38, endpoint 1025696621 + 10460353203 z. -/
def route45 : Chain :=
  ⟨⟨242579959570, 2473901162496⟩, 38, [], 38⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242579959570 2473901162496 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 12972 (mod 131072): B = 244844883730 (mod 2473901162496), clock 38, endpoint 1035273359 + 10460353203 z. -/
def route46 : Chain :=
  ⟨⟨244844883730, 2473901162496⟩, 38, [], 38⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244844883730 2473901162496 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 13289 (mod 131072): B = 250828058386 (mod 2473901162496), clock 38, endpoint 353523971 + 3486784401 z. -/
def route47 : Chain :=
  ⟨⟨250828058386, 2473901162496⟩, 38, [], 38⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250828058386 2473901162496 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 13451 (mod 131072): B = 253885706002 (mod 2473901162496), clock 38, endpoint 357833504 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨253885706002, 2473901162496⟩, 38, [], 38⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253885706002 2473901162496 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 13512 (mod 131072): B = 255037042450 (mod 2473901162496), clock 38, endpoint 359456231 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨255037042450, 2473901162496⟩, 38, [], 38⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255037042450 2473901162496 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 13872 (mod 131072): B = 261831814930 (mod 2473901162496), clock 38, endpoint 369032969 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨261831814930, 2473901162496⟩, 38, [], 38⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261831814930 2473901162496 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 13912 (mod 131072): B = 262586789650 (mod 2473901162496), clock 38, endpoint 123365684 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨262586789650, 2473901162496⟩, 38, [], 38⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262586789650 2473901162496 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 14045 (mod 131072): B = 265097080594 (mod 2473901162496), clock 38, endpoint 3362716109 + 31381059609 z. -/
def route52 : Chain :=
  ⟨⟨265097080594, 2473901162496⟩, 38, [], 38⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265097080594 2473901162496 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 14069 (mod 131072): B = 265550065426 (mod 2473901162496), clock 38, endpoint 124757858 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨265550065426, 2473901162496⟩, 38, [], 38⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265550065426 2473901162496 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 14096 (mod 131072): B = 266059673362 (mod 2473901162496), clock 38, endpoint 1124975486 + 10460353203 z. -/
def route54 : Chain :=
  ⟨⟨266059673362, 2473901162496⟩, 38, [], 38⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266059673362 2473901162496 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 14644 (mod 131072): B = 276402827026 (mod 2473901162496), clock 38, endpoint 389569754 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨276402827026, 2473901162496⟩, 38, [], 38⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276402827026 2473901162496 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 15500 (mod 131072): B = 292559286034 (mod 2473901162496), clock 38, endpoint 1237023335 + 10460353203 z. -/
def route56 : Chain :=
  ⟨⟨292559286034, 2473901162496⟩, 38, [], 38⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292559286034 2473901162496 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 15888 (mod 131072): B = 299882540818 (mod 2473901162496), clock 38, endpoint 422662709 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨299882540818, 2473901162496⟩, 38, [], 38⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 299882540818 2473901162496 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 15939 (mod 131072): B = 300845133586 (mod 2473901162496), clock 38, endpoint 424019414 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨300845133586, 2473901162496⟩, 38, [], 38⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300845133586 2473901162496 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 16360 (mod 131072): B = 308791242514 (mod 2473901162496), clock 38, endpoint 435218879 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨308791242514, 2473901162496⟩, 38, [], 38⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308791242514 2473901162496 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 16577 (mod 131072): B = 312886980370 (mod 2473901162496), clock 38, endpoint 440991524 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨312886980370, 2473901162496⟩, 38, [], 38⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312886980370 2473901162496 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 16589 (mod 131072): B = 313113472786 (mod 2473901162496), clock 38, endpoint 3971796734 + 31381059609 z. -/
def route61 : Chain :=
  ⟨⟨313113472786, 2473901162496⟩, 38, [], 38⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313113472786 2473901162496 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 16776 (mod 131072): B = 316642979602 (mod 2473901162496), clock 38, endpoint 446285333 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨316642979602, 2473901162496⟩, 38, [], 38⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 316642979602 2473901162496 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 17132 (mod 131072): B = 323362254610 (mod 2473901162496), clock 38, endpoint 455755664 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨323362254610, 2473901162496⟩, 38, [], 38⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323362254610 2473901162496 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 17185 (mod 131072): B = 324362596114 (mod 2473901162496), clock 38, endpoint 1371496718 + 10460353203 z. -/
def route64 : Chain :=
  ⟨⟨324362596114, 2473901162496⟩, 38, [], 38⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324362596114 2473901162496 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 17948 (mod 131072): B = 338763738898 (mod 2473901162496), clock 38, endpoint 1432388819 + 10460353203 z. -/
def route65 : Chain :=
  ⟨⟨338763738898, 2473901162496⟩, 38, [], 38⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338763738898 2473901162496 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 18509 (mod 131072): B = 349352259346 (mod 2473901162496), clock 38, endpoint 1477160075 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨349352259346, 2473901162496⟩, 38, [], 38⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349352259346 2473901162496 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 18741 (mod 131072): B = 353731112722 (mod 2473901162496), clock 38, endpoint 4487025314 + 31381059609 z. -/
def route67 : Chain :=
  ⟨⟨353731112722, 2473901162496⟩, 38, [], 38⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353731112722 2473901162496 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 18800 (mod 131072): B = 354844700434 (mod 2473901162496), clock 38, endpoint 166709297 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨354844700434, 2473901162496⟩, 38, [], 38⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 354844700434 2473901162496 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 18825 (mod 131072): B = 355316559634 (mod 2473901162496), clock 38, endpoint 1502378822 + 10460353203 z. -/
def route69 : Chain :=
  ⟨⟨355316559634, 2473901162496⟩, 38, [], 38⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355316559634 2473901162496 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 18888 (mod 131072): B = 356505644818 (mod 2473901162496), clock 38, endpoint 167489624 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨356505644818, 2473901162496⟩, 38, [], 38⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 356505644818 2473901162496 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 18917 (mod 131072): B = 357053001490 (mod 2473901162496), clock 38, endpoint 503240330 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨357053001490, 2473901162496⟩, 38, [], 38⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357053001490 2473901162496 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 19605 (mod 131072): B = 370038566674 (mod 2473901162496), clock 38, endpoint 1564627628 + 10460353203 z. -/
def route72 : Chain :=
  ⟨⟨370038566674, 2473901162496⟩, 38, [], 38⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 370038566674 2473901162496 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 19881 (mod 131072): B = 375247892242 (mod 2473901162496), clock 38, endpoint 1586654129 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨375247892242, 2473901162496⟩, 38, [], 38⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375247892242 2473901162496 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 20812 (mod 131072): B = 392819928850 (mod 2473901162496), clock 38, endpoint 1660953665 + 10460353203 z. -/
def route74 : Chain :=
  ⟨⟨392819928850, 2473901162496⟩, 38, [], 38⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392819928850 2473901162496 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 20867 (mod 131072): B = 393858019090 (mod 2473901162496), clock 38, endpoint 185038112 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨393858019090, 2473901162496⟩, 38, [], 38⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393858019090 2473901162496 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 20868 (mod 131072): B = 393876893458 (mod 2473901162496), clock 38, endpoint 1665422810 + 10460353203 z. -/
def route76 : Chain :=
  ⟨⟨393876893458, 2473901162496⟩, 38, [], 38⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 393876893458 2473901162496 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 20917 (mod 131072): B = 394801737490 (mod 2473901162496), clock 38, endpoint 1669333313 + 10460353203 z. -/
def route77 : Chain :=
  ⟨⟨394801737490, 2473901162496⟩, 38, [], 38⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394801737490 2473901162496 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 20961 (mod 131072): B = 395632209682 (mod 2473901162496), clock 38, endpoint 557614928 + 3486784401 z. -/
def route78 : Chain :=
  ⟨⟨395632209682, 2473901162496⟩, 38, [], 38⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 395632209682 2473901162496 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 21236 (mod 131072): B = 400822660882 (mod 2473901162496), clock 38, endpoint 1694791478 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨400822660882, 2473901162496⟩, 38, [], 38⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400822660882 2473901162496 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 21288 (mod 131072): B = 401804128018 (mod 2473901162496), clock 38, endpoint 188771267 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨401804128018, 2473901162496⟩, 38, [], 38⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 401804128018 2473901162496 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 21404 (mod 131072): B = 403993554706 (mod 2473901162496), clock 38, endpoint 1708198913 + 10460353203 z. -/
def route81 : Chain :=
  ⟨⟨403993554706, 2473901162496⟩, 38, [], 38⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403993554706 2473901162496 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 21428 (mod 131072): B = 404446539538 (mod 2473901162496), clock 38, endpoint 5130342785 + 31381059609 z. -/
def route82 : Chain :=
  ⟨⟨404446539538, 2473901162496⟩, 38, [], 38⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 404446539538 2473901162496 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 21667 (mod 131072): B = 408957513490 (mod 2473901162496), clock 38, endpoint 192131993 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨408957513490, 2473901162496⟩, 38, [], 38⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408957513490 2473901162496 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 21717 (mod 131072): B = 409901231890 (mod 2473901162496), clock 38, endpoint 1733178242 + 10460353203 z. -/
def route84 : Chain :=
  ⟨⟨409901231890, 2473901162496⟩, 38, [], 38⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409901231890 2473901162496 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 21925 (mod 131072): B = 413827100434 (mod 2473901162496), clock 38, endpoint 1749777923 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨413827100434, 2473901162496⟩, 38, [], 38⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 413827100434 2473901162496 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 22112 (mod 131072): B = 417356607250 (mod 2473901162496), clock 38, endpoint 1764701675 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨417356607250, 2473901162496⟩, 38, [], 38⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 417356607250 2473901162496 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 22296 (mod 131072): B = 420829490962 (mod 2473901162496), clock 38, endpoint 65903186 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨420829490962, 2473901162496⟩, 38, [], 38⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420829490962 2473901162496 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 22480 (mod 131072): B = 424302374674 (mod 2473901162496), clock 38, endpoint 1794070343 + 10460353203 z. -/
def route88 : Chain :=
  ⟨⟨424302374674, 2473901162496⟩, 38, [], 38⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424302374674 2473901162496 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 22672 (mod 131072): B = 427926253330 (mod 2473901162496), clock 38, endpoint 5428179380 + 31381059609 z. -/
def route89 : Chain :=
  ⟨⟨427926253330, 2473901162496⟩, 38, [], 38⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427926253330 2473901162496 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 22848 (mod 131072): B = 431248142098 (mod 2473901162496), clock 38, endpoint 607813004 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨431248142098, 2473901162496⟩, 38, [], 38⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431248142098 2473901162496 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 23052 (mod 131072): B = 435098513170 (mod 2473901162496), clock 38, endpoint 5519158400 + 31381059609 z. -/
def route91 : Chain :=
  ⟨⟨435098513170, 2473901162496⟩, 38, [], 38⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435098513170 2473901162496 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 23072 (mod 131072): B = 435476000530 (mod 2473901162496), clock 38, endpoint 1841315591 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨435476000530, 2473901162496⟩, 38, [], 38⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 435476000530 2473901162496 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 23189 (mod 131072): B = 437684301586 (mod 2473901162496), clock 38, endpoint 1850652911 + 10460353203 z. -/
def route93 : Chain :=
  ⟨⟨437684301586, 2473901162496⟩, 38, [], 38⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437684301586 2473901162496 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 23229 (mod 131072): B = 438439276306 (mod 2473901162496), clock 38, endpoint 16684606415 + 94143178827 z. -/
def route94 : Chain :=
  ⟨⟨438439276306, 2473901162496⟩, 38, [], 38⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438439276306 2473901162496 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 23300 (mod 131072): B = 439779356434 (mod 2473901162496), clock 38, endpoint 1859511395 + 10460353203 z. -/
def route95 : Chain :=
  ⟨⟨439779356434, 2473901162496⟩, 38, [], 38⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439779356434 2473901162496 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 24396 (mod 131072): B = 460465663762 (mod 2473901162496), clock 38, endpoint 1946978948 + 10460353203 z. -/
def route96 : Chain :=
  ⟨⟨460465663762, 2473901162496⟩, 38, [], 38⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 460465663762 2473901162496 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 24544 (mod 131072): B = 463259070226 (mod 2473901162496), clock 38, endpoint 1958790260 + 10460353203 z. -/
def route97 : Chain :=
  ⟨⟨463259070226, 2473901162496⟩, 38, [], 38⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463259070226 2473901162496 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 24669 (mod 131072): B = 465618366226 (mod 2473901162496), clock 38, endpoint 5906298089 + 31381059609 z. -/
def route98 : Chain :=
  ⟨⟨465618366226, 2473901162496⟩, 38, [], 38⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465618366226 2473901162496 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 25003 (mod 131072): B = 471922405138 (mod 2473901162496), clock 38, endpoint 665140430 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨471922405138, 2473901162496⟩, 38, [], 38⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471922405138 2473901162496 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 25020 (mod 131072): B = 472243269394 (mod 2473901162496), clock 38, endpoint 221864222 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨472243269394, 2473901162496⟩, 38, [], 38⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472243269394 2473901162496 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 25381 (mod 131072): B = 479056916242 (mod 2473901162496), clock 38, endpoint 2025588017 + 10460353203 z. -/
def route101 : Chain :=
  ⟨⟨479056916242, 2473901162496⟩, 38, [], 38⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479056916242 2473901162496 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 25421 (mod 131072): B = 479811890962 (mod 2473901162496), clock 38, endpoint 18259022369 + 94143178827 z. -/
def route102 : Chain :=
  ⟨⟨479811890962, 2473901162496⟩, 38, [], 38⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 479811890962 2473901162496 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 25604 (mod 131072): B = 483265900306 (mod 2473901162496), clock 38, endpoint 681128264 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨483265900306, 2473901162496⟩, 38, [], 38⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 483265900306 2473901162496 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 26085 (mod 131072): B = 492344471314 (mod 2473901162496), clock 38, endpoint 693923852 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨492344471314, 2473901162496⟩, 38, [], 38⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492344471314 2473901162496 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 26272 (mod 131072): B = 495873978130 (mod 2473901162496), clock 38, endpoint 18870257765 + 94143178827 z. -/
def route105 : Chain :=
  ⟨⟨495873978130, 2473901162496⟩, 38, [], 38⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495873978130 2473901162496 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 26679 (mod 131072): B = 503555845906 (mod 2473901162496), clock 38, endpoint 2129176415 + 10460353203 z. -/
def route106 : Chain :=
  ⟨⟨503555845906, 2473901162496⟩, 38, [], 38⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503555845906 2473901162496 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 26693 (mod 131072): B = 503820087058 (mod 2473901162496), clock 38, endpoint 2130293702 + 10460353203 z. -/
def route107 : Chain :=
  ⟨⟨503820087058, 2473901162496⟩, 38, [], 38⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 503820087058 2473901162496 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 26848 (mod 131072): B = 506745614098 (mod 2473901162496), clock 38, endpoint 714221219 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨506745614098, 2473901162496⟩, 38, [], 38⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506745614098 2473901162496 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 26901 (mod 131072): B = 507745955602 (mod 2473901162496), clock 38, endpoint 2146893383 + 10460353203 z. -/
def route109 : Chain :=
  ⟨⟨507745955602, 2473901162496⟩, 38, [], 38⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 507745955602 2473901162496 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 27292 (mod 131072): B = 515125833490 (mod 2473901162496), clock 38, endpoint 726032531 + 3486784401 z. -/
def route110 : Chain :=
  ⟨⟨515125833490, 2473901162496⟩, 38, [], 38⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515125833490 2473901162496 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 27329 (mod 131072): B = 515824185106 (mod 2473901162496), clock 38, endpoint 727016807 + 3486784401 z. -/
def route111 : Chain :=
  ⟨⟨515824185106, 2473901162496⟩, 38, [], 38⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515824185106 2473901162496 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 27332 (mod 131072): B = 515880808210 (mod 2473901162496), clock 38, endpoint 242365538 + 1162261467 z. -/
def route112 : Chain :=
  ⟨⟨515880808210, 2473901162496⟩, 38, [], 38⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515880808210 2473901162496 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 27516 (mod 131072): B = 519353691922 (mod 2473901162496), clock 38, endpoint 19763767550 + 94143178827 z. -/
def route113 : Chain :=
  ⟨⟨519353691922, 2473901162496⟩, 38, [], 38⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 519353691922 2473901162496 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 29431 (mod 131072): B = 555498106642 (mod 2473901162496), clock 38, endpoint 2348802971 + 10460353203 z. -/
def route114 : Chain :=
  ⟨⟨555498106642, 2473901162496⟩, 38, [], 38⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555498106642 2473901162496 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 29816 (mod 131072): B = 562764738322 (mod 2473901162496), clock 38, endpoint 264392039 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨562764738322, 2473901162496⟩, 38, [], 38⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562764738322 2473901162496 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 29895 (mod 131072): B = 564255813394 (mod 2473901162496), clock 38, endpoint 2385833030 + 10460353203 z. -/
def route116 : Chain :=
  ⟨⟨564255813394, 2473901162496⟩, 38, [], 38⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564255813394 2473901162496 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 30300 (mod 131072): B = 571899932434 (mod 2473901162496), clock 38, endpoint 2418154526 + 10460353203 z. -/
def route117 : Chain :=
  ⟨⟨571899932434, 2473901162496⟩, 38, [], 38⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 571899932434 2473901162496 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 30340 (mod 131072): B = 572654907154 (mod 2473901162496), clock 38, endpoint 2421346772 + 10460353203 z. -/
def route118 : Chain :=
  ⟨⟨572654907154, 2473901162496⟩, 38, [], 38⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572654907154 2473901162496 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 30797 (mod 131072): B = 581280493330 (mod 2473901162496), clock 38, endpoint 7373454563 + 31381059609 z. -/
def route119 : Chain :=
  ⟨⟨581280493330, 2473901162496⟩, 38, [], 38⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581280493330 2473901162496 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 31240 (mod 131072): B = 589641838354 (mod 2473901162496), clock 38, endpoint 277019147 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨589641838354, 2473901162496⟩, 38, [], 38⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 589641838354 2473901162496 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 31308 (mod 131072): B = 590925295378 (mod 2473901162496), clock 38, endpoint 22487392226 + 94143178827 z. -/
def route121 : Chain :=
  ⟨⟨590925295378, 2473901162496⟩, 38, [], 38⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 590925295378 2473901162496 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 31584 (mod 131072): B = 596134620946 (mod 2473901162496), clock 38, endpoint 2520625637 + 10460353203 z. -/
def route122 : Chain :=
  ⟨⟨596134620946, 2473901162496⟩, 38, [], 38⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596134620946 2473901162496 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 32217 (mod 131072): B = 608082095890 (mod 2473901162496), clock 38, endpoint 857047646 + 3486784401 z. -/
def route123 : Chain :=
  ⟨⟨608082095890, 2473901162496⟩, 38, [], 38⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608082095890 2473901162496 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 32308 (mod 131072): B = 609799663378 (mod 2473901162496), clock 38, endpoint 286489478 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨609799663378, 2473901162496⟩, 38, [], 38⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609799663378 2473901162496 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 32364 (mod 131072): B = 610856627986 (mod 2473901162496), clock 38, endpoint 2582874443 + 10460353203 z. -/
def route125 : Chain :=
  ⟨⟨610856627986, 2473901162496⟩, 38, [], 38⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 610856627986 2473901162496 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 32772 (mod 131072): B = 618557370130 (mod 2473901162496), clock 38, endpoint 871811786 + 3486784401 z. -/
def route126 : Chain :=
  ⟨⟨618557370130, 2473901162496⟩, 38, [], 38⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 618557370130 2473901162496 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 32925 (mod 131072): B = 621445148434 (mod 2473901162496), clock 38, endpoint 23648811293 + 94143178827 z. -/
def route127 : Chain :=
  ⟨⟨621445148434, 2473901162496⟩, 38, [], 38⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621445148434 2473901162496 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 33101 (mod 131072): B = 624767037202 (mod 2473901162496), clock 38, endpoint 7925074751 + 31381059609 z. -/
def route128 : Chain :=
  ⟨⟨624767037202, 2473901162496⟩, 38, [], 38⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624767037202 2473901162496 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 33108 (mod 131072): B = 624899157778 (mod 2473901162496), clock 38, endpoint 293583359 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨624899157778, 2473901162496⟩, 38, [], 38⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624899157778 2473901162496 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 33329 (mod 131072): B = 629070393106 (mod 2473901162496), clock 38, endpoint 2659887389 + 10460353203 z. -/
def route130 : Chain :=
  ⟨⟨629070393106, 2473901162496⟩, 38, [], 38⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629070393106 2473901162496 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 33387 (mod 131072): B = 630165106450 (mod 2473901162496), clock 38, endpoint 888172049 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨630165106450, 2473901162496⟩, 38, [], 38⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 630165106450 2473901162496 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 33552 (mod 131072): B = 633279377170 (mod 2473901162496), clock 38, endpoint 297520463 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨633279377170, 2473901162496⟩, 38, [], 38⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 633279377170 2473901162496 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 33600 (mod 131072): B = 634185346834 (mod 2473901162496), clock 38, endpoint 893838287 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨634185346834, 2473901162496⟩, 38, [], 38⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 634185346834 2473901162496 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 33793 (mod 131072): B = 637828099858 (mod 2473901162496), clock 38, endpoint 299657495 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨637828099858, 2473901162496⟩, 38, [], 38⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 637828099858 2473901162496 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 34016 (mod 131072): B = 642037083922 (mod 2473901162496), clock 38, endpoint 904904741 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨642037083922, 2473901162496⟩, 38, [], 38⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 642037083922 2473901162496 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 34445 (mod 131072): B = 650134187794 (mod 2473901162496), clock 38, endpoint 2748951065 + 10460353203 z. -/
def route136 : Chain :=
  ⟨⟨650134187794, 2473901162496⟩, 38, [], 38⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650134187794 2473901162496 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 34668 (mod 131072): B = 654343171858 (mod 2473901162496), clock 38, endpoint 922249280 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨654343171858, 2473901162496⟩, 38, [], 38⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654343171858 2473901162496 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 35477 (mod 131072): B = 669612535570 (mod 2473901162496), clock 38, endpoint 8493933071 + 31381059609 z. -/
def route138 : Chain :=
  ⟨⟨669612535570, 2473901162496⟩, 38, [], 38⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 669612535570 2473901162496 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 35727 (mod 131072): B = 674331127570 (mod 2473901162496), clock 38, endpoint 950420855 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨674331127570, 2473901162496⟩, 38, [], 38⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674331127570 2473901162496 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 35755 (mod 131072): B = 674859609874 (mod 2473901162496), clock 38, endpoint 951165713 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨674859609874, 2473901162496⟩, 38, [], 38⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674859609874 2473901162496 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 36069 (mod 131072): B = 680786161426 (mod 2473901162496), clock 38, endpoint 8635668815 + 31381059609 z. -/
def route141 : Chain :=
  ⟨⟨680786161426, 2473901162496⟩, 38, [], 38⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 680786161426 2473901162496 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 36400 (mod 131072): B = 687033577234 (mod 2473901162496), clock 38, endpoint 2904972113 + 10460353203 z. -/
def route142 : Chain :=
  ⟨⟨687033577234, 2473901162496⟩, 38, [], 38⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687033577234 2473901162496 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 36469 (mod 131072): B = 688335908626 (mod 2473901162496), clock 38, endpoint 26194308626 + 94143178827 z. -/
def route143 : Chain :=
  ⟨⟨688335908626, 2473901162496⟩, 38, [], 38⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 688335908626 2473901162496 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 36684 (mod 131072): B = 692393897746 (mod 2473901162496), clock 38, endpoint 8782911182 + 31381059609 z. -/
def route144 : Chain :=
  ⟨⟨692393897746, 2473901162496⟩, 38, [], 38⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 692393897746 2473901162496 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 37045 (mod 131072): B = 699207544594 (mod 2473901162496), clock 38, endpoint 985482362 + 3486784401 z. -/
def route145 : Chain :=
  ⟨⟨699207544594, 2473901162496⟩, 38, [], 38⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 699207544594 2473901162496 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 37781 (mod 131072): B = 713099079442 (mod 2473901162496), clock 38, endpoint 9045553259 + 31381059609 z. -/
def route146 : Chain :=
  ⟨⟨713099079442, 2473901162496⟩, 38, [], 38⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 713099079442 2473901162496 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 38888 (mod 131072): B = 733993004818 (mod 2473901162496), clock 38, endpoint 3103529843 + 10460353203 z. -/
def route147 : Chain :=
  ⟨⟨733993004818, 2473901162496⟩, 38, [], 38⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 733993004818 2473901162496 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 39156 (mod 131072): B = 739051335442 (mod 2473901162496), clock 38, endpoint 3124917893 + 10460353203 z. -/
def route148 : Chain :=
  ⟨⟨739051335442, 2473901162496⟩, 38, [], 38⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 739051335442 2473901162496 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 39468 (mod 131072): B = 744940138258 (mod 2473901162496), clock 38, endpoint 9449452244 + 31381059609 z. -/
def route149 : Chain :=
  ⟨⟨744940138258, 2473901162496⟩, 38, [], 38⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 744940138258 2473901162496 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 40065 (mod 131072): B = 756208135954 (mod 2473901162496), clock 38, endpoint 1065820565 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨756208135954, 2473901162496⟩, 38, [], 38⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756208135954 2473901162496 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 40088 (mod 131072): B = 756642246418 (mod 2473901162496), clock 38, endpoint 9597891710 + 31381059609 z. -/
def route151 : Chain :=
  ⟨⟨756642246418, 2473901162496⟩, 38, [], 38⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756642246418 2473901162496 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 40400 (mod 131072): B = 762531049234 (mod 2473901162496), clock 38, endpoint 3224196758 + 10460353203 z. -/
def route152 : Chain :=
  ⟨⟨762531049234, 2473901162496⟩, 38, [], 38⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762531049234 2473901162496 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 40481 (mod 131072): B = 764059873042 (mod 2473901162496), clock 38, endpoint 1076887019 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨764059873042, 2473901162496⟩, 38, [], 38⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 764059873042 2473901162496 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 40645 (mod 131072): B = 767155269394 (mod 2473901162496), clock 38, endpoint 3243749267 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨767155269394, 2473901162496⟩, 38, [], 38⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 767155269394 2473901162496 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 41781 (mod 131072): B = 788596551442 (mod 2473901162496), clock 38, endpoint 3334409066 + 10460353203 z. -/
def route155 : Chain :=
  ⟨⟨788596551442, 2473901162496⟩, 38, [], 38⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 788596551442 2473901162496 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 41816 (mod 131072): B = 789257154322 (mod 2473901162496), clock 38, endpoint 370800254 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨789257154322, 2473901162496⟩, 38, [], 38⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 789257154322 2473901162496 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 41904 (mod 131072): B = 790918098706 (mod 2473901162496), clock 38, endpoint 371580581 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨790918098706, 2473901162496⟩, 38, [], 38⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790918098706 2473901162496 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 42220 (mod 131072): B = 796882398994 (mod 2473901162496), clock 38, endpoint 1123147991 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨796882398994, 2473901162496⟩, 38, [], 38⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 796882398994 2473901162496 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 42400 (mod 131072): B = 800279785234 (mod 2473901162496), clock 38, endpoint 10151427242 + 31381059609 z. -/
def route159 : Chain :=
  ⟨⟨800279785234, 2473901162496⟩, 38, [], 38⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 800279785234 2473901162496 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 42652 (mod 131072): B = 805036125970 (mod 2473901162496), clock 38, endpoint 3403920233 + 10460353203 z. -/
def route160 : Chain :=
  ⟨⟨805036125970, 2473901162496⟩, 38, [], 38⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 805036125970 2473901162496 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 42756 (mod 131072): B = 806999060242 (mod 2473901162496), clock 38, endpoint 10236660221 + 31381059609 z. -/
def route161 : Chain :=
  ⟨⟨806999060242, 2473901162496⟩, 38, [], 38⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 806999060242 2473901162496 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 42840 (mod 131072): B = 808584507154 (mod 2473901162496), clock 38, endpoint 1139641265 + 3486784401 z. -/
def route162 : Chain :=
  ⟨⟨808584507154, 2473901162496⟩, 38, [], 38⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 808584507154 2473901162496 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 43644 (mod 131072): B = 823759499026 (mod 2473901162496), clock 38, endpoint 10449263837 + 31381059609 z. -/
def route163 : Chain :=
  ⟨⟨823759499026, 2473901162496⟩, 38, [], 38⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 823759499026 2473901162496 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 43725 (mod 131072): B = 825288322834 (mod 2473901162496), clock 38, endpoint 10468656731 + 31381059609 z. -/
def route164 : Chain :=
  ⟨⟨825288322834, 2473901162496⟩, 38, [], 38⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 825288322834 2473901162496 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 43785 (mod 131072): B = 826420784914 (mod 2473901162496), clock 38, endpoint 3494340614 + 10460353203 z. -/
def route165 : Chain :=
  ⟨⟨826420784914, 2473901162496⟩, 38, [], 38⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 826420784914 2473901162496 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 44000 (mod 131072): B = 830478774034 (mod 2473901162496), clock 38, endpoint 10534496816 + 31381059609 z. -/
def route166 : Chain :=
  ⟨⟨830478774034, 2473901162496⟩, 38, [], 38⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 830478774034 2473901162496 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 44213 (mod 131072): B = 834499014418 (mod 2473901162496), clock 38, endpoint 1176165884 + 3486784401 z. -/
def route167 : Chain :=
  ⟨⟨834499014418, 2473901162496⟩, 38, [], 38⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 834499014418 2473901162496 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 44392 (mod 131072): B = 837877526290 (mod 2473901162496), clock 38, endpoint 393642551 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨837877526290, 2473901162496⟩, 38, [], 38⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837877526290 2473901162496 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 44417 (mod 131072): B = 838349385490 (mod 2473901162496), clock 38, endpoint 1181592704 + 3486784401 z. -/
def route169 : Chain :=
  ⟨⟨838349385490, 2473901162496⟩, 38, [], 38⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 838349385490 2473901162496 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 44656 (mod 131072): B = 842860359442 (mod 2473901162496), clock 38, endpoint 395983532 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨842860359442, 2473901162496⟩, 38, [], 38⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 842860359442 2473901162496 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 45309 (mod 131072): B = 855185321746 (mod 2473901162496), clock 38, endpoint 1205321735 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨855185321746, 2473901162496⟩, 38, [], 38⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 855185321746 2473901162496 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 45441 (mod 131072): B = 857676738322 (mod 2473901162496), clock 38, endpoint 3626499620 + 10460353203 z. -/
def route172 : Chain :=
  ⟨⟨857676738322, 2473901162496⟩, 38, [], 38⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 857676738322 2473901162496 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 45592 (mod 131072): B = 860526767890 (mod 2473901162496), clock 38, endpoint 1212850118 + 3486784401 z. -/
def route173 : Chain :=
  ⟨⟨860526767890, 2473901162496⟩, 38, [], 38⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860526767890 2473901162496 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 45829 (mod 131072): B = 864999993106 (mod 2473901162496), clock 38, endpoint 3657464408 + 10460353203 z. -/
def route174 : Chain :=
  ⟨⟨864999993106, 2473901162496⟩, 38, [], 38⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 864999993106 2473901162496 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 46212 (mod 131072): B = 872228876050 (mod 2473901162496), clock 38, endpoint 11064090503 + 31381059609 z. -/
def route175 : Chain :=
  ⟨⟨872228876050, 2473901162496⟩, 38, [], 38⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 872228876050 2473901162496 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 46269 (mod 131072): B = 873304715026 (mod 2473901162496), clock 38, endpoint 11077737356 + 31381059609 z. -/
def route176 : Chain :=
  ⟨⟨873304715026, 2473901162496⟩, 38, [], 38⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 873304715026 2473901162496 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 46396 (mod 131072): B = 875701759762 (mod 2473901162496), clock 38, endpoint 1234238168 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨875701759762, 2473901162496⟩, 38, [], 38⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 875701759762 2473901162496 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 46812 (mod 131072): B = 883553496850 (mod 2473901162496), clock 38, endpoint 1245304622 + 3486784401 z. -/
def route178 : Chain :=
  ⟨⟨883553496850, 2473901162496⟩, 38, [], 38⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883553496850 2473901162496 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 47133 (mod 131072): B = 889612168978 (mod 2473901162496), clock 38, endpoint 33853784780 + 94143178827 z. -/
def route179 : Chain :=
  ⟨⟨889612168978, 2473901162496⟩, 38, [], 38⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889612168978 2473901162496 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 47144 (mod 131072): B = 889819787026 (mod 2473901162496), clock 38, endpoint 418045502 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨889819787026, 2473901162496⟩, 38, [], 38⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 889819787026 2473901162496 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 47456 (mod 131072): B = 895708589842 (mod 2473901162496), clock 38, endpoint 11361927098 + 31381059609 z. -/
def route181 : Chain :=
  ⟨⟨895708589842, 2473901162496⟩, 38, [], 38⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 895708589842 2473901162496 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 47612 (mod 131072): B = 898652991250 (mod 2473901162496), clock 38, endpoint 1266586265 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨898652991250, 2473901162496⟩, 38, [], 38⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898652991250 2473901162496 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 47621 (mod 131072): B = 898822860562 (mod 2473901162496), clock 38, endpoint 11401431149 + 31381059609 z. -/
def route183 : Chain :=
  ⟨⟨898822860562, 2473901162496⟩, 38, [], 38⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 898822860562 2473901162496 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 48189 (mod 131072): B = 909543501586 (mod 2473901162496), clock 38, endpoint 3845806949 + 10460353203 z. -/
def route184 : Chain :=
  ⟨⟨909543501586, 2473901162496⟩, 38, [], 38⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 909543501586 2473901162496 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 48227 (mod 131072): B = 910260727570 (mod 2473901162496), clock 38, endpoint 1282946528 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨910260727570, 2473901162496⟩, 38, [], 38⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 910260727570 2473901162496 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 48421 (mod 131072): B = 913922354962 (mod 2473901162496), clock 38, endpoint 11592965936 + 31381059609 z. -/
def route186 : Chain :=
  ⟨⟨913922354962, 2473901162496⟩, 38, [], 38⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 913922354962 2473901162496 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 48428 (mod 131072): B = 914054475538 (mod 2473901162496), clock 38, endpoint 3864880622 + 10460353203 z. -/
def route187 : Chain :=
  ⟨⟨914054475538, 2473901162496⟩, 38, [], 38⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 914054475538 2473901162496 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 48773 (mod 131072): B = 920566132498 (mod 2473901162496), clock 38, endpoint 1297471250 + 3486784401 z. -/
def route188 : Chain :=
  ⟨⟨920566132498, 2473901162496⟩, 38, [], 38⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920566132498 2473901162496 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 48861 (mod 131072): B = 922227076882 (mod 2473901162496), clock 38, endpoint 35094930203 + 94143178827 z. -/
def route189 : Chain :=
  ⟨⟨922227076882, 2473901162496⟩, 38, [], 38⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922227076882 2473901162496 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 49155 (mod 131072): B = 927776141074 (mod 2473901162496), clock 38, endpoint 145292582 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨927776141074, 2473901162496⟩, 38, [], 38⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 927776141074 2473901162496 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 49612 (mod 131072): B = 936401727250 (mod 2473901162496), clock 38, endpoint 11878113350 + 31381059609 z. -/
def route191 : Chain :=
  ⟨⟨936401727250, 2473901162496⟩, 38, [], 38⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936401727250 2473901162496 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 50021 (mod 131072): B = 944121343762 (mod 2473901162496), clock 38, endpoint 107784319592 + 282429536481 z. -/
def route192 : Chain :=
  ⟨⟨944121343762, 2473901162496⟩, 38, [], 38⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 944121343762 2473901162496 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 50233 (mod 131072): B = 948122709778 (mod 2473901162496), clock 38, endpoint 4008930743 + 10460353203 z. -/
def route193 : Chain :=
  ⟨⟨948122709778, 2473901162496⟩, 38, [], 38⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 948122709778 2473901162496 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 50381 (mod 131072): B = 950916116242 (mod 2473901162496), clock 38, endpoint 4020742055 + 10460353203 z. -/
def route194 : Chain :=
  ⟨⟨950916116242, 2473901162496⟩, 38, [], 38⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950916116242 2473901162496 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 50657 (mod 131072): B = 956125441810 (mod 2473901162496), clock 38, endpoint 4042768556 + 10460353203 z. -/
def route195 : Chain :=
  ⟨⟨956125441810, 2473901162496⟩, 38, [], 38⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 956125441810 2473901162496 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 51508 (mod 131072): B = 972187528978 (mod 2473901162496), clock 38, endpoint 4110683600 + 10460353203 z. -/
def route196 : Chain :=
  ⟨⟨972187528978, 2473901162496⟩, 38, [], 38⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 972187528978 2473901162496 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 51716 (mod 131072): B = 976113397522 (mod 2473901162496), clock 38, endpoint 4127283281 + 10460353203 z. -/
def route197 : Chain :=
  ⟨⟨976113397522, 2473901162496⟩, 38, [], 38⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976113397522 2473901162496 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 51820 (mod 131072): B = 978076331794 (mod 2473901162496), clock 38, endpoint 12406749365 + 31381059609 z. -/
def route198 : Chain :=
  ⟨⟨978076331794, 2473901162496⟩, 38, [], 38⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978076331794 2473901162496 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 52120 (mod 131072): B = 983738642194 (mod 2473901162496), clock 38, endpoint 462169442 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨983738642194, 2473901162496⟩, 38, [], 38⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 983738642194 2473901162496 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 52369 (mod 131072): B = 988438359826 (mod 2473901162496), clock 38, endpoint 464377412 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨988438359826, 2473901162496⟩, 38, [], 38⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 988438359826 2473901162496 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 52417 (mod 131072): B = 989344329490 (mod 2473901162496), clock 38, endpoint 1394409134 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨989344329490, 2473901162496⟩, 38, [], 38⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 989344329490 2473901162496 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 52597 (mod 131072): B = 992741715730 (mod 2473901162496), clock 38, endpoint 12592777529 + 31381059609 z. -/
def route202 : Chain :=
  ⟨⟨992741715730, 2473901162496⟩, 38, [], 38⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 992741715730 2473901162496 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 52616 (mod 131072): B = 993100328722 (mod 2473901162496), clock 38, endpoint 1399702943 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨993100328722, 2473901162496⟩, 38, [], 38⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993100328722 2473901162496 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 52733 (mod 131072): B = 995308629778 (mod 2473901162496), clock 38, endpoint 12625338440 + 31381059609 z. -/
def route204 : Chain :=
  ⟨⟨995308629778, 2473901162496⟩, 38, [], 38⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 995308629778 2473901162496 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 52752 (mod 131072): B = 995667242770 (mod 2473901162496), clock 38, endpoint 4209962465 + 10460353203 z. -/
def route205 : Chain :=
  ⟨⟨995667242770, 2473901162496⟩, 38, [], 38⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 995667242770 2473901162496 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 52960 (mod 131072): B = 999593111314 (mod 2473901162496), clock 38, endpoint 4226562146 + 10460353203 z. -/
def route206 : Chain :=
  ⟨⟨999593111314, 2473901162496⟩, 38, [], 38⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 999593111314 2473901162496 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 53368 (mod 131072): B = 1007293853458 (mod 2473901162496), clock 38, endpoint 473235896 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨1007293853458, 2473901162496⟩, 38, [], 38⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007293853458 2473901162496 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 53855 (mod 131072): B = 1016485670674 (mod 2473901162496), clock 38, endpoint 1432662887 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨1016485670674, 2473901162496⟩, 38, [], 38⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1016485670674 2473901162496 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 53996 (mod 131072): B = 1019146956562 (mod 2473901162496), clock 38, endpoint 4309241330 + 10460353203 z. -/
def route209 : Chain :=
  ⟨⟨1019146956562, 2473901162496⟩, 38, [], 38⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019146956562 2473901162496 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 54077 (mod 131072): B = 1020675780370 (mod 2473901162496), clock 38, endpoint 1438568543 + 3486784401 z. -/
def route210 : Chain :=
  ⟨⟨1020675780370, 2473901162496⟩, 38, [], 38⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1020675780370 2473901162496 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 54967 (mod 131072): B = 1037473967890 (mod 2473901162496), clock 38, endpoint 4386733112 + 10460353203 z. -/
def route211 : Chain :=
  ⟨⟨1037473967890, 2473901162496⟩, 38, [], 38⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037473967890 2473901162496 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 55265 (mod 131072): B = 1043098529554 (mod 2473901162496), clock 38, endpoint 4410515348 + 10460353203 z. -/
def route212 : Chain :=
  ⟨⟨1043098529554, 2473901162496⟩, 38, [], 38⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043098529554 2473901162496 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 55284 (mod 131072): B = 1043457142546 (mod 2473901162496), clock 38, endpoint 1470677222 + 3486784401 z. -/
def route213 : Chain :=
  ⟨⟨1043457142546, 2473901162496⟩, 38, [], 38⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1043457142546 2473901162496 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 55337 (mod 131072): B = 1044457484050 (mod 2473901162496), clock 38, endpoint 4416261392 + 10460353203 z. -/
def route214 : Chain :=
  ⟨⟨1044457484050, 2473901162496⟩, 38, [], 38⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1044457484050 2473901162496 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 55856 (mod 131072): B = 1054253281042 (mod 2473901162496), clock 38, endpoint 495297866 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨1054253281042, 2473901162496⟩, 38, [], 38⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054253281042 2473901162496 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 56024 (mod 131072): B = 1057424174866 (mod 2473901162496), clock 38, endpoint 1490362742 + 3486784401 z. -/
def route216 : Chain :=
  ⟨⟨1057424174866, 2473901162496⟩, 38, [], 38⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057424174866 2473901162496 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 56128 (mod 131072): B = 1059387109138 (mod 2473901162496), clock 38, endpoint 4479388067 + 10460353203 z. -/
def route217 : Chain :=
  ⟨⟨1059387109138, 2473901162496⟩, 38, [], 38⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1059387109138 2473901162496 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 56268 (mod 131072): B = 1062029520658 (mod 2473901162496), clock 38, endpoint 4490560928 + 10460353203 z. -/
def route218 : Chain :=
  ⟨⟨1062029520658, 2473901162496⟩, 38, [], 38⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062029520658 2473901162496 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 56528 (mod 131072): B = 1066936856338 (mod 2473901162496), clock 38, endpoint 1503770177 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨1066936856338, 2473901162496⟩, 38, [], 38⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066936856338 2473901162496 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 56565 (mod 131072): B = 1067635207954 (mod 2473901162496), clock 38, endpoint 1504754453 + 3486784401 z. -/
def route220 : Chain :=
  ⟨⟨1067635207954, 2473901162496⟩, 38, [], 38⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1067635207954 2473901162496 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 56952 (mod 131072): B = 1074939588370 (mod 2473901162496), clock 38, endpoint 168338828 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨1074939588370, 2473901162496⟩, 38, [], 38⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1074939588370 2473901162496 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 57345 (mod 131072): B = 1082357214994 (mod 2473901162496), clock 38, endpoint 508501352 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨1082357214994, 2473901162496⟩, 38, [], 38⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1082357214994 2473901162496 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 57809 (mod 131072): B = 1091114921746 (mod 2473901162496), clock 38, endpoint 1537847408 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨1091114921746, 2473901162496⟩, 38, [], 38⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1091114921746 2473901162496 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 57920 (mod 131072): B = 1093209976594 (mod 2473901162496), clock 38, endpoint 1540800236 + 3486784401 z. -/
def route224 : Chain :=
  ⟨⟨1093209976594, 2473901162496⟩, 38, [], 38⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093209976594 2473901162496 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 58283 (mod 131072): B = 1100061372178 (mod 2473901162496), clock 38, endpoint 4651370345 + 10460353203 z. -/
def route225 : Chain :=
  ⟨⟨1100061372178, 2473901162496⟩, 38, [], 38⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1100061372178 2473901162496 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 58344 (mod 131072): B = 1101212708626 (mod 2473901162496), clock 38, endpoint 517359836 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨1101212708626, 2473901162496⟩, 38, [], 38⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101212708626 2473901162496 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 59608 (mod 131072): B = 1125069909778 (mod 2473901162496), clock 38, endpoint 1585704503 + 3486784401 z. -/
def route227 : Chain :=
  ⟨⟨1125069909778, 2473901162496⟩, 38, [], 38⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1125069909778 2473901162496 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 60075 (mod 131072): B = 1133884239634 (mod 2473901162496), clock 38, endpoint 1598127662 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨1133884239634, 2473901162496⟩, 38, [], 38⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133884239634 2473901162496 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 60477 (mod 131072): B = 1141471735570 (mod 2473901162496), clock 38, endpoint 14479395185 + 31381059609 z. -/
def route229 : Chain :=
  ⟨⟨1141471735570, 2473901162496⟩, 38, [], 38⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1141471735570 2473901162496 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 61541 (mod 131072): B = 1161554063122 (mod 2473901162496), clock 38, endpoint 1637126273 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨1161554063122, 2473901162496⟩, 38, [], 38⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1161554063122 2473901162496 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 62044 (mod 131072): B = 1171047870226 (mod 2473901162496), clock 38, endpoint 4951521317 + 10460353203 z. -/
def route231 : Chain :=
  ⟨⟨1171047870226, 2473901162496⟩, 38, [], 38⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171047870226 2473901162496 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 62072 (mod 131072): B = 1171576352530 (mod 2473901162496), clock 38, endpoint 550417322 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨1171576352530, 2473901162496⟩, 38, [], 38⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1171576352530 2473901162496 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 62104 (mod 131072): B = 1172180332306 (mod 2473901162496), clock 38, endpoint 183567026 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨1172180332306, 2473901162496⟩, 38, [], 38⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1172180332306 2473901162496 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 62949 (mod 131072): B = 1188129173266 (mod 2473901162496), clock 38, endpoint 5023745894 + 10460353203 z. -/
def route234 : Chain :=
  ⟨⟨1188129173266, 2473901162496⟩, 38, [], 38⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1188129173266 2473901162496 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 63157 (mod 131072): B = 1192055041810 (mod 2473901162496), clock 38, endpoint 5040345575 + 10460353203 z. -/
def route235 : Chain :=
  ⟨⟨1192055041810, 2473901162496⟩, 38, [], 38⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1192055041810 2473901162496 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 63320 (mod 131072): B = 1195131563794 (mod 2473901162496), clock 38, endpoint 561483776 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨1195131563794, 2473901162496⟩, 38, [], 38⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1195131563794 2473901162496 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 64193 (mod 131072): B = 1211608887058 (mod 2473901162496), clock 38, endpoint 5123024759 + 10460353203 z. -/
def route237 : Chain :=
  ⟨⟨1211608887058, 2473901162496⟩, 38, [], 38⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1211608887058 2473901162496 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 64348 (mod 131072): B = 1214534414098 (mod 2473901162496), clock 38, endpoint 1711798238 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨1214534414098, 2473901162496⟩, 38, [], 38⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214534414098 2473901162496 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 64897 (mod 131072): B = 1224896442130 (mod 2473901162496), clock 38, endpoint 575467589 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨1224896442130, 2473901162496⟩, 38, [], 38⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1224896442130 2473901162496 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 64940 (mod 131072): B = 1225708039954 (mod 2473901162496), clock 38, endpoint 1727546654 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨1225708039954, 2473901162496⟩, 38, [], 38⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225708039954 2473901162496 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 64949 (mod 131072): B = 1225877909266 (mod 2473901162496), clock 38, endpoint 15550074650 + 31381059609 z. -/
def route241 : Chain :=
  ⟨⟨1225877909266, 2473901162496⟩, 38, [], 38⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1225877909266 2473901162496 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 65276 (mod 131072): B = 1232049827602 (mod 2473901162496), clock 38, endpoint 578828315 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨1232049827602, 2473901162496⟩, 38, [], 38⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1232049827602 2473901162496 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 65501 (mod 131072): B = 1236296560402 (mod 2473901162496), clock 38, endpoint 47046700952 + 94143178827 z. -/
def route243 : Chain :=
  ⟨⟨1236296560402, 2473901162496⟩, 38, [], 38⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1236296560402 2473901162496 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 65925 (mod 131072): B = 1244299292434 (mod 2473901162496), clock 38, endpoint 1753749677 + 3486784401 z. -/
def route244 : Chain :=
  ⟨⟨1244299292434, 2473901162496⟩, 38, [], 38⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244299292434 2473901162496 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 66445 (mod 131072): B = 1254113963794 (mod 2473901162496), clock 38, endpoint 5302748234 + 10460353203 z. -/
def route245 : Chain :=
  ⟨⟨1254113963794, 2473901162496⟩, 38, [], 38⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1254113963794 2473901162496 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 66503 (mod 131072): B = 1255208677138 (mod 2473901162496), clock 38, endpoint 1769125664 + 3486784401 z. -/
def route246 : Chain :=
  ⟨⟨1255208677138, 2473901162496⟩, 38, [], 38⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1255208677138 2473901162496 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 66520 (mod 131072): B = 1255529541394 (mod 2473901162496), clock 38, endpoint 589859300 + 1162261467 z. -/
def route247 : Chain :=
  ⟨⟨1255529541394, 2473901162496⟩, 38, [], 38⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1255529541394 2473901162496 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 66941 (mod 131072): B = 1263475650322 (mod 2473901162496), clock 38, endpoint 16026996269 + 31381059609 z. -/
def route248 : Chain :=
  ⟨⟨1263475650322, 2473901162496⟩, 38, [], 38⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1263475650322 2473901162496 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 66973 (mod 131072): B = 1264079630098 (mod 2473901162496), clock 38, endpoint 16034657660 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨1264079630098, 2473901162496⟩, 38, [], 38⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1264079630098 2473901162496 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 67749 (mod 131072): B = 1278726139666 (mod 2473901162496), clock 38, endpoint 48661339214 + 94143178827 z. -/
def route250 : Chain :=
  ⟨⟨1278726139666, 2473901162496⟩, 38, [], 38⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1278726139666 2473901162496 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 67764 (mod 131072): B = 1279009255186 (mod 2473901162496), clock 38, endpoint 600890285 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨1279009255186, 2473901162496⟩, 38, [], 38⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1279009255186 2473901162496 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 68395 (mod 131072): B = 1290918981394 (mod 2473901162496), clock 38, endpoint 5458370249 + 10460353203 z. -/
def route252 : Chain :=
  ⟨⟨1290918981394, 2473901162496⟩, 38, [], 38⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1290918981394 2473901162496 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 68556 (mod 131072): B = 1293957754642 (mod 2473901162496), clock 38, endpoint 16413657122 + 31381059609 z. -/
def route253 : Chain :=
  ⟨⟨1293957754642, 2473901162496⟩, 38, [], 38⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1293957754642 2473901162496 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 68620 (mod 131072): B = 1295165714194 (mod 2473901162496), clock 38, endpoint 5476326635 + 10460353203 z. -/
def route254 : Chain :=
  ⟨⟨1295165714194, 2473901162496⟩, 38, [], 38⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1295165714194 2473901162496 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 68675 (mod 131072): B = 1296203804434 (mod 2473901162496), clock 38, endpoint 608968442 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨1296203804434, 2473901162496⟩, 38, [], 38⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1296203804434 2473901162496 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 68761 (mod 131072): B = 1297827000082 (mod 2473901162496), clock 38, endpoint 16462737911 + 31381059609 z. -/
def route256 : Chain :=
  ⟨⟨1297827000082, 2473901162496⟩, 38, [], 38⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1297827000082 2473901162496 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 68788 (mod 131072): B = 1298336608018 (mod 2473901162496), clock 38, endpoint 1829911358 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨1298336608018, 2473901162496⟩, 38, [], 38⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1298336608018 2473901162496 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 69008 (mod 131072): B = 1302488968978 (mod 2473901162496), clock 38, endpoint 611921270 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨1302488968978, 2473901162496⟩, 38, [], 38⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302488968978 2473901162496 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 69027 (mod 131072): B = 1302847581970 (mod 2473901162496), clock 38, endpoint 612089750 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨1302847581970, 2473901162496⟩, 38, [], 38⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1302847581970 2473901162496 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 69148 (mod 131072): B = 1305131380498 (mod 2473901162496), clock 38, endpoint 16555392866 + 31381059609 z. -/
def route260 : Chain :=
  ⟨⟨1305131380498, 2473901162496⟩, 38, [], 38⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1305131380498 2473901162496 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 69360 (mod 131072): B = 1309132746514 (mod 2473901162496), clock 38, endpoint 615042578 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨1309132746514, 2473901162496⟩, 38, [], 38⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1309132746514 2473901162496 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 69636 (mod 131072): B = 1314342072082 (mod 2473901162496), clock 38, endpoint 5557409696 + 10460353203 z. -/
def route262 : Chain :=
  ⟨⟨1314342072082, 2473901162496⟩, 38, [], 38⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1314342072082 2473901162496 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 69680 (mod 131072): B = 1315172544274 (mod 2473901162496), clock 38, endpoint 16682763503 + 31381059609 z. -/
def route263 : Chain :=
  ⟨⟨1315172544274, 2473901162496⟩, 38, [], 38⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1315172544274 2473901162496 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 69699 (mod 131072): B = 1315531157266 (mod 2473901162496), clock 38, endpoint 1854145829 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨1315531157266, 2473901162496⟩, 38, [], 38⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1315531157266 2473901162496 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 70032 (mod 131072): B = 1321816321810 (mod 2473901162496), clock 38, endpoint 1863004313 + 3486784401 z. -/
def route265 : Chain :=
  ⟨⟨1321816321810, 2473901162496⟩, 38, [], 38⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1321816321810 2473901162496 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 70124 (mod 131072): B = 1323552763666 (mod 2473901162496), clock 38, endpoint 1865451701 + 3486784401 z. -/
def route266 : Chain :=
  ⟨⟨1323552763666, 2473901162496⟩, 38, [], 38⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1323552763666 2473901162496 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 70173 (mod 131072): B = 1324477607698 (mod 2473901162496), clock 38, endpoint 16800796811 + 31381059609 z. -/
def route267 : Chain :=
  ⟨⟨1324477607698, 2473901162496⟩, 38, [], 38⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1324477607698 2473901162496 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 70469 (mod 131072): B = 1330064420626 (mod 2473901162496), clock 38, endpoint 16871664683 + 31381059609 z. -/
def route268 : Chain :=
  ⟨⟨1330064420626, 2473901162496⟩, 38, [], 38⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1330064420626 2473901162496 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 70860 (mod 131072): B = 1337444298514 (mod 2473901162496), clock 38, endpoint 16965277310 + 31381059609 z. -/
def route269 : Chain :=
  ⟨⟨1337444298514, 2473901162496⟩, 38, [], 38⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1337444298514 2473901162496 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 70880 (mod 131072): B = 1337821785874 (mod 2473901162496), clock 38, endpoint 5656688561 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨1337821785874, 2473901162496⟩, 38, [], 38⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1337821785874 2473901162496 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 71301 (mod 131072): B = 1345767894802 (mod 2473901162496), clock 38, endpoint 5690286956 + 10460353203 z. -/
def route271 : Chain :=
  ⟨⟨1345767894802, 2473901162496⟩, 38, [], 38⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1345767894802 2473901162496 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 71567 (mod 131072): B = 1350788476690 (mod 2473901162496), clock 38, endpoint 1903838465 + 3486784401 z. -/
def route272 : Chain :=
  ⟨⟨1350788476690, 2473901162496⟩, 38, [], 38⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350788476690 2473901162496 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 71848 (mod 131072): B = 1356092174098 (mod 2473901162496), clock 38, endpoint 637104548 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨1356092174098, 2473901162496⟩, 38, [], 38⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356092174098 2473901162496 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 71880 (mod 131072): B = 1356696153874 (mod 2473901162496), clock 38, endpoint 212462768 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨1356696153874, 2473901162496⟩, 38, [], 38⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1356696153874 2473901162496 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 71900 (mod 131072): B = 1357073641234 (mod 2473901162496), clock 38, endpoint 1912696949 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨1357073641234, 2473901162496⟩, 38, [], 38⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1357073641234 2473901162496 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 72168 (mod 131072): B = 1362131971858 (mod 2473901162496), clock 38, endpoint 17278436693 + 31381059609 z. -/
def route276 : Chain :=
  ⟨⟨1362131971858, 2473901162496⟩, 38, [], 38⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362131971858 2473901162496 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 72389 (mod 131072): B = 1366303207186 (mod 2473901162496), clock 38, endpoint 5777116058 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨1366303207186, 2473901162496⟩, 38, [], 38⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1366303207186 2473901162496 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 72451 (mod 131072): B = 1367473418002 (mod 2473901162496), clock 38, endpoint 1927354682 + 3486784401 z. -/
def route278 : Chain :=
  ⟨⟨1367473418002, 2473901162496⟩, 38, [], 38⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1367473418002 2473901162496 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 73093 (mod 131072): B = 1379590762258 (mod 2473901162496), clock 38, endpoint 1944433199 + 3486784401 z. -/
def route279 : Chain :=
  ⟨⟨1379590762258, 2473901162496⟩, 38, [], 38⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1379590762258 2473901162496 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 73671 (mod 131072): B = 1390500146962 (mod 2473901162496), clock 38, endpoint 1959809186 + 3486784401 z. -/
def route280 : Chain :=
  ⟨⟨1390500146962, 2473901162496⟩, 38, [], 38⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390500146962 2473901162496 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 74007 (mod 131072): B = 1396841934610 (mod 2473901162496), clock 38, endpoint 656249159 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨1396841934610, 2473901162496⟩, 38, [], 38⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1396841934610 2473901162496 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 74229 (mod 131072): B = 1401032044306 (mod 2473901162496), clock 38, endpoint 658217711 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨1401032044306, 2473901162496⟩, 38, [], 38⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1401032044306 2473901162496 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 74300 (mod 131072): B = 1402372124434 (mod 2473901162496), clock 38, endpoint 1976541878 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨1402372124434, 2473901162496⟩, 38, [], 38⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1402372124434 2473901162496 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 74413 (mod 131072): B = 1404504928018 (mod 2473901162496), clock 38, endpoint 5938643729 + 10460353203 z. -/
def route284 : Chain :=
  ⟨⟨1404504928018, 2473901162496⟩, 38, [], 38⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404504928018 2473901162496 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 74804 (mod 131072): B = 1411884805906 (mod 2473901162496), clock 38, endpoint 1989949313 + 3486784401 z. -/
def route285 : Chain :=
  ⟨⟨1411884805906, 2473901162496⟩, 38, [], 38⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1411884805906 2473901162496 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 74860 (mod 131072): B = 1412941770514 (mod 2473901162496), clock 38, endpoint 5974317083 + 10460353203 z. -/
def route286 : Chain :=
  ⟨⟨1412941770514, 2473901162496⟩, 38, [], 38⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1412941770514 2473901162496 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 75473 (mod 131072): B = 1424511758098 (mod 2473901162496), clock 38, endpoint 669248696 + 1162261467 z. -/
def route287 : Chain :=
  ⟨⟨1424511758098, 2473901162496⟩, 38, [], 38⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424511758098 2473901162496 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 75529 (mod 131072): B = 1425568722706 (mod 2473901162496), clock 38, endpoint 6027707405 + 10460353203 z. -/
def route288 : Chain :=
  ⟨⟨1425568722706, 2473901162496⟩, 38, [], 38⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1425568722706 2473901162496 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 75584 (mod 131072): B = 1426606812946 (mod 2473901162496), clock 38, endpoint 670232972 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨1426606812946, 2473901162496⟩, 38, [], 38⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426606812946 2473901162496 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 75632 (mod 131072): B = 1427512782610 (mod 2473901162496), clock 38, endpoint 2011975814 + 3486784401 z. -/
def route290 : Chain :=
  ⟨⟨1427512782610, 2473901162496⟩, 38, [], 38⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427512782610 2473901162496 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 76048 (mod 131072): B = 1435364519698 (mod 2473901162496), clock 38, endpoint 2023042268 + 3486784401 z. -/
def route291 : Chain :=
  ⟨⟨1435364519698, 2473901162496⟩, 38, [], 38⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435364519698 2473901162496 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 76064 (mod 131072): B = 1435666509586 (mod 2473901162496), clock 38, endpoint 6070403702 + 10460353203 z. -/
def route292 : Chain :=
  ⟨⟨1435666509586, 2473901162496⟩, 38, [], 38⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435666509586 2473901162496 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 76321 (mod 131072): B = 1440517222162 (mod 2473901162496), clock 38, endpoint 2030304629 + 3486784401 z. -/
def route293 : Chain :=
  ⟨⟨1440517222162, 2473901162496⟩, 38, [], 38⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1440517222162 2473901162496 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 76497 (mod 131072): B = 1443839110930 (mod 2473901162496), clock 38, endpoint 2034986591 + 3486784401 z. -/
def route294 : Chain :=
  ⟨⟨1443839110930, 2473901162496⟩, 38, [], 38⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1443839110930 2473901162496 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 76551 (mod 131072): B = 1444858326802 (mod 2473901162496), clock 38, endpoint 6109269302 + 10460353203 z. -/
def route295 : Chain :=
  ⟨⟨1444858326802, 2473901162496⟩, 38, [], 38⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1444858326802 2473901162496 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 76793 (mod 131072): B = 1449425923858 (mod 2473901162496), clock 38, endpoint 6128582393 + 10460353203 z. -/
def route296 : Chain :=
  ⟨⟨1449425923858, 2473901162496⟩, 38, [], 38⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1449425923858 2473901162496 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 76824 (mod 131072): B = 1450011029266 (mod 2473901162496), clock 38, endpoint 681228488 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨1450011029266, 2473901162496⟩, 38, [], 38⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1450011029266 2473901162496 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 77000 (mod 131072): B = 1453332918034 (mod 2473901162496), clock 38, endpoint 682789142 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨1453332918034, 2473901162496⟩, 38, [], 38⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1453332918034 2473901162496 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 77292 (mod 131072): B = 1458844233490 (mod 2473901162496), clock 38, endpoint 2056135223 + 3486784401 z. -/
def route299 : Chain :=
  ⟨⟨1458844233490, 2473901162496⟩, 38, [], 38⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1458844233490 2473901162496 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 77721 (mod 131072): B = 1466941337362 (mod 2473901162496), clock 38, endpoint 6202642511 + 10460353203 z. -/
def route300 : Chain :=
  ⟨⟨1466941337362, 2473901162496⟩, 38, [], 38⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1466941337362 2473901162496 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 77739 (mod 131072): B = 1467281075986 (mod 2473901162496), clock 38, endpoint 689342114 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨1467281075986, 2473901162496⟩, 38, [], 38⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1467281075986 2473901162496 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 77789 (mod 131072): B = 1468224794386 (mod 2473901162496), clock 38, endpoint 18624207989 + 31381059609 z. -/
def route302 : Chain :=
  ⟨⟨1468224794386, 2473901162496⟩, 38, [], 38⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1468224794386 2473901162496 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 77833 (mod 131072): B = 1469055266578 (mod 2473901162496), clock 38, endpoint 2070526934 + 3486784401 z. -/
def route303 : Chain :=
  ⟨⟨1469055266578, 2473901162496⟩, 38, [], 38⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1469055266578 2473901162496 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 78101 (mod 131072): B = 1474113597202 (mod 2473901162496), clock 38, endpoint 18698906558 + 31381059609 z. -/
def route304 : Chain :=
  ⟨⟨1474113597202, 2473901162496⟩, 38, [], 38⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474113597202 2473901162496 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 78108 (mod 131072): B = 1474245717778 (mod 2473901162496), clock 38, endpoint 6233527496 + 10460353203 z. -/
def route305 : Chain :=
  ⟨⟨1474245717778, 2473901162496⟩, 38, [], 38⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474245717778 2473901162496 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 78120 (mod 131072): B = 1474472210194 (mod 2473901162496), clock 38, endpoint 2078161724 + 3486784401 z. -/
def route306 : Chain :=
  ⟨⟨1474472210194, 2473901162496⟩, 38, [], 38⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474472210194 2473901162496 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 78256 (mod 131072): B = 1477039124242 (mod 2473901162496), clock 38, endpoint 56208049274 + 94143178827 z. -/
def route307 : Chain :=
  ⟨⟨1477039124242, 2473901162496⟩, 38, [], 38⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1477039124242 2473901162496 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 78541 (mod 131072): B = 1482418319122 (mod 2473901162496), clock 38, endpoint 56412752069 + 94143178827 z. -/
def route308 : Chain :=
  ⟨⟨1482418319122, 2473901162496⟩, 38, [], 38⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1482418319122 2473901162496 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 78797 (mod 131072): B = 1487250157330 (mod 2473901162496), clock 38, endpoint 6288513941 + 10460353203 z. -/
def route309 : Chain :=
  ⟨⟨1487250157330, 2473901162496⟩, 38, [], 38⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1487250157330 2473901162496 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 79207 (mod 131072): B = 1494988648210 (mod 2473901162496), clock 38, endpoint 6321234467 + 10460353203 z. -/
def route310 : Chain :=
  ⟨⟨1494988648210, 2473901162496⟩, 38, [], 38⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494988648210 2473901162496 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 79447 (mod 131072): B = 1499518496530 (mod 2473901162496), clock 38, endpoint 2113462649 + 3486784401 z. -/
def route311 : Chain :=
  ⟨⟨1499518496530, 2473901162496⟩, 38, [], 38⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1499518496530 2473901162496 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 79984 (mod 131072): B = 1509654032146 (mod 2473901162496), clock 38, endpoint 2127747953 + 3486784401 z. -/
def route312 : Chain :=
  ⟨⟨1509654032146, 2473901162496⟩, 38, [], 38⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1509654032146 2473901162496 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 80061 (mod 131072): B = 1511107358482 (mod 2473901162496), clock 38, endpoint 6389388929 + 10460353203 z. -/
def route313 : Chain :=
  ⟨⟨1511107358482, 2473901162496⟩, 38, [], 38⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1511107358482 2473901162496 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 80172 (mod 131072): B = 1513202413330 (mod 2473901162496), clock 38, endpoint 6398247413 + 10460353203 z. -/
def route314 : Chain :=
  ⟨⟨1513202413330, 2473901162496⟩, 38, [], 38⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1513202413330 2473901162496 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 80189 (mod 131072): B = 1513523277586 (mod 2473901162496), clock 38, endpoint 6399604118 + 10460353203 z. -/
def route315 : Chain :=
  ⟨⟨1513523277586, 2473901162496⟩, 38, [], 38⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1513523277586 2473901162496 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 80468 (mod 131072): B = 1518789226258 (mod 2473901162496), clock 38, endpoint 713541116 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨1518789226258, 2473901162496⟩, 38, [], 38⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1518789226258 2473901162496 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 80520 (mod 131072): B = 1519770693394 (mod 2473901162496), clock 38, endpoint 2142006653 + 3486784401 z. -/
def route317 : Chain :=
  ⟨⟨1519770693394, 2473901162496⟩, 38, [], 38⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1519770693394 2473901162496 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 80744 (mod 131072): B = 1523998551826 (mod 2473901162496), clock 38, endpoint 57995068844 + 94143178827 z. -/
def route318 : Chain :=
  ⟨⟨1523998551826, 2473901162496⟩, 38, [], 38⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1523998551826 2473901162496 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 81008 (mod 131072): B = 1528981384978 (mod 2473901162496), clock 38, endpoint 6464965367 + 10460353203 z. -/
def route319 : Chain :=
  ⟨⟨1528981384978, 2473901162496⟩, 38, [], 38⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1528981384978 2473901162496 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 81077 (mod 131072): B = 1530283716370 (mod 2473901162496), clock 38, endpoint 6470471990 + 10460353203 z. -/
def route320 : Chain :=
  ⟨⟨1530283716370, 2473901162496⟩, 38, [], 38⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1530283716370 2473901162496 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 81093 (mod 131072): B = 1530585706258 (mod 2473901162496), clock 38, endpoint 19415246663 + 31381059609 z. -/
def route321 : Chain :=
  ⟨⟨1530585706258, 2473901162496⟩, 38, [], 38⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1530585706258 2473901162496 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 81500 (mod 131072): B = 1538267574034 (mod 2473901162496), clock 38, endpoint 19512689987 + 31381059609 z. -/
def route322 : Chain :=
  ⟨⟨1538267574034, 2473901162496⟩, 38, [], 38⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1538267574034 2473901162496 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 81852 (mod 131072): B = 1544911351570 (mod 2473901162496), clock 38, endpoint 2177440589 + 3486784401 z. -/
def route323 : Chain :=
  ⟨⟨1544911351570, 2473901162496⟩, 38, [], 38⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1544911351570 2473901162496 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 82472 (mod 131072): B = 1556613459730 (mod 2473901162496), clock 38, endpoint 2193933863 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨1556613459730, 2473901162496⟩, 38, [], 38⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1556613459730 2473901162496 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 82513 (mod 131072): B = 1557387308818 (mod 2473901162496), clock 38, endpoint 2195024546 + 3486784401 z. -/
def route325 : Chain :=
  ⟨⟨1557387308818, 2473901162496⟩, 38, [], 38⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557387308818 2473901162496 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 82883 (mod 131072): B = 1564370824978 (mod 2473901162496), clock 38, endpoint 2204867306 + 3486784401 z. -/
def route326 : Chain :=
  ⟨⟨1564370824978, 2473901162496⟩, 38, [], 38⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564370824978 2473901162496 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 82909 (mod 131072): B = 1564861558546 (mod 2473901162496), clock 38, endpoint 19850030630 + 31381059609 z. -/
def route327 : Chain :=
  ⟨⟨1564861558546, 2473901162496⟩, 38, [], 38⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1564861558546 2473901162496 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 83188 (mod 131072): B = 1570127507218 (mod 2473901162496), clock 38, endpoint 19916828390 + 31381059609 z. -/
def route328 : Chain :=
  ⟨⟨1570127507218, 2473901162496⟩, 38, [], 38⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1570127507218 2473901162496 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 83452 (mod 131072): B = 1575110340370 (mod 2473901162496), clock 38, endpoint 2220003875 + 3486784401 z. -/
def route329 : Chain :=
  ⟨⟨1575110340370, 2473901162496⟩, 38, [], 38⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575110340370 2473901162496 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 83496 (mod 131072): B = 1575940812562 (mod 2473901162496), clock 38, endpoint 6663523097 + 10460353203 z. -/
def route330 : Chain :=
  ⟨⟨1575940812562, 2473901162496⟩, 38, [], 38⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1575940812562 2473901162496 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 83645 (mod 131072): B = 1578753093394 (mod 2473901162496), clock 38, endpoint 6675414212 + 10460353203 z. -/
def route331 : Chain :=
  ⟨⟨1578753093394, 2473901162496⟩, 38, [], 38⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1578753093394 2473901162496 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 83676 (mod 131072): B = 1579338198802 (mod 2473901162496), clock 38, endpoint 6677888204 + 10460353203 z. -/
def route332 : Chain :=
  ⟨⟨1579338198802, 2473901162496⟩, 38, [], 38⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579338198802 2473901162496 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 83756 (mod 131072): B = 1580848148242 (mod 2473901162496), clock 38, endpoint 6684272696 + 10460353203 z. -/
def route333 : Chain :=
  ⟨⟨1580848148242, 2473901162496⟩, 38, [], 38⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580848148242 2473901162496 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 83773 (mod 131072): B = 1581169012498 (mod 2473901162496), clock 38, endpoint 6685629401 + 10460353203 z. -/
def route334 : Chain :=
  ⟨⟨1581169012498, 2473901162496⟩, 38, [], 38⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1581169012498 2473901162496 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 84432 (mod 131072): B = 1593607221010 (mod 2473901162496), clock 38, endpoint 20214664985 + 31381059609 z. -/
def route335 : Chain :=
  ⟨⟨1593607221010, 2473901162496⟩, 38, [], 38⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1593607221010 2473901162496 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 84980 (mod 131072): B = 1603950374674 (mod 2473901162496), clock 38, endpoint 6781955438 + 10460353203 z. -/
def route336 : Chain :=
  ⟨⟨1603950374674, 2473901162496⟩, 38, [], 38⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1603950374674 2473901162496 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 85745 (mod 131072): B = 1618389266194 (mod 2473901162496), clock 38, endpoint 6843007151 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨1618389266194, 2473901162496⟩, 38, [], 38⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1618389266194 2473901162496 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 86224 (mod 131072): B = 1627430088466 (mod 2473901162496), clock 38, endpoint 6881234303 + 10460353203 z. -/
def route338 : Chain :=
  ⟨⟨1627430088466, 2473901162496⟩, 38, [], 38⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627430088466 2473901162496 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 86245 (mod 131072): B = 1627826450194 (mod 2473901162496), clock 38, endpoint 2294303411 + 3486784401 z. -/
def route339 : Chain :=
  ⟨⟨1627826450194, 2473901162496⟩, 38, [], 38⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627826450194 2473901162496 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 87061 (mod 131072): B = 1643227934482 (mod 2473901162496), clock 38, endpoint 6948032060 + 10460353203 z. -/
def route340 : Chain :=
  ⟨⟨1643227934482, 2473901162496⟩, 38, [], 38⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643227934482 2473901162496 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 87073 (mod 131072): B = 1643454426898 (mod 2473901162496), clock 38, endpoint 2316329912 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨1643454426898, 2473901162496⟩, 38, [], 38⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643454426898 2473901162496 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 87081 (mod 131072): B = 1643605421842 (mod 2473901162496), clock 38, endpoint 6949628183 + 10460353203 z. -/
def route342 : Chain :=
  ⟨⟨1643605421842, 2473901162496⟩, 38, [], 38⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1643605421842 2473901162496 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 87156 (mod 131072): B = 1645020999442 (mod 2473901162496), clock 38, endpoint 2318537882 + 3486784401 z. -/
def route343 : Chain :=
  ⟨⟨1645020999442, 2473901162496⟩, 38, [], 38⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1645020999442 2473901162496 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 87448 (mod 131072): B = 1650532314898 (mod 2473901162496), clock 38, endpoint 2326305683 + 3486784401 z. -/
def route344 : Chain :=
  ⟨⟨1650532314898, 2473901162496⟩, 38, [], 38⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650532314898 2473901162496 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 87489 (mod 131072): B = 1651306163986 (mod 2473901162496), clock 38, endpoint 2327396366 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨1651306163986, 2473901162496⟩, 38, [], 38⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1651306163986 2473901162496 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 88072 (mod 131072): B = 1662309920530 (mod 2473901162496), clock 38, endpoint 2342905364 + 3486784401 z. -/
def route346 : Chain :=
  ⟨⟨1662309920530, 2473901162496⟩, 38, [], 38⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662309920530 2473901162496 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 88345 (mod 131072): B = 1667462622994 (mod 2473901162496), clock 38, endpoint 7050503171 + 10460353203 z. -/
def route347 : Chain :=
  ⟨⟨1667462622994, 2473901162496⟩, 38, [], 38⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667462622994 2473901162496 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 88400 (mod 131072): B = 1668500713234 (mod 2473901162496), clock 38, endpoint 2351630837 + 3486784401 z. -/
def route348 : Chain :=
  ⟨⟨1668500713234, 2473901162496⟩, 38, [], 38⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1668500713234 2473901162496 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 88472 (mod 131072): B = 1669859667730 (mod 2473901162496), clock 38, endpoint 7060638557 + 10460353203 z. -/
def route349 : Chain :=
  ⟨⟨1669859667730, 2473901162496⟩, 38, [], 38⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1669859667730 2473901162496 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 89176 (mod 131072): B = 1683147222802 (mod 2473901162496), clock 38, endpoint 790758011 + 1162261467 z. -/
def route350 : Chain :=
  ⟨⟨1683147222802, 2473901162496⟩, 38, [], 38⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683147222802 2473901162496 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 89264 (mod 131072): B = 1684808167186 (mod 2473901162496), clock 38, endpoint 791538338 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨1684808167186, 2473901162496⟩, 38, [], 38⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684808167186 2473901162496 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 89268 (mod 131072): B = 1684883664658 (mod 2473901162496), clock 38, endpoint 791573807 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨1684883664658, 2473901162496⟩, 38, [], 38⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1684883664658 2473901162496 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 89385 (mod 131072): B = 1687091965714 (mod 2473901162496), clock 38, endpoint 2377833860 + 3486784401 z. -/
def route353 : Chain :=
  ⟨⟨1687091965714, 2473901162496⟩, 38, [], 38⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687091965714 2473901162496 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 89588 (mod 131072): B = 1690923462418 (mod 2473901162496), clock 38, endpoint 7149702230 + 10460353203 z. -/
def route354 : Chain :=
  ⟨⟨1690923462418, 2473901162496⟩, 38, [], 38⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1690923462418 2473901162496 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 89644 (mod 131072): B = 1691980427026 (mod 2473901162496), clock 38, endpoint 2384723792 + 3486784401 z. -/
def route355 : Chain :=
  ⟨⟨1691980427026, 2473901162496⟩, 38, [], 38⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1691980427026 2473901162496 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 90179 (mod 131072): B = 1702078213906 (mod 2473901162496), clock 38, endpoint 799651964 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨1702078213906, 2473901162496⟩, 38, [], 38⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1702078213906 2473901162496 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 90512 (mod 131072): B = 1708363378450 (mod 2473901162496), clock 38, endpoint 802604792 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨1708363378450, 2473901162496⟩, 38, [], 38⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1708363378450 2473901162496 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 90757 (mod 131072): B = 1712987598610 (mod 2473901162496), clock 38, endpoint 804777293 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨1712987598610, 2473901162496⟩, 38, [], 38⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1712987598610 2473901162496 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 90789 (mod 131072): B = 1713591578386 (mod 2473901162496), clock 38, endpoint 21736648289 + 31381059609 z. -/
def route359 : Chain :=
  ⟨⟨1713591578386, 2473901162496⟩, 38, [], 38⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1713591578386 2473901162496 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 90832 (mod 131072): B = 1714403176210 (mod 2473901162496), clock 38, endpoint 7248981095 + 10460353203 z. -/
def route360 : Chain :=
  ⟨⟨1714403176210, 2473901162496⟩, 38, [], 38⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714403176210 2473901162496 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 90853 (mod 131072): B = 1714799537938 (mod 2473901162496), clock 38, endpoint 65255913218 + 94143178827 z. -/
def route361 : Chain :=
  ⟨⟨1714799537938, 2473901162496⟩, 38, [], 38⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1714799537938 2473901162496 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 91052 (mod 131072): B = 1718555537170 (mod 2473901162496), clock 38, endpoint 7266538451 + 10460353203 z. -/
def route362 : Chain :=
  ⟨⟨1718555537170, 2473901162496⟩, 38, [], 38⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1718555537170 2473901162496 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 91752 (mod 131072): B = 1731767594770 (mod 2473901162496), clock 38, endpoint 813600308 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨1731767594770, 2473901162496⟩, 38, [], 38⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1731767594770 2473901162496 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 91909 (mod 131072): B = 1734730870546 (mod 2473901162496), clock 38, endpoint 7334932331 + 10460353203 z. -/
def route364 : Chain :=
  ⟨⟨1734730870546, 2473901162496⟩, 38, [], 38⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1734730870546 2473901162496 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 92405 (mod 131072): B = 1744092557074 (mod 2473901162496), clock 38, endpoint 2458172063 + 3486784401 z. -/
def route365 : Chain :=
  ⟨⟨1744092557074, 2473901162496⟩, 38, [], 38⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744092557074 2473901162496 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 92576 (mod 131072): B = 1747320074002 (mod 2473901162496), clock 38, endpoint 2462721014 + 3486784401 z. -/
def route366 : Chain :=
  ⟨⟨1747320074002, 2473901162496⟩, 38, [], 38⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747320074002 2473901162496 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 92615 (mod 131072): B = 1748056174354 (mod 2473901162496), clock 38, endpoint 7391275481 + 10460353203 z. -/
def route367 : Chain :=
  ⟨⟨1748056174354, 2473901162496⟩, 38, [], 38⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1748056174354 2473901162496 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 92709 (mod 131072): B = 1749830364946 (mod 2473901162496), clock 38, endpoint 7398777260 + 10460353203 z. -/
def route368 : Chain :=
  ⟨⟨1749830364946, 2473901162496⟩, 38, [], 38⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1749830364946 2473901162496 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 92801 (mod 131072): B = 1751566806802 (mod 2473901162496), clock 38, endpoint 822902159 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨1751566806802, 2473901162496⟩, 38, [], 38⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1751566806802 2473901162496 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 92912 (mod 131072): B = 1753661861650 (mod 2473901162496), clock 38, endpoint 823886435 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨1753661861650, 2473901162496⟩, 38, [], 38⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753661861650 2473901162496 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 93117 (mod 131072): B = 1757531107090 (mod 2473901162496), clock 38, endpoint 2477112725 + 3486784401 z. -/
def route371 : Chain :=
  ⟨⟨1757531107090, 2473901162496⟩, 38, [], 38⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1757531107090 2473901162496 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 93637 (mod 131072): B = 1767345778450 (mod 2473901162496), clock 38, endpoint 7472837378 + 10460353203 z. -/
def route372 : Chain :=
  ⟨⟨1767345778450, 2473901162496⟩, 38, [], 38⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1767345778450 2473901162496 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 93820 (mod 131072): B = 1770799787794 (mod 2473901162496), clock 38, endpoint 2495813969 + 3486784401 z. -/
def route373 : Chain :=
  ⟨⟨1770799787794, 2473901162496⟩, 38, [], 38⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770799787794 2473901162496 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 93825 (mod 131072): B = 1770894159634 (mod 2473901162496), clock 38, endpoint 2495946980 + 3486784401 z. -/
def route374 : Chain :=
  ⟨⟨1770894159634, 2473901162496⟩, 38, [], 38⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1770894159634 2473901162496 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 94204 (mod 131072): B = 1778047545106 (mod 2473901162496), clock 38, endpoint 2506029158 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨1778047545106, 2473901162496⟩, 38, [], 38⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778047545106 2473901162496 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 94252 (mod 131072): B = 1778953514770 (mod 2473901162496), clock 38, endpoint 67697263505 + 94143178827 z. -/
def route376 : Chain :=
  ⟨⟨1778953514770, 2473901162496⟩, 38, [], 38⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1778953514770 2473901162496 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 94620 (mod 131072): B = 1785899282194 (mod 2473901162496), clock 38, endpoint 2517095612 + 3486784401 z. -/
def route377 : Chain :=
  ⟨⟨1785899282194, 2473901162496⟩, 38, [], 38⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1785899282194 2473901162496 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 94784 (mod 131072): B = 1788994678546 (mod 2473901162496), clock 38, endpoint 7564375046 + 10460353203 z. -/
def route378 : Chain :=
  ⟨⟨1788994678546, 2473901162496⟩, 38, [], 38⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788994678546 2473901162496 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 94985 (mod 131072): B = 1792788426514 (mod 2473901162496), clock 38, endpoint 22741248251 + 31381059609 z. -/
def route379 : Chain :=
  ⟨⟨1792788426514, 2473901162496⟩, 38, [], 38⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1792788426514 2473901162496 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 95400 (mod 131072): B = 1800621289234 (mod 2473901162496), clock 38, endpoint 845948405 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨1800621289234, 2473901162496⟩, 38, [], 38⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1800621289234 2473901162496 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 95448 (mod 131072): B = 1801527258898 (mod 2473901162496), clock 38, endpoint 2539122113 + 3486784401 z. -/
def route381 : Chain :=
  ⟨⟨1801527258898, 2473901162496⟩, 38, [], 38⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801527258898 2473901162496 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 95897 (mod 131072): B = 1810001850130 (mod 2473901162496), clock 38, endpoint 22959597908 + 31381059609 z. -/
def route382 : Chain :=
  ⟨⟨1810001850130, 2473901162496⟩, 38, [], 38⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1810001850130 2473901162496 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 95933 (mod 131072): B = 1810681327378 (mod 2473901162496), clock 38, endpoint 22968216974 + 31381059609 z. -/
def route383 : Chain :=
  ⟨⟨1810681327378, 2473901162496⟩, 38, [], 38⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1810681327378 2473901162496 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 96044 (mod 131072): B = 1812776382226 (mod 2473901162496), clock 38, endpoint 22994792426 + 31381059609 z. -/
def route384 : Chain :=
  ⟨⟨1812776382226, 2473901162496⟩, 38, [], 38⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1812776382226 2473901162496 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 96236 (mod 131072): B = 1816400260882 (mod 2473901162496), clock 38, endpoint 7680253592 + 10460353203 z. -/
def route385 : Chain :=
  ⟨⟨1816400260882, 2473901162496⟩, 38, [], 38⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1816400260882 2473901162496 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 96553 (mod 131072): B = 1822383435538 (mod 2473901162496), clock 38, endpoint 2568517382 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨1822383435538, 2473901162496⟩, 38, [], 38⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1822383435538 2473901162496 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 96692 (mod 131072): B = 1825006972690 (mod 2473901162496), clock 38, endpoint 2572215068 + 3486784401 z. -/
def route387 : Chain :=
  ⟨⟨1825006972690, 2473901162496⟩, 38, [], 38⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1825006972690 2473901162496 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 96939 (mod 131072): B = 1829668941586 (mod 2473901162496), clock 38, endpoint 7736357324 + 10460353203 z. -/
def route388 : Chain :=
  ⟨⟨1829668941586, 2473901162496⟩, 38, [], 38⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829668941586 2473901162496 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 96977 (mod 131072): B = 1830386167570 (mod 2473901162496), clock 38, endpoint 859932218 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨1830386167570, 2473901162496⟩, 38, [], 38⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1830386167570 2473901162496 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 97111 (mod 131072): B = 1832915332882 (mod 2473901162496), clock 38, endpoint 861120443 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨1832915332882, 2473901162496⟩, 38, [], 38⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832915332882 2473901162496 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 97381 (mod 131072): B = 1838011412242 (mod 2473901162496), clock 38, endpoint 2590543883 + 3486784401 z. -/
def route391 : Chain :=
  ⟨⟨1838011412242, 2473901162496⟩, 38, [], 38⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1838011412242 2473901162496 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 97797 (mod 131072): B = 1845863149330 (mod 2473901162496), clock 38, endpoint 2601610337 + 3486784401 z. -/
def route392 : Chain :=
  ⟨⟨1845863149330, 2473901162496⟩, 38, [], 38⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845863149330 2473901162496 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 97936 (mod 131072): B = 1848486686482 (mod 2473901162496), clock 38, endpoint 2605308023 + 3486784401 z. -/
def route393 : Chain :=
  ⟨⟨1848486686482, 2473901162496⟩, 38, [], 38⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1848486686482 2473901162496 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 98028 (mod 131072): B = 1850223128338 (mod 2473901162496), clock 38, endpoint 23469798701 + 31381059609 z. -/
def route394 : Chain :=
  ⟨⟨1850223128338, 2473901162496⟩, 38, [], 38⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850223128338 2473901162496 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 98135 (mod 131072): B = 1852242685714 (mod 2473901162496), clock 38, endpoint 2610601832 + 3486784401 z. -/
def route395 : Chain :=
  ⟨⟨1852242685714, 2473901162496⟩, 38, [], 38⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1852242685714 2473901162496 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 98189 (mod 131072): B = 1853261901586 (mod 2473901162496), clock 38, endpoint 7836115025 + 10460353203 z. -/
def route396 : Chain :=
  ⟨⟨1853261901586, 2473901162496⟩, 38, [], 38⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853261901586 2473901162496 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 98317 (mod 131072): B = 1855677820690 (mod 2473901162496), clock 38, endpoint 7846330214 + 10460353203 z. -/
def route397 : Chain :=
  ⟨⟨1855677820690, 2473901162496⟩, 38, [], 38⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1855677820690 2473901162496 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 98560 (mod 131072): B = 1860264292114 (mod 2473901162496), clock 38, endpoint 2621907704 + 3486784401 z. -/
def route398 : Chain :=
  ⟨⟨1860264292114, 2473901162496⟩, 38, [], 38⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860264292114 2473901162496 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 98597 (mod 131072): B = 1860962643730 (mod 2473901162496), clock 38, endpoint 2622891980 + 3486784401 z. -/
def route399 : Chain :=
  ⟨⟨1860962643730, 2473901162496⟩, 38, [], 38⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860962643730 2473901162496 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 98613 (mod 131072): B = 1861264633618 (mod 2473901162496), clock 38, endpoint 7869952838 + 10460353203 z. -/
def route400 : Chain :=
  ⟨⟨1861264633618, 2473901162496⟩, 38, [], 38⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1861264633618 2473901162496 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 98757 (mod 131072): B = 1863982542610 (mod 2473901162496), clock 38, endpoint 23644334774 + 31381059609 z. -/
def route401 : Chain :=
  ⟨⟨1863982542610, 2473901162496⟩, 38, [], 38⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1863982542610 2473901162496 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 99804 (mod 131072): B = 1883744005906 (mod 2473901162496), clock 38, endpoint 2655000659 + 3486784401 z. -/
def route402 : Chain :=
  ⟨⟨1883744005906, 2473901162496⟩, 38, [], 38⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883744005906 2473901162496 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 100376 (mod 131072): B = 1894540144402 (mod 2473901162496), clock 38, endpoint 890072345 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨1894540144402, 2473901162496⟩, 38, [], 38⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1894540144402 2473901162496 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 100464 (mod 131072): B = 1896201088786 (mod 2473901162496), clock 38, endpoint 890852672 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨1896201088786, 2473901162496⟩, 38, [], 38⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896201088786 2473901162496 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 100780 (mod 131072): B = 1902165389074 (mod 2473901162496), clock 38, endpoint 2680964264 + 3486784401 z. -/
def route405 : Chain :=
  ⟨⟨1902165389074, 2473901162496⟩, 38, [], 38⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1902165389074 2473901162496 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 101117 (mod 131072): B = 1908526051090 (mod 2473901162496), clock 38, endpoint 217884261575 + 282429536481 z. -/
def route406 : Chain :=
  ⟨⟨1908526051090, 2473901162496⟩, 38, [], 38⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1908526051090 2473901162496 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 101607 (mod 131072): B = 1917774491410 (mod 2473901162496), clock 38, endpoint 8108892485 + 10460353203 z. -/
def route407 : Chain :=
  ⟨⟨1917774491410, 2473901162496⟩, 38, [], 38⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1917774491410 2473901162496 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 101773 (mod 131072): B = 1920907636498 (mod 2473901162496), clock 38, endpoint 8122140308 + 10460353203 z. -/
def route408 : Chain :=
  ⟨⟨1920907636498, 2473901162496⟩, 38, [], 38⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920907636498 2473901162496 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 102045 (mod 131072): B = 1926041464594 (mod 2473901162496), clock 38, endpoint 24431542751 + 31381059609 z. -/
def route409 : Chain :=
  ⟨⟨1926041464594, 2473901162496⟩, 38, [], 38⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1926041464594 2473901162496 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 102773 (mod 131072): B = 1939782004498 (mod 2473901162496), clock 38, endpoint 2733982157 + 3486784401 z. -/
def route410 : Chain :=
  ⟨⟨1939782004498, 2473901162496⟩, 38, [], 38⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939782004498 2473901162496 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 102909 (mod 131072): B = 1942348918546 (mod 2473901162496), clock 38, endpoint 73915200965 + 94143178827 z. -/
def route411 : Chain :=
  ⟨⟨1942348918546, 2473901162496⟩, 38, [], 38⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942348918546 2473901162496 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 102952 (mod 131072): B = 1943160516370 (mod 2473901162496), clock 38, endpoint 912914642 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨1943160516370, 2473901162496⟩, 38, [], 38⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1943160516370 2473901162496 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 103157 (mod 131072): B = 1947029761810 (mod 2473901162496), clock 38, endpoint 2744197346 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨1947029761810, 2473901162496⟩, 38, [], 38⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1947029761810 2473901162496 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 103293 (mod 131072): B = 1949596675858 (mod 2473901162496), clock 38, endpoint 8243445674 + 10460353203 z. -/
def route414 : Chain :=
  ⟨⟨1949596675858, 2473901162496⟩, 38, [], 38⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1949596675858 2473901162496 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 103683 (mod 131072): B = 1956957679378 (mod 2473901162496), clock 38, endpoint 919396676 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨1956957679378, 2473901162496⟩, 38, [], 38⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956957679378 2473901162496 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 103960 (mod 131072): B = 1962185879314 (mod 2473901162496), clock 38, endpoint 307284311 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨1962185879314, 2473901162496⟩, 38, [], 38⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962185879314 2473901162496 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 103965 (mod 131072): B = 1962280251154 (mod 2473901162496), clock 38, endpoint 8297075414 + 10460353203 z. -/
def route417 : Chain :=
  ⟨⟨1962280251154, 2473901162496⟩, 38, [], 38⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1962280251154 2473901162496 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 104151 (mod 131072): B = 1965790883602 (mod 2473901162496), clock 38, endpoint 2770639787 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨1965790883602, 2473901162496⟩, 38, [], 38⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965790883602 2473901162496 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 104197 (mod 131072): B = 1966659104530 (mod 2473901162496), clock 38, endpoint 24946771331 + 31381059609 z. -/
def route419 : Chain :=
  ⟨⟨1966659104530, 2473901162496⟩, 38, [], 38⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966659104530 2473901162496 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 104540 (mod 131072): B = 1973133012754 (mod 2473901162496), clock 38, endpoint 8342963957 + 10460353203 z. -/
def route420 : Chain :=
  ⟨⟨1973133012754, 2473901162496⟩, 38, [], 38⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1973133012754 2473901162496 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 104997 (mod 131072): B = 1981758598930 (mod 2473901162496), clock 38, endpoint 25138306118 + 31381059609 z. -/
def route421 : Chain :=
  ⟨⟨1981758598930, 2473901162496⟩, 38, [], 38⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1981758598930 2473901162496 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 105779 (mod 131072): B = 1996518354706 (mod 2473901162496), clock 38, endpoint 2813947931 + 3486784401 z. -/
def route422 : Chain :=
  ⟨⟨1996518354706, 2473901162496⟩, 38, [], 38⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996518354706 2473901162496 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 106157 (mod 131072): B = 2003652865810 (mod 2473901162496), clock 38, endpoint 8472010520 + 10460353203 z. -/
def route423 : Chain :=
  ⟨⟨2003652865810, 2473901162496⟩, 38, [], 38⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2003652865810 2473901162496 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 106417 (mod 131072): B = 2008560201490 (mod 2473901162496), clock 38, endpoint 2830920041 + 3486784401 z. -/
def route424 : Chain :=
  ⟨⟨2008560201490, 2473901162496⟩, 38, [], 38⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2008560201490 2473901162496 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 106537 (mod 131072): B = 2010825125650 (mod 2473901162496), clock 38, endpoint 25507010585 + 31381059609 z. -/
def route425 : Chain :=
  ⟨⟨2010825125650, 2473901162496⟩, 38, [], 38⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010825125650 2473901162496 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 106972 (mod 131072): B = 2019035475730 (mod 2473901162496), clock 38, endpoint 2845684181 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨2019035475730, 2473901162496⟩, 38, [], 38⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2019035475730 2473901162496 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 107383 (mod 131072): B = 2026792840978 (mod 2473901162496), clock 38, endpoint 8569852874 + 10460353203 z. -/
def route427 : Chain :=
  ⟨⟨2026792840978, 2473901162496⟩, 38, [], 38⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2026792840978 2473901162496 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 107549 (mod 131072): B = 2029925986066 (mod 2473901162496), clock 38, endpoint 8583100697 + 10460353203 z. -/
def route428 : Chain :=
  ⟨⟨2029925986066, 2473901162496⟩, 38, [], 38⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2029925986066 2473901162496 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 107808 (mod 131072): B = 2034814447378 (mod 2473901162496), clock 38, endpoint 8603770493 + 10460353203 z. -/
def route429 : Chain :=
  ⟨⟨2034814447378, 2473901162496⟩, 38, [], 38⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2034814447378 2473901162496 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 107845 (mod 131072): B = 2035512798994 (mod 2473901162496), clock 38, endpoint 8606723321 + 10460353203 z. -/
def route430 : Chain :=
  ⟨⟨2035512798994, 2473901162496⟩, 38, [], 38⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035512798994 2473901162496 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 107883 (mod 131072): B = 2036230024978 (mod 2473901162496), clock 38, endpoint 2869918652 + 3486784401 z. -/
def route431 : Chain :=
  ⟨⟨2036230024978, 2473901162496⟩, 38, [], 38⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2036230024978 2473901162496 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 107928 (mod 131072): B = 2037079371538 (mod 2473901162496), clock 38, endpoint 957038582 + 1162261467 z. -/
def route432 : Chain :=
  ⟨⟨2037079371538, 2473901162496⟩, 38, [], 38⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2037079371538 2473901162496 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 108477 (mod 131072): B = 2047441399570 (mod 2473901162496), clock 38, endpoint 8657160815 + 10460353203 z. -/
def route433 : Chain :=
  ⟨⟨2047441399570, 2473901162496⟩, 38, [], 38⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2047441399570 2473901162496 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 108601 (mod 131072): B = 2049781821202 (mod 2473901162496), clock 38, endpoint 26001170336 + 31381059609 z. -/
def route434 : Chain :=
  ⟨⟨2049781821202, 2473901162496⟩, 38, [], 38⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2049781821202 2473901162496 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 108757 (mod 131072): B = 2052726222610 (mod 2473901162496), clock 38, endpoint 2893168847 + 3486784401 z. -/
def route435 : Chain :=
  ⟨⟨2052726222610, 2473901162496⟩, 38, [], 38⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2052726222610 2473901162496 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 108893 (mod 131072): B = 2055293136658 (mod 2473901162496), clock 38, endpoint 26071080533 + 31381059609 z. -/
def route436 : Chain :=
  ⟨⟨2055293136658, 2473901162496⟩, 38, [], 38⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2055293136658 2473901162496 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 109080 (mod 131072): B = 2058822643474 (mod 2473901162496), clock 38, endpoint 967253771 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨2058822643474, 2473901162496⟩, 38, [], 38⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2058822643474 2473901162496 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 109601 (mod 131072): B = 2068656189202 (mod 2473901162496), clock 38, endpoint 8746862942 + 10460353203 z. -/
def route438 : Chain :=
  ⟨⟨2068656189202, 2473901162496⟩, 38, [], 38⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2068656189202 2473901162496 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 109741 (mod 131072): B = 2071298600722 (mod 2473901162496), clock 38, endpoint 8758035803 + 10460353203 z. -/
def route439 : Chain :=
  ⟨⟨2071298600722, 2473901162496⟩, 38, [], 38⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2071298600722 2473901162496 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 109852 (mod 131072): B = 2073393655570 (mod 2473901162496), clock 38, endpoint 8766894287 + 10460353203 z. -/
def route440 : Chain :=
  ⟨⟨2073393655570, 2473901162496⟩, 38, [], 38⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073393655570 2473901162496 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 109955 (mod 131072): B = 2075337715474 (mod 2473901162496), clock 38, endpoint 2925038108 + 3486784401 z. -/
def route441 : Chain :=
  ⟨⟨2075337715474, 2473901162496⟩, 38, [], 38⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075337715474 2473901162496 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 109957 (mod 131072): B = 2075375464210 (mod 2473901162496), clock 38, endpoint 8775273935 + 10460353203 z. -/
def route442 : Chain :=
  ⟨⟨2075375464210, 2473901162496⟩, 38, [], 38⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075375464210 2473901162496 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 110112 (mod 131072): B = 2078300991250 (mod 2473901162496), clock 38, endpoint 2929214630 + 3486784401 z. -/
def route443 : Chain :=
  ⟨⟨2078300991250, 2473901162496⟩, 38, [], 38⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2078300991250 2473901162496 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 110427 (mod 131072): B = 2084246417170 (mod 2473901162496), clock 38, endpoint 8812782830 + 10460353203 z. -/
def route444 : Chain :=
  ⟨⟨2084246417170, 2473901162496⟩, 38, [], 38⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084246417170 2473901162496 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 110535 (mod 131072): B = 2086284848914 (mod 2473901162496), clock 38, endpoint 8821401896 + 10460353203 z. -/
def route445 : Chain :=
  ⟨⟨2086284848914, 2473901162496⟩, 38, [], 38⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086284848914 2473901162496 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 110644 (mod 131072): B = 2088342155026 (mod 2473901162496), clock 38, endpoint 2943366923 + 3486784401 z. -/
def route446 : Chain :=
  ⟨⟨2088342155026, 2473901162496⟩, 38, [], 38⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2088342155026 2473901162496 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 111393 (mod 131072): B = 2102479056658 (mod 2473901162496), clock 38, endpoint 2963291861 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨2102479056658, 2473901162496⟩, 38, [], 38⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2102479056658 2473901162496 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 111888 (mod 131072): B = 2111821868818 (mod 2473901162496), clock 38, endpoint 2976459878 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨2111821868818, 2473901162496⟩, 38, [], 38⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2111821868818 2473901162496 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 111933 (mod 131072): B = 2112671215378 (mod 2473901162496), clock 38, endpoint 8932970909 + 10460353203 z. -/
def route449 : Chain :=
  ⟨⟨2112671215378, 2473901162496⟩, 38, [], 38⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112671215378 2473901162496 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 112816 (mod 131072): B = 2129337282322 (mod 2473901162496), clock 38, endpoint 1000382195 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨2129337282322, 2473901162496⟩, 38, [], 38⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2129337282322 2473901162496 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 113083 (mod 131072): B = 2134376738578 (mod 2473901162496), clock 38, endpoint 9024747995 + 10460353203 z. -/
def route451 : Chain :=
  ⟨⟨2134376738578, 2473901162496⟩, 38, [], 38⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134376738578 2473901162496 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 113436 (mod 131072): B = 2141039390482 (mod 2473901162496), clock 38, endpoint 9052919570 + 10460353203 z. -/
def route452 : Chain :=
  ⟨⟨2141039390482, 2473901162496⟩, 38, [], 38⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141039390482 2473901162496 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 113493 (mod 131072): B = 2142115229458 (mod 2473901162496), clock 38, endpoint 9057468521 + 10460353203 z. -/
def route453 : Chain :=
  ⟨⟨2142115229458, 2473901162496⟩, 38, [], 38⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142115229458 2473901162496 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 114061 (mod 131072): B = 2152835870482 (mod 2473901162496), clock 38, endpoint 27308395262 + 31381059609 z. -/
def route454 : Chain :=
  ⟨⟨2152835870482, 2473901162496⟩, 38, [], 38⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152835870482 2473901162496 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 114156 (mod 131072): B = 2154628935442 (mod 2473901162496), clock 38, endpoint 9110380007 + 10460353203 z. -/
def route455 : Chain :=
  ⟨⟨2154628935442, 2473901162496⟩, 38, [], 38⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154628935442 2473901162496 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 114305 (mod 131072): B = 2157441216274 (mod 2473901162496), clock 38, endpoint 1013585681 + 1162261467 z. -/
def route456 : Chain :=
  ⟨⟨2157441216274, 2473901162496⟩, 38, [], 38⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157441216274 2473901162496 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 114552 (mod 131072): B = 2162103185170 (mod 2473901162496), clock 38, endpoint 3047327750 + 3486784401 z. -/
def route457 : Chain :=
  ⟨⟨2162103185170, 2473901162496⟩, 38, [], 38⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162103185170 2473901162496 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 115125 (mod 131072): B = 2172918198034 (mod 2473901162496), clock 38, endpoint 3062570726 + 3486784401 z. -/
def route458 : Chain :=
  ⟨⟨2172918198034, 2473901162496⟩, 38, [], 38⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172918198034 2473901162496 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 115304 (mod 131072): B = 2176296709906 (mod 2473901162496), clock 38, endpoint 1022444165 + 1162261467 z. -/
def route459 : Chain :=
  ⟨⟨2176296709906, 2473901162496⟩, 38, [], 38⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176296709906 2473901162496 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 115497 (mod 131072): B = 2179939462930 (mod 2473901162496), clock 38, endpoint 9217400069 + 10460353203 z. -/
def route460 : Chain :=
  ⟨⟨2179939462930, 2473901162496⟩, 38, [], 38⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179939462930 2473901162496 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 115925 (mod 131072): B = 2188017692434 (mod 2473901162496), clock 38, endpoint 3083852369 + 3486784401 z. -/
def route461 : Chain :=
  ⟨⟨2188017692434, 2473901162496⟩, 38, [], 38⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188017692434 2473901162496 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 115941 (mod 131072): B = 2188319682322 (mod 2473901162496), clock 38, endpoint 9252834005 + 10460353203 z. -/
def route462 : Chain :=
  ⟨⟨2188319682322, 2473901162496⟩, 38, [], 38⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188319682322 2473901162496 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 116016 (mod 131072): B = 2189735259922 (mod 2473901162496), clock 38, endpoint 1028757719 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨2189735259922, 2473901162496⟩, 38, [], 38⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2189735259922 2473901162496 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 116732 (mod 131072): B = 2203249307410 (mod 2473901162496), clock 38, endpoint 9315960680 + 10460353203 z. -/
def route464 : Chain :=
  ⟨⟨2203249307410, 2473901162496⟩, 38, [], 38⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2203249307410 2473901162496 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 117021 (mod 131072): B = 2208703999762 (mod 2473901162496), clock 38, endpoint 3113008220 + 3486784401 z. -/
def route465 : Chain :=
  ⟨⟨2208703999762, 2473901162496⟩, 38, [], 38⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2208703999762 2473901162496 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 117040 (mod 131072): B = 2209062612754 (mod 2473901162496), clock 38, endpoint 3113513660 + 3486784401 z. -/
def route466 : Chain :=
  ⟨⟨2209062612754, 2473901162496⟩, 38, [], 38⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209062612754 2473901162496 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 117280 (mod 131072): B = 2213592461074 (mod 2473901162496), clock 38, endpoint 3119898152 + 3486784401 z. -/
def route467 : Chain :=
  ⟨⟨2213592461074, 2473901162496⟩, 38, [], 38⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2213592461074 2473901162496 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 117664 (mod 131072): B = 2220840218386 (mod 2473901162496), clock 38, endpoint 3130113341 + 3486784401 z. -/
def route468 : Chain :=
  ⟨⟨2220840218386, 2473901162496⟩, 38, [], 38⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220840218386 2473901162496 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 117976 (mod 131072): B = 2226729021202 (mod 2473901162496), clock 38, endpoint 9415239545 + 10460353203 z. -/
def route469 : Chain :=
  ⟨⟨2226729021202, 2473901162496⟩, 38, [], 38⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2226729021202 2473901162496 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 118025 (mod 131072): B = 2227653865234 (mod 2473901162496), clock 38, endpoint 9419150045 + 10460353203 z. -/
def route470 : Chain :=
  ⟨⟨2227653865234, 2473901162496⟩, 38, [], 38⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2227653865234 2473901162496 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 118080 (mod 131072): B = 2228691955474 (mod 2473901162496), clock 38, endpoint 3141179795 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨2228691955474, 2473901162496⟩, 38, [], 38⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228691955474 2473901162496 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 118353 (mod 131072): B = 2233844657938 (mod 2473901162496), clock 38, endpoint 3148442156 + 3486784401 z. -/
def route472 : Chain :=
  ⟨⟨2233844657938, 2473901162496⟩, 38, [], 38⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233844657938 2473901162496 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 118504 (mod 131072): B = 2236694687506 (mod 2473901162496), clock 38, endpoint 1050819689 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨2236694687506, 2473901162496⟩, 38, [], 38⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236694687506 2473901162496 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 118615 (mod 131072): B = 2238789742354 (mod 2473901162496), clock 38, endpoint 1051803965 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨2238789742354, 2473901162496⟩, 38, [], 38⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2238789742354 2473901162496 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 118805 (mod 131072): B = 2242375872274 (mod 2473901162496), clock 38, endpoint 9481398851 + 10460353203 z. -/
def route475 : Chain :=
  ⟨⟨2242375872274, 2473901162496⟩, 38, [], 38⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242375872274 2473901162496 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 118908 (mod 131072): B = 2244319932178 (mod 2473901162496), clock 38, endpoint 3163206296 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨2244319932178, 2473901162496⟩, 38, [], 38⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244319932178 2473901162496 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 118916 (mod 131072): B = 2244470927122 (mod 2473901162496), clock 38, endpoint 9490257335 + 10460353203 z. -/
def route477 : Chain :=
  ⟨⟨2244470927122, 2473901162496⟩, 38, [], 38⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244470927122 2473901162496 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 118933 (mod 131072): B = 2244791791378 (mod 2473901162496), clock 38, endpoint 9491614040 + 10460353203 z. -/
def route478 : Chain :=
  ⟨⟨2244791791378, 2473901162496⟩, 38, [], 38⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244791791378 2473901162496 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 119220 (mod 131072): B = 2250208734994 (mod 2473901162496), clock 38, endpoint 9514518410 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨2250208734994, 2473901162496⟩, 38, [], 38⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250208734994 2473901162496 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 119324 (mod 131072): B = 2252171669266 (mod 2473901162496), clock 38, endpoint 3174272750 + 3486784401 z. -/
def route480 : Chain :=
  ⟨⟨2252171669266, 2473901162496⟩, 38, [], 38⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252171669266 2473901162496 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 119340 (mod 131072): B = 2252473659154 (mod 2473901162496), clock 38, endpoint 9524095148 + 10460353203 z. -/
def route481 : Chain :=
  ⟨⟨2252473659154, 2473901162496⟩, 38, [], 38⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252473659154 2473901162496 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 119528 (mod 131072): B = 2256022040338 (mod 2473901162496), clock 38, endpoint 3179699570 + 3486784401 z. -/
def route482 : Chain :=
  ⟨⟨2256022040338, 2473901162496⟩, 38, [], 38⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256022040338 2473901162496 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 119837 (mod 131072): B = 2261854220050 (mod 2473901162496), clock 38, endpoint 28691276429 + 31381059609 z. -/
def route483 : Chain :=
  ⟨⟨2261854220050, 2473901162496⟩, 38, [], 38⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2261854220050 2473901162496 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 120133 (mod 131072): B = 2267441032978 (mod 2473901162496), clock 38, endpoint 28762144301 + 31381059609 z. -/
def route484 : Chain :=
  ⟨⟨2267441032978, 2473901162496⟩, 38, [], 38⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267441032978 2473901162496 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 120140 (mod 131072): B = 2267573153554 (mod 2473901162496), clock 38, endpoint 9587940077 + 10460353203 z. -/
def route485 : Chain :=
  ⟨⟨2267573153554, 2473901162496⟩, 38, [], 38⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267573153554 2473901162496 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 120152 (mod 131072): B = 2267799645970 (mod 2473901162496), clock 38, endpoint 3196299251 + 3486784401 z. -/
def route486 : Chain :=
  ⟨⟨2267799645970, 2473901162496⟩, 38, [], 38⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267799645970 2473901162496 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 120160 (mod 131072): B = 2267950640914 (mod 2473901162496), clock 38, endpoint 9589536200 + 10460353203 z. -/
def route487 : Chain :=
  ⟨⟨2267950640914, 2473901162496⟩, 38, [], 38⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267950640914 2473901162496 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 120235 (mod 131072): B = 2269366218514 (mod 2473901162496), clock 38, endpoint 3198507221 + 3486784401 z. -/
def route488 : Chain :=
  ⟨⟨2269366218514, 2473901162496⟩, 38, [], 38⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269366218514 2473901162496 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 120464 (mod 131072): B = 2273688448786 (mod 2473901162496), clock 38, endpoint 9613797275 + 10460353203 z. -/
def route489 : Chain :=
  ⟨⟨2273688448786, 2473901162496⟩, 38, [], 38⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273688448786 2473901162496 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 120732 (mod 131072): B = 2278746779410 (mod 2473901162496), clock 38, endpoint 9635185325 + 10460353203 z. -/
def route490 : Chain :=
  ⟨⟨2278746779410, 2473901162496⟩, 38, [], 38⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278746779410 2473901162496 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 120901 (mod 131072): B = 2281936547602 (mod 2473901162496), clock 38, endpoint 3216224189 + 3486784401 z. -/
def route491 : Chain :=
  ⟨⟨2281936547602, 2473901162496⟩, 38, [], 38⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2281936547602 2473901162496 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 120992 (mod 131072): B = 2283654115090 (mod 2473901162496), clock 38, endpoint 1072881659 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨2283654115090, 2473901162496⟩, 38, [], 38⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283654115090 2473901162496 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 121257 (mod 131072): B = 2288655822610 (mod 2473901162496), clock 38, endpoint 3225694520 + 3486784401 z. -/
def route493 : Chain :=
  ⟨⟨2288655822610, 2473901162496⟩, 38, [], 38⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2288655822610 2473901162496 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 121396 (mod 131072): B = 2291279359762 (mod 2473901162496), clock 38, endpoint 3229392206 + 3486784401 z. -/
def route494 : Chain :=
  ⟨⟨2291279359762, 2473901162496⟩, 38, [], 38⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2291279359762 2473901162496 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 122029 (mod 131072): B = 2303226834706 (mod 2473901162496), clock 38, endpoint 29216081747 + 31381059609 z. -/
def route495 : Chain :=
  ⟨⟨2303226834706, 2473901162496⟩, 38, [], 38⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2303226834706 2473901162496 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 122236 (mod 131072): B = 2307133828882 (mod 2473901162496), clock 38, endpoint 1083912644 + 1162261467 z. -/
def route496 : Chain :=
  ⟨⟨2307133828882, 2473901162496⟩, 38, [], 38⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2307133828882 2473901162496 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 122389 (mod 131072): B = 2310021607186 (mod 2473901162496), clock 38, endpoint 9767424134 + 10460353203 z. -/
def route497 : Chain :=
  ⟨⟨2310021607186, 2473901162496⟩, 38, [], 38⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310021607186 2473901162496 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 122612 (mod 131072): B = 2314230591250 (mod 2473901162496), clock 38, endpoint 3261740303 + 3486784401 z. -/
def route498 : Chain :=
  ⟨⟨2314230591250, 2473901162496⟩, 38, [], 38⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2314230591250 2473901162496 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 122628 (mod 131072): B = 2314532581138 (mod 2473901162496), clock 38, endpoint 9786497807 + 10460353203 z. -/
def route499 : Chain :=
  ⟨⟨2314532581138, 2473901162496⟩, 38, [], 38⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2314532581138 2473901162496 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 122640 (mod 131072): B = 2314759073554 (mod 2473901162496), clock 38, endpoint 3262485161 + 3486784401 z. -/
def route500 : Chain :=
  ⟨⟨2314759073554, 2473901162496⟩, 38, [], 38⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2314759073554 2473901162496 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 122667 (mod 131072): B = 2315268681490 (mod 2473901162496), clock 38, endpoint 9789610247 + 10460353203 z. -/
def route501 : Chain :=
  ⟨⟨2315268681490, 2473901162496⟩, 38, [], 38⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315268681490 2473901162496 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 122723 (mod 131072): B = 2316325646098 (mod 2473901162496), clock 38, endpoint 3264693131 + 3486784401 z. -/
def route502 : Chain :=
  ⟨⟨2316325646098, 2473901162496⟩, 38, [], 38⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316325646098 2473901162496 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 122796 (mod 131072): B = 2317703474962 (mod 2473901162496), clock 38, endpoint 9799905242 + 10460353203 z. -/
def route503 : Chain :=
  ⟨⟨2317703474962, 2473901162496⟩, 38, [], 38⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317703474962 2473901162496 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 122996 (mod 131072): B = 2321478348562 (mod 2473901162496), clock 38, endpoint 3271955492 + 3486784401 z. -/
def route504 : Chain :=
  ⟨⟨2321478348562, 2473901162496⟩, 38, [], 38⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321478348562 2473901162496 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 123293 (mod 131072): B = 2327084035858 (mod 2473901162496), clock 38, endpoint 29518706711 + 31381059609 z. -/
def route505 : Chain :=
  ⟨⟨2327084035858, 2473901162496⟩, 38, [], 38⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327084035858 2473901162496 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 123856 (mod 131072): B = 2337710305042 (mod 2473901162496), clock 38, endpoint 3294833258 + 3486784401 z. -/
def route506 : Chain :=
  ⟨⟨2337710305042, 2473901162496⟩, 38, [], 38⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337710305042 2473901162496 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 123872 (mod 131072): B = 2338012294930 (mod 2473901162496), clock 38, endpoint 9885776672 + 10460353203 z. -/
def route507 : Chain :=
  ⟨⟨2338012294930, 2473901162496⟩, 38, [], 38⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338012294930 2473901162496 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 123932 (mod 131072): B = 2339144757010 (mod 2473901162496), clock 38, endpoint 89015085371 + 94143178827 z. -/
def route508 : Chain :=
  ⟨⟨2339144757010, 2473901162496⟩, 38, [], 38⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339144757010 2473901162496 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 124240 (mod 131072): B = 2344958062354 (mod 2473901162496), clock 38, endpoint 3305048447 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨2344958062354, 2473901162496⟩, 38, [], 38⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344958062354 2473901162496 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 124333 (mod 131072): B = 2346713378578 (mod 2473901162496), clock 38, endpoint 29767701935 + 31381059609 z. -/
def route510 : Chain :=
  ⟨⟨2346713378578, 2473901162496⟩, 38, [], 38⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2346713378578 2473901162496 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 124489 (mod 131072): B = 2349657779986 (mod 2473901162496), clock 38, endpoint 9935017073 + 10460353203 z. -/
def route511 : Chain :=
  ⟨⟨2349657779986, 2473901162496⟩, 38, [], 38⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2349657779986 2473901162496 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 124504 (mod 131072): B = 2349940895506 (mod 2473901162496), clock 38, endpoint 3312071390 + 3486784401 z. -/
def route512 : Chain :=
  ⟨⟨2349940895506, 2473901162496⟩, 38, [], 38⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2349940895506 2473901162496 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 124581 (mod 131072): B = 2351394221842 (mod 2473901162496), clock 38, endpoint 9942359240 + 10460353203 z. -/
def route513 : Chain :=
  ⟨⟨2351394221842, 2473901162496⟩, 38, [], 38⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351394221842 2473901162496 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 124709 (mod 131072): B = 2353810140946 (mod 2473901162496), clock 38, endpoint 9952574429 + 10460353203 z. -/
def route514 : Chain :=
  ⟨⟨2353810140946, 2473901162496⟩, 38, [], 38⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353810140946 2473901162496 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 124829 (mod 131072): B = 2356075065106 (mod 2473901162496), clock 38, endpoint 29886453503 + 31381059609 z. -/
def route515 : Chain :=
  ⟨⟨2356075065106, 2473901162496⟩, 38, [], 38⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356075065106 2473901162496 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 125285 (mod 131072): B = 2364681776914 (mod 2473901162496), clock 38, endpoint 3332847593 + 3486784401 z. -/
def route516 : Chain :=
  ⟨⟨2364681776914, 2473901162496⟩, 38, [], 38⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364681776914 2473901162496 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 125528 (mod 131072): B = 2369268248338 (mod 2473901162496), clock 38, endpoint 10017935678 + 10460353203 z. -/
def route517 : Chain :=
  ⟨⟨2369268248338, 2473901162496⟩, 38, [], 38⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2369268248338 2473901162496 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 125685 (mod 131072): B = 2372231524114 (mod 2473901162496), clock 38, endpoint 10030465244 + 10460353203 z. -/
def route518 : Chain :=
  ⟨⟨2372231524114, 2473901162496⟩, 38, [], 38⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372231524114 2473901162496 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 125724 (mod 131072): B = 2372967624466 (mod 2473901162496), clock 38, endpoint 30100733048 + 31381059609 z. -/
def route519 : Chain :=
  ⟨⟨2372967624466, 2473901162496⟩, 38, [], 38⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372967624466 2473901162496 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 125916 (mod 131072): B = 2376591503122 (mod 2473901162496), clock 38, endpoint 10048900466 + 10460353203 z. -/
def route520 : Chain :=
  ⟨⟨2376591503122, 2473901162496⟩, 38, [], 38⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2376591503122 2473901162496 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 126988 (mod 131072): B = 2396824825618 (mod 2473901162496), clock 38, endpoint 30403358012 + 31381059609 z. -/
def route521 : Chain :=
  ⟨⟨2396824825618, 2473901162496⟩, 38, [], 38⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2396824825618 2473901162496 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 127235 (mod 131072): B = 2401486794514 (mod 2473901162496), clock 38, endpoint 1128240533 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨2401486794514, 2473901162496⟩, 38, [], 38⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401486794514 2473901162496 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 127264 (mod 131072): B = 2402034151186 (mod 2473901162496), clock 38, endpoint 30469437515 + 31381059609 z. -/
def route523 : Chain :=
  ⟨⟨2402034151186, 2473901162496⟩, 38, [], 38⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402034151186 2473901162496 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 127493 (mod 131072): B = 2406356381458 (mod 2473901162496), clock 38, endpoint 10174754783 + 10460353203 z. -/
def route524 : Chain :=
  ⟨⟨2406356381458, 2473901162496⟩, 38, [], 38⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2406356381458 2473901162496 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 127708 (mod 131072): B = 2410414370578 (mod 2473901162496), clock 38, endpoint 30575739323 + 31381059609 z. -/
def route525 : Chain :=
  ⟨⟨2410414370578, 2473901162496⟩, 38, [], 38⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410414370578 2473901162496 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 127861 (mod 131072): B = 2413302148882 (mod 2473901162496), clock 38, endpoint 3401374484 + 3486784401 z. -/
def route526 : Chain :=
  ⟨⟨2413302148882, 2473901162496⟩, 38, [], 38⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2413302148882 2473901162496 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 128055 (mod 131072): B = 2416963776274 (mod 2473901162496), clock 38, endpoint 3406535282 + 3486784401 z. -/
def route527 : Chain :=
  ⟨⟨2416963776274, 2473901162496⟩, 38, [], 38⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2416963776274 2473901162496 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 128165 (mod 131072): B = 2419039956754 (mod 2473901162496), clock 38, endpoint 10228384523 + 10460353203 z. -/
def route528 : Chain :=
  ⟨⟨2419039956754, 2473901162496⟩, 38, [], 38⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419039956754 2473901162496 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 128256 (mod 131072): B = 2420757524242 (mod 2473901162496), clock 38, endpoint 10235646884 + 10460353203 z. -/
def route529 : Chain :=
  ⟨⟨2420757524242, 2473901162496⟩, 38, [], 38⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420757524242 2473901162496 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 128277 (mod 131072): B = 2421153885970 (mod 2473901162496), clock 38, endpoint 3412440938 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨2421153885970, 2473901162496⟩, 38, [], 38⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2421153885970 2473901162496 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 128293 (mod 131072): B = 2421455875858 (mod 2473901162496), clock 38, endpoint 10238599712 + 10460353203 z. -/
def route531 : Chain :=
  ⟨⟨2421455875858, 2473901162496⟩, 38, [], 38⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2421455875858 2473901162496 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 128368 (mod 131072): B = 2422871453458 (mod 2473901162496), clock 38, endpoint 1138287242 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨2422871453458, 2473901162496⟩, 38, [], 38⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2422871453458 2473901162496 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 128456 (mod 131072): B = 2424532397842 (mod 2473901162496), clock 38, endpoint 1139067569 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨2424532397842, 2473901162496⟩, 38, [], 38⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2424532397842 2473901162496 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 128684 (mod 131072): B = 2428835753746 (mod 2473901162496), clock 38, endpoint 3423267974 + 3486784401 z. -/
def route534 : Chain :=
  ⟨⟨2428835753746, 2473901162496⟩, 38, [], 38⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2428835753746 2473901162496 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 129057 (mod 131072): B = 2435875893010 (mod 2473901162496), clock 38, endpoint 1144396847 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨2435875893010, 2473901162496⟩, 38, [], 38⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2435875893010 2473901162496 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 129181 (mod 131072): B = 2438216314642 (mod 2473901162496), clock 38, endpoint 30928402748 + 31381059609 z. -/
def route536 : Chain :=
  ⟨⟨2438216314642, 2473901162496⟩, 38, [], 38⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438216314642 2473901162496 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 129392 (mod 131072): B = 2442198806290 (mod 2473901162496), clock 38, endpoint 3442102229 + 3486784401 z. -/
def route537 : Chain :=
  ⟨⟨2442198806290, 2473901162496⟩, 38, [], 38⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2442198806290 2473901162496 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 129440 (mod 131072): B = 2443104775954 (mod 2473901162496), clock 38, endpoint 10330137380 + 10460353203 z. -/
def route538 : Chain :=
  ⟨⟨2443104775954, 2473901162496⟩, 38, [], 38⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443104775954 2473901162496 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 129480 (mod 131072): B = 2443859750674 (mod 2473901162496), clock 38, endpoint 3444443210 + 3486784401 z. -/
def route539 : Chain :=
  ⟨⟨2443859750674, 2473901162496⟩, 38, [], 38⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443859750674 2473901162496 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 129533 (mod 131072): B = 2444860092178 (mod 2473901162496), clock 38, endpoint 31012678055 + 31381059609 z. -/
def route540 : Chain :=
  ⟨⟨2444860092178, 2473901162496⟩, 38, [], 38⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444860092178 2473901162496 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 129656 (mod 131072): B = 2447181639442 (mod 2473901162496), clock 38, endpoint 3449125172 + 3486784401 z. -/
def route541 : Chain :=
  ⟨⟨2447181639442, 2473901162496⟩, 38, [], 38⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2447181639442 2473901162496 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 130061 (mod 131072): B = 2454825758482 (mod 2473901162496), clock 38, endpoint 10379697005 + 10460353203 z. -/
def route542 : Chain :=
  ⟨⟨2454825758482, 2473901162496⟩, 38, [], 38⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2454825758482 2473901162496 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 130108 (mod 131072): B = 2455712853778 (mod 2473901162496), clock 38, endpoint 280353093158 + 282429536481 z. -/
def route543 : Chain :=
  ⟨⟨2455712853778, 2473901162496⟩, 38, [], 38⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2455712853778 2473901162496 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 130357 (mod 131072): B = 2460412571410 (mod 2473901162496), clock 38, endpoint 10403319629 + 10460353203 z. -/
def route544 : Chain :=
  ⟨⟨2460412571410, 2473901162496⟩, 38, [], 38⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2460412571410 2473901162496 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 130460 (mod 131072): B = 2462356631314 (mod 2473901162496), clock 38, endpoint 3470513222 + 3486784401 z. -/
def route545 : Chain :=
  ⟨⟨2462356631314, 2473901162496⟩, 38, [], 38⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2462356631314 2473901162496 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 130684 (mod 131072): B = 2466584489746 (mod 2473901162496), clock 38, endpoint 10429416245 + 10460353203 z. -/
def route546 : Chain :=
  ⟨⟨2466584489746, 2473901162496⟩, 38, [], 38⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466584489746 2473901162496 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 130819 (mod 131072): B = 2469132529426 (mod 2473901162496), clock 38, endpoint 386673707 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨2469132529426, 2473901162496⟩, 38, [], 38⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2469132529426 2473901162496 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 130856 (mod 131072): B = 2469830881042 (mod 2473901162496), clock 38, endpoint 1160349212 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨2469830881042, 2473901162496⟩, 38, [], 38⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2469830881042 2473901162496 :=
  path (face J) hinv route548 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15Depth17
